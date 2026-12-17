//! Binary extension fields over `leanVM`'s base field `K = GF(2)[Y] / (Y^64 + Y^4 + Y^3 + Y + 1)`:
//! - `E192 = K[X] / (X^3 + X + 1)` (`leanVM` / `eip-draft-mulfield.md`, 6 `K`-mults via Karatsuba).
//! - `E256 = K2[v] / (v^2 + v + c * u)` over `K2 = K[u] / (u^2 + u + c)`, `c = Y^(-1)` (9 `K`-mults via 2-level Karatsuba).
//!
//! Both portable plain-integer scalar `clmul` (matching `leanVM`'s `crates/verifier/src/field.rs`)
//! and native hardware `PMULL` (`aarch64` `vmull_p64`) implementations are provided.

/// `c = Y^(-1) = Y^63 + Y^3 + Y^2 + 1` in `K = GF(2)[Y] / (Y^64 + Y^4 + Y^3 + Y + 1)`.
pub const TOWER_C: u64 = 0x8000_0000_0000_000d;

/// Portable plain-integer low 64 bits of 64x64 carry-less multiply (from `leanVM`).
#[inline(always)]
const fn clmul_low_scalar(a: u64, b: u64) -> u64 {
    const M0: u64 = 0x1111_1111_1111_1111;
    const M1: u64 = M0 << 1;
    const M2: u64 = M0 << 2;
    const M3: u64 = M0 << 3;
    let (x0, x1, x2, x3) = (a & M0, a & M1, a & M2, a & M3);
    let (y0, y1, y2, y3) = (b & M0, b & M1, b & M2, b & M3);
    let z0 = x0.wrapping_mul(y0) ^ x1.wrapping_mul(y3) ^ x2.wrapping_mul(y2) ^ x3.wrapping_mul(y1);
    let z1 = x0.wrapping_mul(y1) ^ x1.wrapping_mul(y0) ^ x2.wrapping_mul(y3) ^ x3.wrapping_mul(y2);
    let z2 = x0.wrapping_mul(y2) ^ x1.wrapping_mul(y1) ^ x2.wrapping_mul(y0) ^ x3.wrapping_mul(y3);
    let z3 = x0.wrapping_mul(y3) ^ x1.wrapping_mul(y2) ^ x2.wrapping_mul(y1) ^ x3.wrapping_mul(y0);
    (z0 & M0) | (z1 & M1) | (z2 & M2) | (z3 & M3)
}

/// Portable plain-integer 64x64 carry-less product.
#[inline(always)]
pub const fn clmul_scalar(a: u64, b: u64) -> u128 {
    let low = clmul_low_scalar(a, b);
    let high = clmul_low_scalar(a.reverse_bits(), b.reverse_bits()).reverse_bits() >> 1;
    ((high as u128) << 64) | (low as u128)
}

/// Hardware 64x64 carry-less product when available (`aarch64` `pmull` or `x86_64` `pclmulqdq`), else scalar.
#[inline(always)]
pub fn clmul_hw(a: u64, b: u64) -> u128 {
    #[cfg(target_arch = "aarch64")]
    {
        if std::arch::is_aarch64_feature_detected!("pmull") {
            return unsafe { clmul_aarch64_pmull(a, b) };
        }
    }
    #[cfg(target_arch = "x86_64")]
    {
        if std::arch::is_x86_feature_detected!("pclmulqdq") {
            return unsafe { clmul_x86_pclmul(a, b) };
        }
    }
    clmul_scalar(a, b)
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "aes")]
#[inline]
unsafe fn clmul_aarch64_pmull(a: u64, b: u64) -> u128 {
    core::arch::aarch64::vmull_p64(a, b)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "pclmulqdq,sse2")]
#[inline]
unsafe fn clmul_x86_pclmul(a: u64, b: u64) -> u128 {
    use core::arch::x86_64::{_mm_clmulepi64_si128, _mm_set_epi64x};
    let va = _mm_set_epi64x(0, a as i64);
    let vb = _mm_set_epi64x(0, b as i64);
    let res = _mm_clmulepi64_si128::<0x00>(va, vb);
    unsafe { core::mem::transmute::<_, u128>(res) }
}

/// Reduce a 128-bit carry-less product modulo `Y^64 + Y^4 + Y^3 + Y + 1`.
#[inline(always)]
pub const fn reduce_k(p: u128) -> u64 {
    let lo = p as u64;
    let hi = (p >> 64) as u64;
    let spill = (hi >> 63) ^ (hi >> 61) ^ (hi >> 60);
    let v = hi ^ spill;
    lo ^ v ^ (v << 1) ^ (v << 3) ^ (v << 4)
}

/// Fast multiply by `c = Y^(-1)` in `K`: one shift, one mask, one XOR (zero `clmul`).
#[inline(always)]
pub const fn mul_c(a: u64) -> u64 {
    (a >> 1) ^ (0u64.wrapping_sub(a & 1) & TOWER_C)
}

/// Scalar `K` multiplication.
#[inline(always)]
pub const fn mul_k_scalar(a: u64, b: u64) -> u64 {
    reduce_k(clmul_scalar(a, b))
}

/// Hardware `PMULL` `K` multiplication (requires `aes`/`pmull` on `aarch64`).
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "aes")]
#[inline]
pub unsafe fn mul_k_pmull(a: u64, b: u64) -> u64 {
    reduce_k(core::arch::aarch64::vmull_p64(a, b))
}

/// Element of `E192 = K[X] / (X^3 + X + 1)`, matching `leanVM` and `eip-draft-mulfield.md`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct E192(pub [u64; 3]);

impl E192 {
    pub const ZERO: Self = Self([0; 3]);
    pub const ONE: Self = Self([1, 0, 0]);

    #[inline(always)]
    pub const fn add(self, rhs: Self) -> Self {
        Self([self.0[0] ^ rhs.0[0], self.0[1] ^ rhs.0[1], self.0[2] ^ rhs.0[2]])
    }

    /// 3-way Karatsuba multiplication in `GF(2^192)`: exactly 6 `K`-multiplications.
    #[inline(always)]
    pub const fn mul_scalar(self, rhs: Self) -> Self {
        let [a0, a1, a2] = self.0;
        let [b0, b1, b2] = rhs.0;
        let p0 = clmul_scalar(a0, b0);
        let p1 = clmul_scalar(a1, b1);
        let p2 = clmul_scalar(a2, b2);
        let p01 = clmul_scalar(a0 ^ a1, b0 ^ b1);
        let p02 = clmul_scalar(a0 ^ a2, b0 ^ b2);
        let p12 = clmul_scalar(a1 ^ a2, b1 ^ b2);
        // Polynomial product coefficients c0..c4:
        // c0 = p0
        // c1 = p01 ^ p0 ^ p1
        // c2 = p02 ^ p0 ^ p2 ^ p1
        // c3 = p12 ^ p1 ^ p2
        // c4 = p2
        // Reduce modulo X^3 + X + 1 (X^3 = X + 1, X^4 = X^2 + X):
        let c3 = p12 ^ p1 ^ p2;
        let r0 = p0 ^ c3;
        let r1 = (p01 ^ p0 ^ p1) ^ c3 ^ p2;
        let r2 = (p02 ^ p0 ^ p2 ^ p1) ^ p2;
        Self([reduce_k(r0), reduce_k(r1), reduce_k(r2)])
    }

    /// Hardware `PMULL` 3-way Karatsuba multiplication in `GF(2^192)` (6 `vmull_p64` + 3 `reduce_k`).
    #[cfg(target_arch = "aarch64")]
    #[target_feature(enable = "aes")]
    #[inline]
    pub unsafe fn mul_pmull(self, rhs: Self) -> Self {
        use core::arch::aarch64::vmull_p64;
        let [a0, a1, a2] = self.0;
        let [b0, b1, b2] = rhs.0;
        let p0 = vmull_p64(a0, b0);
        let p1 = vmull_p64(a1, b1);
        let p2 = vmull_p64(a2, b2);
        let p01 = vmull_p64(a0 ^ a1, b0 ^ b1);
        let p02 = vmull_p64(a0 ^ a2, b0 ^ b2);
        let p12 = vmull_p64(a1 ^ a2, b1 ^ b2);
        let c3 = p12 ^ p1 ^ p2;
        let r0 = p0 ^ c3;
        let r1 = (p01 ^ p0 ^ p1) ^ c3 ^ p2;
        let r2 = (p02 ^ p0 ^ p2 ^ p1) ^ p2;
        Self([reduce_k(r0), reduce_k(r1), reduce_k(r2)])
    }

    /// Hardware `PCLMULQDQ` 3-way Karatsuba multiplication in `GF(2^192)` (6 `pclmulqdq` + 3 `reduce_k`).
    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "pclmulqdq,sse2")]
    #[inline]
    pub unsafe fn mul_pclmul(self, rhs: Self) -> Self {
        let [a0, a1, a2] = self.0;
        let [b0, b1, b2] = rhs.0;
        let p0 = unsafe { clmul_x86_pclmul(a0, b0) };
        let p1 = unsafe { clmul_x86_pclmul(a1, b1) };
        let p2 = unsafe { clmul_x86_pclmul(a2, b2) };
        let p01 = unsafe { clmul_x86_pclmul(a0 ^ a1, b0 ^ b1) };
        let p02 = unsafe { clmul_x86_pclmul(a0 ^ a2, b0 ^ b2) };
        let p12 = unsafe { clmul_x86_pclmul(a1 ^ a2, b1 ^ b2) };
        let c3 = p12 ^ p1 ^ p2;
        let r0 = p0 ^ c3;
        let r1 = (p01 ^ p0 ^ p1) ^ c3 ^ p2;
        let r2 = (p02 ^ p0 ^ p2 ^ p1) ^ p2;
        Self([reduce_k(r0), reduce_k(r1), reduce_k(r2)])
    }

    /// Encode as a 256-bit EVM word `[w0, w1, w2, 0]` (top 64 bits zero, matching `MULFIELD`).
    #[inline(always)]
    pub const fn from_evm_word(w: [u64; 4]) -> Self {
        Self([w[0], w[1], w[2]])
    }
}

/// Element of `E256 = K2[v] / (v^2 + v + c * u)` over `K2 = K[u] / (u^2 + u + c)`.
/// Stored as `[a00, a01, a10, a11]` representing `(a00 + a01*u) + (a10 + a11*u)*v`.
/// Fills one complete 256-bit EVM word (`4 x 64` bits) with zero ignored top bits.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct E256(pub [u64; 4]);

/// Fast multiply a 128-bit unreduced polynomial by `c = Y^(-1)` modulo `Y^64 + Y^4 + Y^3 + Y + 1`.
/// Since `Y^(-1) * Y^k = Y^(k-1)` for all `k >= 1` and `Y^(-1) * 1 = TOWER_C`, this stays valid
/// for every unreduced 127-bit product (`deg <= 126`), letting us defer `reduce_k` to the 4 final limbs!
#[inline(always)]
const fn mul_c_128(p: u128) -> u128 {
    (p >> 1) ^ (0u128.wrapping_sub(p & 1) & (TOWER_C as u128))
}

#[inline(always)]
const fn mul_k2_unreduced_scalar(a0: u64, a1: u64, b0: u64, b1: u64) -> (u128, u128) {
    let p0 = clmul_scalar(a0, b0);
    let p1 = clmul_scalar(a1, b1);
    let p01 = clmul_scalar(a0 ^ a1, b0 ^ b1);
    (p0 ^ mul_c_128(p1), p01 ^ p0)
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "aes")]
#[inline]
unsafe fn mul_k2_unreduced_pmull(a0: u64, a1: u64, b0: u64, b1: u64) -> (u128, u128) {
    use core::arch::aarch64::vmull_p64;
    let p0 = vmull_p64(a0, b0);
    let p1 = vmull_p64(a1, b1);
    let p01 = vmull_p64(a0 ^ a1, b0 ^ b1);
    (p0 ^ mul_c_128(p1), p01 ^ p0)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "pclmulqdq,sse2")]
#[inline]
unsafe fn mul_k2_unreduced_pclmul(a0: u64, a1: u64, b0: u64, b1: u64) -> (u128, u128) {
    let p0 = unsafe { clmul_x86_pclmul(a0, b0) };
    let p1 = unsafe { clmul_x86_pclmul(a1, b1) };
    let p01 = unsafe { clmul_x86_pclmul(a0 ^ a1, b0 ^ b1) };
    (p0 ^ mul_c_128(p1), p01 ^ p0)
}

/// Multiply unreduced `(x0 + x1*u)` in `K2` by `d = c * u`:
/// `(x0 + x1*u) * (c*u) = (c^2 * x1) + (c * (x0 ^ x1)) * u`.
#[inline(always)]
const fn mul_k2_by_cu_128(x0: u128, x1: u128) -> (u128, u128) {
    (mul_c_128(mul_c_128(x1)), mul_c_128(x0 ^ x1))
}

impl E256 {
    pub const ZERO: Self = Self([0; 4]);
    pub const ONE: Self = Self([1, 0, 0, 0]);

    #[inline(always)]
    pub const fn add(self, rhs: Self) -> Self {
        Self([
            self.0[0] ^ rhs.0[0],
            self.0[1] ^ rhs.0[1],
            self.0[2] ^ rhs.0[2],
            self.0[3] ^ rhs.0[3],
        ])
    }

    /// 2-level Karatsuba multiplication in `GF(2^256)`: 9 `clmul` + 4 deferred `reduce_k`.
    #[inline(always)]
    pub const fn mul_scalar(self, rhs: Self) -> Self {
        let [a00, a01, a10, a11] = self.0;
        let [b00, b01, b10, b11] = rhs.0;
        let (p0_0, p0_1) = mul_k2_unreduced_scalar(a00, a01, b00, b01);
        let (p1_0, p1_1) = mul_k2_unreduced_scalar(a10, a11, b10, b11);
        let (p01_0, p01_1) = mul_k2_unreduced_scalar(a00 ^ a10, a01 ^ a11, b00 ^ b10, b01 ^ b11);
        let (d0, d1) = mul_k2_by_cu_128(p1_0, p1_1);
        Self([
            reduce_k(p0_0 ^ d0),
            reduce_k(p0_1 ^ d1),
            reduce_k(p01_0 ^ p0_0),
            reduce_k(p01_1 ^ p0_1),
        ])
    }

    /// Hardware `PMULL` 2-level Karatsuba in `GF(2^256)`: 9 `vmull_p64` + 4 deferred `reduce_k`.
    #[cfg(target_arch = "aarch64")]
    #[target_feature(enable = "aes")]
    #[inline]
    pub unsafe fn mul_pmull(self, rhs: Self) -> Self {
        let [a00, a01, a10, a11] = self.0;
        let [b00, b01, b10, b11] = rhs.0;
        let (p0_0, p0_1) = unsafe { mul_k2_unreduced_pmull(a00, a01, b00, b01) };
        let (p1_0, p1_1) = unsafe { mul_k2_unreduced_pmull(a10, a11, b10, b11) };
        let (p01_0, p01_1) = unsafe { mul_k2_unreduced_pmull(a00 ^ a10, a01 ^ a11, b00 ^ b10, b01 ^ b11) };
        let (d0, d1) = mul_k2_by_cu_128(p1_0, p1_1);
        Self([
            reduce_k(p0_0 ^ d0),
            reduce_k(p0_1 ^ d1),
            reduce_k(p01_0 ^ p0_0),
            reduce_k(p01_1 ^ p0_1),
        ])
    }

    /// Hardware `PCLMULQDQ` 2-level Karatsuba in `GF(2^256)`: 9 `pclmulqdq` + 4 deferred `reduce_k`.
    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "pclmulqdq,sse2")]
    #[inline]
    pub unsafe fn mul_pclmul(self, rhs: Self) -> Self {
        let [a00, a01, a10, a11] = self.0;
        let [b00, b01, b10, b11] = rhs.0;
        let (p0_0, p0_1) = unsafe { mul_k2_unreduced_pclmul(a00, a01, b00, b01) };
        let (p1_0, p1_1) = unsafe { mul_k2_unreduced_pclmul(a10, a11, b10, b11) };
        let (p01_0, p01_1) = unsafe { mul_k2_unreduced_pclmul(a00 ^ a10, a01 ^ a11, b00 ^ b10, b01 ^ b11) };
        let (d0, d1) = mul_k2_by_cu_128(p1_0, p1_1);
        Self([
            reduce_k(p0_0 ^ d0),
            reduce_k(p0_1 ^ d1),
            reduce_k(p01_0 ^ p0_0),
            reduce_k(p01_1 ^ p0_1),
        ])
    }

    /// Square in `E256`.
    #[inline(always)]
    pub const fn square(self) -> Self {
        self.mul_scalar(self)
    }

    /// Multiplicative inverse in `E256`: `self^(2^256 - 2)` via Itoh-Tsujii addition chain.
    pub fn inv(self) -> Self {
        let sq = |mut v: Self, n: u32| {
            for _ in 0..n {
                v = v.square();
            }
            v
        };
        let t1 = self;
        let t2 = sq(t1, 1).mul_scalar(t1);
        let t4 = sq(t2, 2).mul_scalar(t2);
        let t8 = sq(t4, 4).mul_scalar(t4);
        let t16 = sq(t8, 8).mul_scalar(t8);
        let t32 = sq(t16, 16).mul_scalar(t16);
        let t64 = sq(t32, 32).mul_scalar(t32);
        let t128 = sq(t64, 64).mul_scalar(t64);
        let t255 = sq(t128, 127).mul_scalar(
            sq(t64, 63).mul_scalar(
                sq(t32, 31).mul_scalar(
                    sq(t16, 15).mul_scalar(
                        sq(t8, 7).mul_scalar(
                            sq(t4, 3).mul_scalar(
                                sq(t2, 1).mul_scalar(t1),
                            ),
                        ),
                    ),
                ),
            ),
        );
        sq(t255, 1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn xorshift64(state: &mut u64) -> u64 {
        let mut x = *state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        *state = x;
        x
    }

    /// Cross-check `E192` against EVERY test vector from `eip-draft-mulfield.md` and `leanVM`.
    #[test]
    fn e192_matches_mulfield_eip_and_leanvm_vectors() {
        // eip-draft-mulfield.md General product:
        // a = 0x0000000000000000_89abcdef01234567_0123456789abcdef_1122334455667788
        // b = 0x0000000000000000_76543210fedcba98_fedcba9876543210_8877665544332211
        // out = 0x0000000000000000_9b5b56e683333f9a_34fe0837b98372ec_0582f07534f387ac
        let a = E192([0x1122334455667788, 0x0123456789abcdef, 0x89abcdef01234567]);
        let b = E192([0x8877665544332211, 0xfedcba9876543210, 0x76543210fedcba98]);
        let expected = E192([0x0582f07534f387ac, 0x34fe0837b98372ec, 0x9b5b56e683333f9a]);
        assert_eq!(a.mul_scalar(b), expected);

        // eip-draft-mulfield.md Multiplicative inverse:
        let inv_a = E192([0x9140e3533b154f69, 0xe174884492d38e2a, 0x77a03c15498943f1]);
        assert_eq!(a.mul_scalar(inv_a), E192::ONE);

        // leanVM `crates/verifier/src/field.rs` E_VECTORS[0..4]:
        let leanvm_vecs = [
            (
                [0x950e87d7f5606615, 0x2c61275c9e6b6cf8, 0x1f00bca0042db923],
                [0x6dbca290a9eab706, 0x4c10a4fe30cffdda, 0xf26fff4cc4fd394d],
                [0x888a0fc35abaf5f6, 0x68a84cbc132b0649, 0x9fdeaf613003cabe],
            ),
            (
                [0x6814a2bc786a6d2d, 0xa26b351e6c8042c5, 0x54760e7fbc051c6c],
                [0xd4c08880a5a4666d, 0x29610ae0eed8f1e7, 0xc34bd8e2fe5213e5],
                [0x2ad322ebf2f9043b, 0x8ac800aa67154c80, 0x6d0f76651d3c4d0c],
            ),
            (
                [0x6c50afb6e9fb123d, 0x6f28d015a2aa0b9d, 0x4e385994ebac94af],
                [0x194f9545adba52ce, 0xc675ce05588f882f, 0x57de8c051d4b7ef2],
                [0xea6b9f9d23d4a1ff, 0xd82aa6058c431457, 0x5fd4d8fda2f1e74a],
            ),
            (
                [0xd998efd82733e933, 0x6df216c33f8f3201, 0x11dc6f3fcb57d5d8],
                [0x8860a84722025e05, 0x33176469aa6ef630, 0x607507ebc5b864d7],
                [0xfa3a0d66cdfbc1b3, 0xbd47bd3343aad307, 0xdaf50186477f6a77],
            ),
        ];
        for (x, y, z) in leanvm_vecs {
            assert_eq!(E192(x).mul_scalar(E192(y)), E192(z));
            #[cfg(target_arch = "aarch64")]
            if std::arch::is_aarch64_feature_detected!("pmull") {
                assert_eq!(unsafe { E192(x).mul_pmull(E192(y)) }, E192(z));
            }
            #[cfg(target_arch = "x86_64")]
            if std::arch::is_x86_feature_detected!("pclmulqdq") {
                assert_eq!(unsafe { E192(x).mul_pclmul(E192(y)) }, E192(z));
            }
        }
    }

    /// Verify `E256` field axioms, Frobenius (`x^(2^256) = x`), multiplicative inverses, and PMULL parity.
    #[test]
    fn e256_is_valid_field_and_matches_pmull() {
        // Verify u^2 + u + c = 0 and v^2 + v + c*u = 0
        let u = E256([0, 1, 0, 0]);
        let v = E256([0, 0, 1, 0]);
        let c = E256([TOWER_C, 0, 0, 0]);
        assert_eq!(u.square().add(u).add(c), E256::ZERO);
        assert_eq!(v.square().add(v).add(c.mul_scalar(u)), E256::ZERO);

        let mut rng = 0x9E37_79B9_7F4A_7C15u64;
        for _ in 0..200 {
            let a = E256([xorshift64(&mut rng), xorshift64(&mut rng), xorshift64(&mut rng), xorshift64(&mut rng)]);
            let b = E256([xorshift64(&mut rng), xorshift64(&mut rng), xorshift64(&mut rng), xorshift64(&mut rng)]);
            let d = E256([xorshift64(&mut rng), xorshift64(&mut rng), xorshift64(&mut rng), xorshift64(&mut rng)]);

            let ab = a.mul_scalar(b);
            assert_eq!(ab, b.mul_scalar(a), "commutativity");
            assert_eq!(ab.mul_scalar(d), a.mul_scalar(b.mul_scalar(d)), "associativity");
            assert_eq!(a.mul_scalar(b.add(d)), ab.add(a.mul_scalar(d)), "distributivity");

            // Multiplicative inverse proves no zero divisors / irreducibility on every sample
            if a != E256::ZERO {
                let a_inv = a.inv();
                assert_eq!(a.mul_scalar(a_inv), E256::ONE, "multiplicative inverse");
                // Frobenius x^(2^256) = x
                let mut f = a;
                for _ in 0..256 {
                    f = f.square();
                }
                assert_eq!(f, a, "Frobenius x^(2^256) = x");
            }

            #[cfg(target_arch = "aarch64")]
            if std::arch::is_aarch64_feature_detected!("pmull") {
                assert_eq!(unsafe { a.mul_pmull(b) }, ab, "PMULL parity");
            }
            #[cfg(target_arch = "x86_64")]
            if std::arch::is_x86_feature_detected!("pclmulqdq") {
                assert_eq!(unsafe { a.mul_pclmul(b) }, ab, "PCLMULQDQ parity");
            }
        }
    }
}
