//! Stabilized microbenchmarks (`p10` of 15 trials after warmup) for `MULFIELD` `GF(2^192)` vs. `GF(2^256)`
//! (hardware `PMULL` + portable plain-integer scalar fallback), plus complete WHIR parameter & proof-size tables.

use std::hint::black_box;
use std::time::Instant;

use leanpcs_field_bench::field::{E192, E256};
use leanpcs_field_bench::whir_model::{
    SoundnessMode, estimate_proof_cost, search_plain_whir, search_zook_whir,
};

const TRIALS: usize = 15;
const ITERS_SCALAR: usize = 200_000;
const ITERS_HW: usize = 5_000_000;

fn bench_p10<F: FnMut()>(iters: usize, mut f: F) -> f64 {
    // Warmup
    for _ in 0..3 {
        f();
    }
    let mut ns = Vec::with_capacity(TRIALS);
    for _ in 0..TRIALS {
        let t0 = Instant::now();
        f();
        let elapsed = t0.elapsed().as_nanos() as f64;
        ns.push(elapsed / iters as f64);
    }
    ns.sort_by(|a, b| a.partial_cmp(b).unwrap());
    // p10 = 2nd fastest of 15 trials (filters macOS OS preemption spikes)
    ns[1]
}

fn main() {
    println!("=== MULFIELD Microbenchmark: GF(2^192) vs GF(2^256) (p10 of {TRIALS} trials) ===");

    let a192 = black_box(E192([0x1122334455667788, 0x0123456789abcdef, 0x89abcdef01234567]));
    let b192 = black_box(E192([0x8877665544332211, 0xfedcba9876543210, 0x76543210fedcba98]));
    let a256 = black_box(E256([0x1122334455667788, 0x0123456789abcdef, 0x89abcdef01234567, 0xdeadbeefcafebabe]));
    let b256 = black_box(E256([0x8877665544332211, 0xfedcba9876543210, 0x76543210fedcba98, 0x0123456789abcdef]));

    // Dependent-chain latency AND 4-way independent throughput
    let sc192_lat = bench_p10(ITERS_SCALAR, || {
        let mut acc = a192;
        for _ in 0..ITERS_SCALAR {
            acc = acc.mul_scalar(b192);
        }
        black_box(acc);
    });
    let sc256_lat = bench_p10(ITERS_SCALAR, || {
        let mut acc = a256;
        for _ in 0..ITERS_SCALAR {
            acc = acc.mul_scalar(b256);
        }
        black_box(acc);
    });
    println!(
        "Portable scalar (no clmul): GF(2^192) = {sc192_lat:6.2} ns/op | GF(2^256) = {sc256_lat:6.2} ns/op ({:.2}x)",
        sc256_lat / sc192_lat
    );

    #[cfg(target_arch = "aarch64")]
    if std::arch::is_aarch64_feature_detected!("pmull") {
        let pm192_lat = bench_p10(ITERS_HW, || {
            let mut acc = a192;
            unsafe {
                for _ in 0..ITERS_HW {
                    acc = acc.mul_pmull(b192);
                }
            }
            black_box(acc);
        });
        let pm256_lat = bench_p10(ITERS_HW, || {
            let mut acc = a256;
            unsafe {
                for _ in 0..ITERS_HW {
                    acc = acc.mul_pmull(b256);
                }
            }
            black_box(acc);
        });
        let pm192_tp = bench_p10(ITERS_HW, || {
            let (mut x0, mut x1, mut x2, mut x3) = (a192, b192, a192.add(b192), E192::ONE);
            unsafe {
                for _ in 0..(ITERS_HW / 4) {
                    x0 = x0.mul_pmull(b192);
                    x1 = x1.mul_pmull(a192);
                    x2 = x2.mul_pmull(b192);
                    x3 = x3.mul_pmull(a192);
                }
            }
            black_box((x0, x1, x2, x3));
        });
        let pm256_tp = bench_p10(ITERS_HW, || {
            let (mut x0, mut x1, mut x2, mut x3) = (a256, b256, a256.add(b256), E256::ONE);
            unsafe {
                for _ in 0..(ITERS_HW / 4) {
                    x0 = x0.mul_pmull(b256);
                    x1 = x1.mul_pmull(a256);
                    x2 = x2.mul_pmull(b256);
                    x3 = x3.mul_pmull(a256);
                }
            }
            black_box((x0, x1, x2, x3));
        });
        println!(
            "ARM64 PMULL (latency):      GF(2^192) = {pm192_lat:6.2} ns/op | GF(2^256) = {pm256_lat:6.2} ns/op ({:.2}x)",
            pm256_lat / pm192_lat
        );
        println!(
            "ARM64 PMULL (4x thruput):   GF(2^192) = {pm192_tp:6.2} ns/op | GF(2^256) = {pm256_tp:6.2} ns/op ({:.2}x)",
            pm256_tp / pm192_tp
        );
    }

    #[cfg(target_arch = "x86_64")]
    if std::arch::is_x86_feature_detected!("pclmulqdq") {
        let pm192_lat = bench_p10(ITERS_HW, || {
            let mut acc = a192;
            unsafe {
                for _ in 0..ITERS_HW {
                    acc = acc.mul_pclmul(b192);
                }
            }
            black_box(acc);
        });
        let pm256_lat = bench_p10(ITERS_HW, || {
            let mut acc = a256;
            unsafe {
                for _ in 0..ITERS_HW {
                    acc = acc.mul_pclmul(b256);
                }
            }
            black_box(acc);
        });
        println!(
            "x86_64 PCLMULQDQ (latency): GF(2^192) = {pm192_lat:6.2} ns/op | GF(2^256) = {pm256_lat:6.2} ns/op ({:.2}x)",
            pm256_lat / pm192_lat
        );
    }

    println!("\n=== leanPCS (ZOOK-WHIR, R=1/2, grind=17) Query Counts ===");
    for n in [18, 20, 22, 24, 26, 28, 30, 32] {
        let q192_128 = search_zook_whir(192.0, 128.0, 17, n, 1);
        let q192_160 = search_zook_whir(192.0, 160.0, 17, n, 1);
        let q256_160 = search_zook_whir(256.0, 160.0, 17, n, 1);
        println!("n={n:2}: 192b@128={q192_128:?} | 192b@160={q192_160:?} | 256b@160={q256_160:?}");
    }

    println!("\n=== Plain WHIR Proof Size (KB) & Verifier Merkle Keccak (R=1/2, grind=17) ===");
    for n in [24, 28, 32] {
        println!("\n--- n = {n} ---");
        let configs = [
            ("GF(2^192) 128b BCHKS (32B hash, base)", 192.0, 24, 32, 128.0, 0, SoundnessMode::BchksJohnson),
            ("GF(2^192) 160b BCHKS (32B hash)      ", 192.0, 24, 32, 160.0, 0, SoundnessMode::BchksJohnson),
            ("GF(2^192) 160b Unique (32B hash)     ", 192.0, 24, 32, 160.0, 0, SoundnessMode::UniqueDecoding),
            ("GF(2^192) 160b Unique (40B hash)     ", 192.0, 24, 40, 160.0, 0, SoundnessMode::UniqueDecoding),
            ("GF(2^256) 160b BCHKS (32B hash)      ", 256.0, 32, 32, 160.0, 0, SoundnessMode::BchksJohnson),
            ("GF(2^256) 160b BCHKS (40B hash)      ", 256.0, 32, 40, 160.0, 0, SoundnessMode::BchksJohnson),
            ("GF(2^192) 160b Capacity conj. (32B)  ", 192.0, 24, 32, 160.0, 0, SoundnessMode::CapacityConjecture),
        ];
        for (label, lq, eb, db, sec, fg, mode) in configs {
            match search_plain_whir(lq, sec, 17, fg, n, 1, mode) {
                Ok(lvs) => {
                    let c = estimate_proof_cost(&lvs, eb, db);
                    println!(
                        "  {label}: {:6.1} KB | q={:4} | Keccak={:6.0} | [leaf={:5.1} KB, merkle={:5.1} KB]",
                        c.total_bytes / 1024.0,
                        c.total_queries,
                        c.merkle_keccak_perms,
                        c.leaf_bytes as f64 / 1024.0,
                        c.merkle_bytes / 1024.0
                    );
                }
                Err((lv, fb)) => println!("  {label}: IMPOSSIBLE (fails at L{lv}, max_fold={fb:.2}b)"),
            }
        }
    }
}
