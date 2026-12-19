# leanpcs-field-bench

> **Update (Dec 19, 2026):** `MULFIELD` should stay on `GF(2^192)`. After this repo was published against `leanVM#1179`'s `[BCHKS25]` searcher (`72bc6402`), [`f3e694d1`](https://github.com/leanEthereum/leanVM/commit/f3e694d1) ported [DKT26 Thm 4.4](https://eprint.iacr.org/2026/2056) (`0-16` bits per-level fold grinding) and [`f60bae83`](https://github.com/leanEthereum/leanVM/commit/f60bae83) dropped `leanPCS` back to 1 OOD answer (`40 B` `SHAKE256-320` root + `24 B` OOD = `64 B`, exact `2` EVM slots). PCS-layer changes like affine combiners can trim the remaining grinding; see the discussion on [`ethresear.ch/t/26462`](https://ethresear.ch/t/26462).

Formal Lean 4 proofs and Rust benchmarks showing that **`GF(2^192)` hits a provable 160-bit `[BCHKS25]` soundness wall in `leanVM` and `leanPCS` (`leanVM#1179`) for every polynomial size `n >= 20`**, and comparing all four engineering responses before `MULFIELD` (`0x1f`) freezes `GF(2^192)` on Ethereum mainnet.

![GF(2^192) vs GF(2^256) 160-bit provable soundness wall](assets/leanpcs_field_wall.png)

## Key Findings

1. **Exact `[BCHKS25]` Theorem 4.6 fold-soundness impossibility on `GF(2^192)` at 160 bits:**
   - In `leanVM` (`crates/verifier/tests/whir_table/search.rs`) and `leanPCS` (`leanVM#1179`, ZOOK `ePrint 2026/391`), each WHIR level folds 4 variables while reducing the domain by 1 bit (`c -> c - 4`, `r -> r + 3`).
   - Because `[BCHKS25]`'s mutual correlated agreement (MCA) term scales as `((theta + 1/2)^5 * N) / (rho^(3/2) * |E|)`, the squared ratio `N^5 / D^3` has bit-exponent `2c + 5r`, which increases by `+7` (`+3.5` bits of fold-soundness loss) at every subsequent WHIR level.
   - Kernel-checked in Lean 4 ([LeanPcsField/BchksWall.lean](LeanPcsField/BchksWall.lean)): at `160` bits on `GF(2^192)`, **any** level with `2c + 5r >= 48` is impossible for every `theta >= 3`. Both plain `leanVM` WHIR and `leanPCS` ZOOK-WHIR (`R = 1/2`) fail for **every `n >= 20`**, and Level 0 itself fails for **every `n >= 28`** (and `n >= 26` at `R = 1/4`). At `n = 18` in ZOOK-WHIR, the query-to-seed feedback loop inflates total queries `+80%` (`352 -> 634`, `L0: 244 -> 469`).
2. **Fold grinding cannot rescue `GF(2^192)` across `n <= 32` (`MAX_PCS_VARIABLES`):**
   - Even at the minimum `theta = 3`, clearing `160` bits on `GF(2^192)` requires at least `12` bits of grinding per fold round at `n = 24` (`L4: 148.43 b`), `20` bits at `n = 28` (`L5: 140.93 b`), and `27` bits at `n = 32` (`L6: 133.43 b`) across up to 30 fold rounds.
3. **`GF(2^256)` beats `GF(2^192)` + Unique Decoding on BOTH proof size and verifier hashing, while fitting in one 256-bit EVM word:**
   - Dropping Johnson list decoding for unique decoding (`gamma < (1 - rho)/2`) keeps `GF(2^192)` provable, but explodes inner-level queries (`144-157` per level), producing `871.9 KB` proofs and `18,149` verifier Merkle Keccak permutations at `n = 28, R = 1/2` (`1,119.3 KB` at `n = 32`).
   - Upgrading `MULFIELD` and `leanPCS` to the Artin-Schreier quadratic tower `K -> K2 = K[u]/(u^2 + u + c) -> E256 = K2[v]/(v^2 + v + c*u)` (`c = Y^(-1) = 0x8000_0000_0000_000d`, proved irreducible in [LeanPcsField/Tower256.lean](LeanPcsField/Tower256.lean)) clears `160-bit` provable `[BCHKS25]` soundness through `n = 32` with zero fold grinding: **`445.0 KB` (`-49.0%`) and `8,973` Keccak permutations (`-50.6%`)** at `n = 28` (`32B` hashes), or **`496.8 KB`** with `40B` `SHAKE256-320` hashes (same `8,973` Keccak permutations because `2 * 40 B = 80 B <= 136 B`).
   - `GF(2^256)` uses all 256 bits of an EVM word (eliminating `MULFIELD`'s 64 ignored top bits and malleability check), lifts the largest proper subfield from `GF(2^96)` to `GF(2^128)`, and leaves `64` bits of Schwartz-Zippel headroom at `n = 32` (versus `0` bits above `160` on `GF(2^192)`).
4. **Honest trade-offs of `GF(2^256)` vs. `GF(2^192)`:**
   - **Field multiplication cost:** 2-level Karatsuba uses `9` `clmul` (`K`-mults) + `4` deferred reductions vs. `6` `clmul` + `3` reductions (`1.50x` arithmetic). Measured on Apple M2 Pro (`p10` of 15 trials, `cargo run --release --target aarch64-apple-darwin --bin bench`):
     - Portable scalar (no `clmul`): `39.13 ns/op` (`GF(2^192)`) vs. `56.47 ns/op` (`GF(2^256)`, **`1.44x`**).
     - ARM64 `PMULL` (dependent latency): `9.49 ns/op` vs. `13.84 ns/op` (**`1.46x`**, `+4.35 ns/op`).
     - ARM64 `PMULL` (4x independent throughput): `2.84 ns/op` vs. `5.64 ns/op` (**`1.98x`**).
   - **Wire encoding:** `32 B` vs. `24 B` per extension-field element (`+33.3%` per claim coordinate / OOD point / transcript scalar), though `32 B` matches EVM word alignment natively.
   - **Unproved capacity conjecture alternative:** If Ethereum accepts an unproved capacity conjecture (`gamma = 1 - rho`, relinquishing Lean 4 `[BCHKS25]` formal soundness), `GF(2^192)` reaches `219.7 KB` at `n = 28`.
   - **Separate 32-byte hash gap:** Both `eip-draft_leanPCS.md` (`root`, `statement`, `piop_id`) and `EIP-8288` (`data_hash`, `verification_key_hash = PK.seed (16B) || PK.root (16B)`) still use 32-byte digests (`128b` classical / `102.4b` CNS / `85.3b` BHT collision resistance), and `EIP-8288` cannot pack 160-bit `leanSPHINCS`'s 40-byte public key without hashing or widening.

## Summary Tables

### `leanPCS` (ZOOK-WHIR, `R = 1/2`, `grind = 17`) Query Counts

| `n` | `GF(2^192)` @ `128b` (`#1179` exact) | `GF(2^192)` @ `160b` (`[BCHKS25]`) | `GF(2^256)` @ `160b` (`[BCHKS25]`) |
|---:|---|---|---|
| `18` | `[244, 62, 46]` (`352` q) | `[469, 93, 72]` (`634` q, `+80%`) | `[323, 82, 63]` (`468` q) |
| `20` | `[228, 58, 36, 34]` | **FAILS L3** (`max_fold = 158.05 b`) | `[294, 74, 47, 47]` |
| `24` | `[224, 56, 33, 24, 23]` | **FAILS L1** (`max_fold = 159.55 b`) | `[287, 72, 42, 31, 30]` (`+28.3%`) |
| `28` | `[225, 56, 32, 23, 18, 17]` | **FAILS L0** (`max_fold = 159.05 b`) | `[287, 72, 41, 29, 23, 22]` (`+27.8%`) |
| `32` | `[227, 56, 32, 23, 18, 15, 14]` | **FAILS L0** (`max_fold = 155.05 b`) | `[287, 72, 41, 29, 23, 19, 18]` (`+27.0%`) |

### Plain WHIR Proof Size & Verifier Merkle Keccak (`R = 1/2`, `grind = 17`)

| Config | `n = 24` Proof / Keccak | `n = 28` Proof / Keccak | `n = 32` Proof / Keccak | Provable `[BCHKS25]` in Lean 4? |
|---|---:|---:|---:|---|
| `GF(2^192)` `128b` BCHKS (`32B`, baseline) | `278.2 KB` / `5,341` | `335.3 KB` / `7,025` | `395.2 KB` / `8,807` | Yes (128b only) |
| `GF(2^192)` `160b` BCHKS (`0` fold grind) | **IMPOSSIBLE** (`L1`) | **IMPOSSIBLE** (`L0`) | **IMPOSSIBLE** (`L0`) | No (`>=12/20/27b` fold grind) |
| `GF(2^192)` `160b` Unique Decoding (`32B`) | `656.0 KB` / `12,403` | `871.9 KB` / `18,149` | `1,119.3 KB` / `24,904` | Yes (unique decoding) |
| `GF(2^256)` `160b` BCHKS (`32B` hash) | `371.9 KB` / `6,846` | `445.0 KB` / `8,973` | `520.2 KB` / `11,188` | **Yes (full 160b Johnson)** |
| `GF(2^256)` `160b` BCHKS (`40B` hash) | `407.8 KB` / `6,846` | `496.8 KB` / `8,973` | `588.7 KB` / `11,188` | **Yes (160b field + classical hash)** |
| `GF(2^192)` `160b` Capacity Conjecture (`32B`) | `183.8 KB` / `3,573` | `219.7 KB` / `4,638` | `256.7 KB` / `5,746` | No (conjectured) |

## Reproducing Everything

```bash
# 1. Verify all Lean 4 exact-integer proofs (Lean 4.36.0, zero sorry, zero floats)
lake build --wfail

# 2. Run Rust unit tests (EIP MULFIELD + leanVM KATs, GF(2^256) field axioms, exact WHIR table checks)
cd rust && cargo test --release

# 3. Run stabilized MULFIELD microbenchmarks + full WHIR proof-size report
#    (On Apple Silicon with x86_64 default toolchain, add: --target aarch64-apple-darwin)
cargo run --release --bin bench

# 4. Regenerate the 2-panel chart
cd .. && uv run --with matplotlib python3 scripts/plot_chart.py
```

## License

Dual-licensed under MIT or Apache-2.0.
