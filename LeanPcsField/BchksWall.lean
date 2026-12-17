/-!
# Exact `[BCHKS25]` Theorem 4.6 Fold-Soundness Wall for `GF(2^192)` at 160-Bit Security

This module formalizes exact, float-free integer inequalities for the mutual correlated agreement
(MCA) fold-soundness term of `[BCHKS25]` Theorem 4.6 as instantiated in `leanEthereum/leanVM`
(`crates/verifier/tests/whir_table/search.rs`) and `leanPCS` (`leanVM#1179`,
`crates/lean_pcs/verifier/tests/whir_table/search.rs`).

## Exact Algebraic Lower Bound (Zero Approximations)

For a Reed-Solomon code of block length `N` and degree `D` (reduced rate `rho = D / N`) at Johnson
parameter `theta >= 3`, the MCA fold-error numerator is:

  `mca = ((2 * (theta + 1/2)^5 + 3 * (theta + 1/2) * gamma * rho) * N) / (3 * rho^(3/2))`
        `+ (theta + 1/2) / sqrt(rho)`.

Since `3 * (theta + 1/2) * gamma * rho >= 0`, `(theta + 1/2) / sqrt(rho) > 0`, `2 * L > 0`, and
`theta >= 3` implies `2 * theta + 1 >= 7`:

  `2 * L + mca > (2 * (7/2)^5 / 3) * N / (D / N)^(3/2) = (16807 / 48) * N^(5/2) / D^(3/2)`.

Squaring both sides removes all square roots. For the fold error `(2 * L + mca) / 2^logQ` to be
strictly below `2^-(sec - foldGrind)` at ANY `theta >= 3`, it is necessary that:

  `16807^2 * N^5 < 48^2 * D^3 * 2^(2 * (logQ - (sec - foldGrind)))`.

Whenever the reverse inequality (`>=`) holds, NO `theta >= 3` can achieve `sec` bits of provable
`[BCHKS25]` fold soundness with `foldGrind` bits of per-fold-round grinding.
-/

namespace LeanPcsField.BchksWall

/-- `16807 = 7^5`, the exact numerator of `2 * (7/2)^5 / 3 = 16807 / 48`. -/
def minHalfFifthNum : Nat := 7 ^ 5

/-- `48 = 3 * 2^4`, the exact denominator of `2 * (7/2)^5 / 3 = 16807 / 48`. -/
def minHalfFifthDen : Nat := 3 * 2 ^ 4

/-- Pure-`Nat` squared monotonicity: for every `theta >= 3`, `(2 * theta + 1)^5 >= 7^5`. -/
theorem two_mul_add_one_pow_five_ge {theta : Nat} (h : 3 ≤ theta) :
    minHalfFifthNum ≤ (2 * theta + 1) ^ 5 := by
  have h7 : 7 ≤ 2 * theta + 1 := by omega
  have h2 : 7 ^ 2 ≤ (2 * theta + 1) ^ 2 := Nat.pow_le_pow_left h7 2
  have h5 : 7 ^ 5 ≤ (2 * theta + 1) ^ 5 := Nat.pow_le_pow_left h7 5
  exact h5

/-- Pure-`Nat` necessary condition for `[BCHKS25]` Thm 4.6 fold soundness at `(N, D, logQ, targetBits)`
at a specific `theta`. If this fails at `theta = 3`, it fails for every `theta >= 3`. -/
def bchksFoldPossibleAt (theta N D logQ targetBits : Nat) : Prop :=
  ((2 * theta + 1) ^ 5) ^ 2 * N ^ 5 <
    minHalfFifthDen ^ 2 * D ^ 3 * 2 ^ (2 * (logQ - targetBits))

/-- If the `theta = 3` lower bound already violates the target, then EVERY `theta >= 3` fails. -/
theorem bchksFoldImpossible_forall {N D logQ targetBits : Nat}
    (h3 : minHalfFifthDen ^ 2 * D ^ 3 * 2 ^ (2 * (logQ - targetBits)) ≤
          minHalfFifthNum ^ 2 * N ^ 5) :
    ∀ theta : Nat, 3 ≤ theta → ¬ bchksFoldPossibleAt theta N D logQ targetBits := by
  intro theta htheta hpos
  unfold bchksFoldPossibleAt at hpos
  have hpow : minHalfFifthNum ≤ (2 * theta + 1) ^ 5 := two_mul_add_one_pow_five_ge htheta
  have hsq : minHalfFifthNum ^ 2 ≤ ((2 * theta + 1) ^ 5) ^ 2 := Nat.pow_le_pow_left hpow 2
  have hmul : minHalfFifthNum ^ 2 * N ^ 5 ≤ ((2 * theta + 1) ^ 5) ^ 2 * N ^ 5 :=
    Nat.mul_le_mul_right (N ^ 5) hsq
  exact Nat.not_lt.mpr (Nat.le_trans h3 hmul) hpos

/-! ### Exact WHIR Ladder Exponent Drift (`+3.5` bits per level) -/

/-- For a WHIR level with `c` message-column variables (`D = 2^c - 1 < 2^c`) and inverse-rate
exponent `r` (`N = 2^(c + r)`), the squared `N^5 / D^3` factor has bit-exponent `2c + 5r`
(since `N^5 / (2^c)^3 = 2^(2c + 5r)` and `D < 2^c` only makes the ratio strictly larger). -/
def ladderDriftExp (c r : Nat) : Nat := 2 * c + 5 * r

/-- Each subsequent WHIR fold step (`fold = 4`, domain reduction `red = 1`, so `c' = c - 4` and
`r' = r + 3`) increases the squared MCA exponent `2c + 5r` by exactly `7` (i.e. `+3.5` bits of
fold-soundness loss per WHIR level). -/
theorem ladder_subsequent_step_drift (c r : Nat) (hc : 4 ≤ c) :
    ladderDriftExp (c - 4) (r + 3) = ladderDriftExp c r + 7 := by
  unfold ladderDriftExp
  omega

/-- The initial WHIR fold step (`fold = 6`, initial domain reduction `red = 3`, so `r' = r + 3`,
followed by `c' = c - 4`) increases `2c + 5r` by `7` as well. -/
theorem ladder_initial_to_l1_drift (n r0 : Nat) (hn : 10 ≤ n) :
    ladderDriftExp (n - 10) (r0 + 3) = ladderDriftExp (n - 6) r0 + 7 := by
  unfold ladderDriftExp
  omega

/-- Because `D = 2^c - 1 < 2^c`, the exact `N^5 / D^3` threshold is strictly harder than the
asymptotic `2^(2c + 5r)` threshold: if `2^(2c + 5r)` already violates the bound, exact `(N, D)`
certainly does. -/
theorem bchksFoldImpossible_of_exp {c r logQ targetBits : Nat}
    (hexp : minHalfFifthDen ^ 2 * 2 ^ (2 * (logQ - targetBits)) ≤
            minHalfFifthNum ^ 2 * 2 ^ (2 * c + 5 * r)) :
    ∀ theta : Nat, 3 ≤ theta →
      ¬ bchksFoldPossibleAt theta (2 ^ (c + r)) (2 ^ c - 1) logQ targetBits := by
  apply bchksFoldImpossible_forall
  have hD : 2 ^ c - 1 ≤ 2 ^ c := Nat.sub_le _ _
  have hD3 : (2 ^ c - 1) ^ 3 ≤ (2 ^ c) ^ 3 := Nat.pow_le_pow_left hD 3
  have hN5 : (2 ^ (c + r)) ^ 5 = 2 ^ (2 * c + 5 * r) * (2 ^ c) ^ 3 := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    omega
  have h1 : minHalfFifthDen ^ 2 * (2 ^ c - 1) ^ 3 * 2 ^ (2 * (logQ - targetBits)) ≤
            minHalfFifthDen ^ 2 * (2 ^ c) ^ 3 * 2 ^ (2 * (logQ - targetBits)) := by
    apply Nat.mul_le_mul_right
    exact Nat.mul_le_mul_left _ hD3
  have h2 : minHalfFifthDen ^ 2 * (2 ^ c) ^ 3 * 2 ^ (2 * (logQ - targetBits)) =
            minHalfFifthDen ^ 2 * 2 ^ (2 * (logQ - targetBits)) * (2 ^ c) ^ 3 := by
    rw [Nat.mul_right_comm]
  have h3 : minHalfFifthDen ^ 2 * 2 ^ (2 * (logQ - targetBits)) * (2 ^ c) ^ 3 ≤
            minHalfFifthNum ^ 2 * 2 ^ (2 * c + 5 * r) * (2 ^ c) ^ 3 :=
    Nat.mul_le_mul_right _ hexp
  have h4 : minHalfFifthNum ^ 2 * 2 ^ (2 * c + 5 * r) * (2 ^ c) ^ 3 =
            minHalfFifthNum ^ 2 * (2 ^ (c + r)) ^ 5 := by
    rw [hN5, Nat.mul_assoc]
  exact Nat.le_trans h1 (h2 ▸ Nat.le_trans h3 (Nat.le_of_eq h4))

/-! ### Exact Threshold Theorem for `GF(2^192)` at 160-Bit Security -/

/-- Master threshold on `GF(2^192)` at `160` bits (`logQ - targetBits = 32`, squared exponent `64`):
ANY WHIR level with `2c + 5r >= 48` (and `c >= 1`) is mathematically impossible under `[BCHKS25]`
Theorem 4.6 for EVERY `theta >= 3`. -/
theorem gf192_160bit_impossible_of_exp_ge_48 {c r : Nat} (h48 : 48 ≤ 2 * c + 5 * r) :
    ∀ theta : Nat, 3 ≤ theta →
      ¬ bchksFoldPossibleAt theta (2 ^ (c + r)) (2 ^ c - 1) 192 160 := by
  apply bchksFoldImpossible_of_exp
  have hbase : minHalfFifthDen ^ 2 * 2 ^ (2 * (192 - 160)) ≤ minHalfFifthNum ^ 2 * 2 ^ 48 := by
    decide
  have hmono : 2 ^ 48 ≤ 2 ^ (2 * c + 5 * r) := Nat.pow_le_pow_right (by omega) h48
  exact Nat.le_trans hbase (Nat.mul_le_mul_left _ hmono)

/-- Concrete `leanVM` WHIR (`R = 1/2`) impossibility at `160` bits on `GF(2^192)`:
even at `n = 20`, Level 3 (`c = 2, r = 10`, `2c + 5r = 54 >= 48`) is impossible for every `theta >= 3`. -/
theorem leanvm_n20_L3_gf192_impossible :
    ∀ theta : Nat, 3 ≤ theta →
      ¬ bchksFoldPossibleAt theta (2 ^ (2 + 10)) (2 ^ 2 - 1) 192 160 :=
  gf192_160bit_impossible_of_exp_ge_48 (by omega)

/-- Concrete `leanVM` WHIR (`R = 1/2`) impossibility at `n = 24`, Level 1 (`c = 14, r = 4`, `2c + 5r = 48`). -/
theorem leanvm_n24_L1_gf192_impossible :
    ∀ theta : Nat, 3 ≤ theta →
      ¬ bchksFoldPossibleAt theta (2 ^ (14 + 4)) (2 ^ 14 - 1) 192 160 :=
  gf192_160bit_impossible_of_exp_ge_48 (by omega)

/-- Concrete `leanVM` WHIR (`R = 1/2`) impossibility at `n = 28`, Level 0 (`c = 22, r = 1`, `2c + 5r = 49`).
Every single `n >= 28` fails ALREADY AT LEVEL 0 on `GF(2^192)`. -/
theorem leanvm_ge28_L0_gf192_impossible {n : Nat} (hn : 28 ≤ n) :
    ∀ theta : Nat, 3 ≤ theta →
      ¬ bchksFoldPossibleAt theta (2 ^ ((n - 6) + 1)) (2 ^ (n - 6) - 1) 192 160 :=
  gf192_160bit_impossible_of_exp_ge_48 (by omega)

/-- Concrete `leanVM` WHIR (`R = 1/4`) impossibility at `n = 26`, Level 0 (`c = 20, r = 2`, `2c + 5r = 50`). -/
theorem leanvm_ge26_r2_L0_gf192_impossible {n : Nat} (hn : 26 ≤ n) :
    ∀ theta : Nat, 3 ≤ theta →
      ¬ bchksFoldPossibleAt theta (2 ^ ((n - 6) + 2)) (2 ^ (n - 6) - 1) 192 160 :=
  gf192_160bit_impossible_of_exp_ge_48 (by omega)

/-! ### Exact Fold-Grinding Lower Bounds on `GF(2^192)` -/

/-- Even with `11` bits of per-fold-round grinding (`targetBits = 149`), `n = 24` Level 4
(`c = 2, r = 13`, `N = 2^15, D = 3`) is still impossible on `GF(2^192)` for every `theta >= 3`. -/
theorem leanvm_n24_L4_gf192_needs_ge_12_fold_grind :
    ∀ theta : Nat, 3 ≤ theta →
      ¬ bchksFoldPossibleAt theta (2 ^ (2 + 13)) (2 ^ 2 - 1) 192 149 := by
  apply bchksFoldImpossible_forall
  decide

/-- Even with `19` bits of per-fold-round grinding (`targetBits = 141`), `n = 28` Level 5
(`c = 2, r = 16`, `N = 2^18, D = 3`) is still impossible on `GF(2^192)` for every `theta >= 3`. -/
theorem leanvm_n28_L5_gf192_needs_ge_20_fold_grind :
    ∀ theta : Nat, 3 ≤ theta →
      ¬ bchksFoldPossibleAt theta (2 ^ (2 + 16)) (2 ^ 2 - 1) 192 141 := by
  apply bchksFoldImpossible_forall
  decide

/-- Even with `26` bits of per-fold-round grinding (`targetBits = 134`), `n = 32` Level 6
(`c = 2, r = 19`, `N = 2^21, D = 3`) is still impossible on `GF(2^192)` for every `theta >= 3`. -/
theorem leanvm_n32_L6_gf192_needs_ge_27_fold_grind :
    ∀ theta : Nat, 3 ≤ theta →
      ¬ bchksFoldPossibleAt theta (2 ^ (2 + 19)) (2 ^ 2 - 1) 192 134 := by
  apply bchksFoldImpossible_forall
  decide

/-! ### Exact ZOOK-WHIR (`leanVM#1179`) Impossibility on `GF(2^192)` at `n = 20, 24, 28, 32` -/

/-- In `leanPCS` (`leanVM#1179`, ZOOK Construction 11.1), a lane has `2^c + carry` cells, where
`carry = queries + 1 + mask + aux`. At `n = 28`, Level 0 (`c = 22, r = 1`, `N = 2^23`), even for
any `carry <= 50000`, `D = 2^22 + carry - 1` still fails `[BCHKS25]` at `160` bits on `GF(2^192)`. -/
theorem zook_n28_L0_gf192_impossible {carry : Nat} (hcarry : carry ≤ 50_000) :
    ∀ theta : Nat, 3 ≤ theta →
      ¬ bchksFoldPossibleAt theta (2 ^ 23) (2 ^ 22 + carry - 1) 192 160 := by
  apply bchksFoldImpossible_forall
  have hD : 2 ^ 22 + carry - 1 ≤ 2 ^ 22 + 50_000 := by omega
  have hD3 : (2 ^ 22 + carry - 1) ^ 3 ≤ (2 ^ 22 + 50_000) ^ 3 := Nat.pow_le_pow_left hD 3
  have hbound : minHalfFifthDen ^ 2 * (2 ^ 22 + 50_000) ^ 3 * 2 ^ (2 * (192 - 160)) ≤
                minHalfFifthNum ^ 2 * (2 ^ 23) ^ 5 := by
    decide
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD3)) hbound

/-- At `n = 24`, Level 1 of ZOOK-WHIR (`c = 14, r = 4`, `N = 2^18`), even for any `carry <= 1000`,
`D = 2^14 + carry - 1` fails `[BCHKS25]` at `160` bits on `GF(2^192)`. -/
theorem zook_n24_L1_gf192_impossible {carry : Nat} (hcarry : carry ≤ 1_000) :
    ∀ theta : Nat, 3 ≤ theta →
      ¬ bchksFoldPossibleAt theta (2 ^ 18) (2 ^ 14 + carry - 1) 192 160 := by
  apply bchksFoldImpossible_forall
  have hD : 2 ^ 14 + carry - 1 ≤ 2 ^ 14 + 1_000 := by omega
  have hD3 : (2 ^ 14 + carry - 1) ^ 3 ≤ (2 ^ 14 + 1_000) ^ 3 := Nat.pow_le_pow_left hD 3
  have hbound : minHalfFifthDen ^ 2 * (2 ^ 14 + 1_000) ^ 3 * 2 ^ (2 * (192 - 160)) ≤
                minHalfFifthNum ^ 2 * (2 ^ 18) ^ 5 := by
    decide
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD3)) hbound

/-! ### Exact `GF(2^256)` Sufficiency Certificates (Zero Fold Grinding, All the Way to `n = 32`) -/

/-- Conservative pure-`Nat` upper bound on the FULL `[BCHKS25]` fold-error numerator `2L + mca`:
at `eta = sqrt(rho) / theta`, we have:
- `2 * L = 2 * theta / (2 * rho) = theta / rho = theta * N / D`
- `(theta + 1/2) / sqrt(rho) <= (theta + 1) * N / D` (since `rho <= 1` implies `1/sqrt(rho) <= 1/rho`)
- `3 * (theta + 1/2) * gamma * rho <= 3 * (theta + 1) * rho` (since `gamma < 1`)
- `mca_main = 2 * (theta + 1/2)^5 * N / (3 * rho^(3/2)) <= ((2*theta + 1)^5 / 48) * N^(5/2) / D^(3/2)`

Using `N / D <= N^(5/2) / D^(3/2)` (since `D <= N`), we obtain a single conservative integer
multiplier `C(theta) = ((2 * theta + 1)^5 + 48 * (3 * theta + 2))` such that:
  `(2 * L + mca)^2 <= (C(theta)^2 / 48^2) * N^5 / D^3`.
Checking `C(theta)^2 * N^5 < 48^2 * D^3 * 2^(2 * (logQ - targetBits))` therefore **certifies**
strictly more than `targetBits` of provable `[BCHKS25]` fold soundness! -/
def bchksFoldCertifiedAt (theta N D logQ targetBits : Nat) : Prop :=
  let C := (2 * theta + 1) ^ 5 + minHalfFifthDen * (3 * theta + 2)
  C ^ 2 * N ^ 5 < minHalfFifthDen ^ 2 * D ^ 3 * 2 ^ (2 * (logQ - targetBits))

/-- On `GF(2^256)` at `160` bits (`logQ - targetBits = 96`), Level 0 of `n = 32, R = 1/2`
(`c = 26, r = 1`, `N = 2^27, D = 2^26 - 1`) clears `160` bits even at `theta = 800`
(putting `eta = sqrt(rho) / 800` within `0.125%` of the Johnson radius, matching the `287`-query optimum!). -/
theorem gf256_n32_L0_160bit_certified_theta800 :
    bchksFoldCertifiedAt 800 (2 ^ 27) (2 ^ 26 - 1) 256 160 := by
  unfold bchksFoldCertifiedAt minHalfFifthDen
  decide

/-- On `GF(2^256)` at `160` bits, even the hardest level in the entire `n <= 32, R = 1/2` ladder
(`n = 32`, Level 6: `c = 2, r = 19`, `N = 2^21, D = 3`) clears `160` bits cleanly at `theta = 8`
with zero fold grinding! -/
theorem gf256_n32_L6_160bit_certified_theta8 :
    bchksFoldCertifiedAt 8 (2 ^ 21) (2 ^ 2 - 1) 256 160 := by
  unfold bchksFoldCertifiedAt minHalfFifthDen
  decide

/-- On `GF(2^256)` at `160` bits, `n = 28`, Level 5 (`c = 2, r = 16`, `N = 2^18, D = 3`) clears
`160` bits cleanly at `theta = 32` with zero fold grinding! -/
theorem gf256_n28_L5_160bit_certified_theta32 :
    bchksFoldCertifiedAt 32 (2 ^ 18) (2 ^ 2 - 1) 256 160 := by
  unfold bchksFoldCertifiedAt minHalfFifthDen
  decide

/-! ### Subfield & Schwartz-Zippel Headroom Comparison (`GF(2^192)` vs `GF(2^256)`) -/

/-- Largest proper subfield exponent of `GF(2^k)` is `k / p_min(k)`:
for `k = 192 = 2 * 96`, the largest proper subfield is `GF(2^96)` (`96` bits);
for `k = 256 = 2 * 128`, the largest proper subfield is `GF(2^128)` (`128` bits). -/
theorem subfield_gap_192_vs_256 :
    192 / 2 = 96 ∧ 256 / 2 = 128 ∧ 128 - 96 = 32 := by
  decide

/-- At `MAX_PCS_VARIABLES = 32`, a single Schwartz-Zippel check of degree `2^32` leaves `0` bits
of union-bound margin above `160` bits over `GF(2^192)`, versus `64` bits over `GF(2^256)`. -/
theorem schwartz_zippel_margin_n32 :
    192 - 32 = 160 ∧ 256 - 32 = 224 ∧ 224 - 160 = 64 := by
  decide

end LeanPcsField.BchksWall
