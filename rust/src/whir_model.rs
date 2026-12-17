//! Exact replication of `leanVM` (`crates/verifier/tests/whir_table/search.rs`) and `leanPCS`
//! (`leanVM#1179`, `crates/lean_pcs/verifier/tests/whir_table/search.rs`) WHIR parameter searches,
//! plus pruned-Merkle proof-size and verifier Keccak permutation modeling across:
//! - `GF(2^192)` at `128-bit` `[BCHKS25]` (current `leanVM` & `#1179` baseline)
//! - `GF(2^192)` at `160-bit` `[BCHKS25]` (fails for all `n >= 20`)
//! - `GF(2^192)` at `160-bit` with fold grinding
//! - `GF(2^192)` at `160-bit` with unique decoding (`gamma = (1 - rho)/2`)
//! - `GF(2^192)` at `160-bit` with conjectured capacity bound (`gamma = 1 - rho`)
//! - `GF(2^256)` at `160-bit` `[BCHKS25]` (zero fold grinding, 32B and 40B hashes)

pub const QUERY_GRINDING_BITS: u32 = 17;
const ROUNDING_BITS: f64 = 1e-9;
const MAX_THETA: usize = 4096;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SoundnessMode {
    BchksJohnson,
    UniqueDecoding,
    CapacityConjecture,
}

#[derive(Clone, Debug)]
pub struct PlainLevelResult {
    pub fold: usize,
    pub log_inv_rate: usize,
    pub log_msg_cols: usize,
    pub queries: usize,
    pub theta: usize,
    pub list: f64,
    pub fold_bits: f64,
    pub gamma: f64,
}

#[derive(Clone, Debug)]
pub struct ProofCost {
    pub queries: Vec<usize>,
    pub total_queries: usize,
    pub leaf_bytes: usize,
    pub merkle_bytes: f64,
    pub transcript_bytes: usize,
    pub total_bytes: f64,
    pub merkle_keccak_perms: f64,
}

fn plain_ladder(log_n: usize, r0: usize) -> Vec<(usize, usize, usize)> {
    let mut ladder = vec![(r0, log_n - 6, 6)];
    let mut rem = log_n - 6;
    let mut red = 3usize;
    let mut prev_fold = 6usize;
    let mut prev_rate = r0;
    while rem > 5 {
        let rate = prev_rate + prev_fold - red;
        let k = 4.min(rem);
        rem -= k;
        ladder.push((rate, rem, k));
        prev_fold = k;
        prev_rate = rate;
        red = 1;
    }
    ladder
}

fn mca_fold_bits(log_q: f64, bl: f64, rho: f64, theta: usize) -> (f64, f64, f64) {
    let mut eta = rho.sqrt() / theta as f64;
    while ((rho.sqrt() / eta).ceil() as usize).max(3) > theta {
        eta = f64::from_bits(eta.to_bits() + 1);
    }
    let gamma = 1.0 - rho.sqrt() - eta;
    let list = 1.0 / (2.0 * eta * rho.sqrt());
    let half = theta as f64 + 0.5;
    let mca = (2.0 * half.powi(5) + 3.0 * half * gamma * rho) / (3.0 * rho.powf(1.5)) * bl
        + half / rho.sqrt();
    let fold_bits = log_q - (2.0 * list + mca).log2();
    (fold_bits, list, gamma)
}

/// Exact replication of `leanVM` `crates/verifier/tests/whir_table/search.rs` (generalized over `log_q`, `sec_bits`, `fold_grind`, `mode`).
pub fn search_plain_whir(
    log_q: f64,
    sec_bits: f64,
    query_grind: u32,
    fold_grind: u32,
    log_n: usize,
    r0: usize,
    mode: SoundnessMode,
) -> Result<Vec<PlainLevelResult>, (usize, f64)> {
    let ladder = plain_ladder(log_n, r0);
    let q_target = sec_bits - query_grind as f64;
    let f_target = sec_bits - fold_grind as f64;
    let mut out = Vec::with_capacity(ladder.len());

    for (i, &(r, c, k)) in ladder.iter().enumerate() {
        let bl = ((c + r) as f64).exp2();
        let rho = ((c as f64).exp2() - 1.0) / bl;
        let mu = c + k;

        match mode {
            SoundnessMode::UniqueDecoding => {
                let gamma = (1.0 - rho) / 2.0;
                let fb = log_q - (c + r) as f64;
                if fb < f_target + ROUNDING_BITS {
                    return Err((i, fb));
                }
                let q = (q_target / -(1.0 - gamma).log2()).ceil() as usize;
                out.push(PlainLevelResult {
                    fold: k,
                    log_inv_rate: r,
                    log_msg_cols: c,
                    queries: q,
                    theta: 0,
                    list: 1.0,
                    fold_bits: fb,
                    gamma,
                });
            }
            SoundnessMode::CapacityConjecture => {
                let gamma = 1.0 - rho;
                let fb = log_q - (c + r) as f64;
                let q = (q_target / -(1.0 - gamma).log2()).ceil() as usize;
                out.push(PlainLevelResult {
                    fold: k,
                    log_inv_rate: r,
                    log_msg_cols: c,
                    queries: q,
                    theta: 0,
                    list: 1.0,
                    fold_bits: fb,
                    gamma,
                });
            }
            SoundnessMode::BchksJohnson => {
                let mut best: Option<PlainLevelResult> = None;
                let mut max_fb = f64::NEG_INFINITY;
                for m in 3..=MAX_THETA {
                    let (fb, list, gamma) = mca_fold_bits(log_q, bl, rho, m);
                    if gamma <= 0.0 {
                        continue;
                    }
                    if fb > max_fb {
                        max_fb = fb;
                    }
                    if fb < f_target + ROUNDING_BITS {
                        break;
                    }
                    let ood = log_q - (list * list / 2.0 * mu as f64).log2();
                    let batch = if i == 0 {
                        // MAX_STACKED_CLAIMS - 1 + 2 = 17 in leanVM search.rs (16 stacked claims)
                        log_q - (17.0 * list).log2()
                    } else {
                        f64::INFINITY
                    };
                    if ood >= sec_bits + ROUNDING_BITS && batch >= sec_bits + ROUNDING_BITS {
                        let q = (q_target / -(1.0 - gamma).log2()).ceil() as usize;
                        if (q as f64) <= bl && best.as_ref().is_none_or(|b| q < b.queries) {
                            best = Some(PlainLevelResult {
                                fold: k,
                                log_inv_rate: r,
                                log_msg_cols: c,
                                queries: q,
                                theta: m,
                                list,
                                fold_bits: fb,
                                gamma,
                            });
                        }
                    }
                }
                match best {
                    Some(lv) => out.push(lv),
                    None => return Err((i, max_fb)),
                }
            }
        }
    }

    if mode == SoundnessMode::BchksJohnson {
        for i in 0..out.len() {
            let next_list = out.get(i + 1).map_or(0.0, |n| n.list);
            if next_list > 0.0 {
                let gamma = out[i].gamma;
                let bl = ((out[i].log_msg_cols + out[i].log_inv_rate) as f64).exp2();
                while {
                    let t = out[i].queries;
                    let qbits = t as f64 * -(1.0 - gamma).log2();
                    let bbits = log_q - ((t + 1) as f64 * next_list).log2();
                    let (lo, hi) = (qbits.min(bbits), qbits.max(bbits));
                    let combined = lo - (1.0 + (lo - hi).exp2()).log2();
                    combined < q_target + ROUNDING_BITS
                } {
                    out[i].queries += 1;
                    if out[i].queries as f64 > bl {
                        return Err((i, out[i].fold_bits));
                    }
                }
            }
        }
    }
    Ok(out)
}

/// Exact replication of `leanPCS#1179` (`crates/lean_pcs/verifier/tests/whir_table/search.rs`) ZOOK fixed-point search.
pub fn search_zook_whir(
    log_q: f64,
    sec_bits: f64,
    query_grind: u32,
    n: usize,
    r0: usize,
) -> Result<Vec<usize>, (usize, f64)> {
    let first = (n - 12).min(6);
    let mut shape = vec![(first, r0)];
    let (mut rem, mut prev_fold, mut prev_rate, mut red) = (n - first, 6usize, r0, 3usize);
    while rem > 5 {
        let rate = prev_rate + prev_fold - red;
        let fold = 4.min(rem);
        shape.push((fold, rate));
        rem -= fold;
        prev_fold = fold;
        prev_rate = rate;
        red = 1;
    }

    let q_target = sec_bits - query_grind as f64;
    let mut queries = vec![1usize; shape.len()];
    for _ in 0..40 {
        let mut levels = Vec::with_capacity(shape.len());
        let mut main_vars_before = n;
        let mut aux_len = 0usize;
        for (i, &(fold, r)) in shape.iter().enumerate() {
            let main_vars = main_vars_before - fold;
            let mask_len = if i == 0 {
                // 2 * EXT_DEG cells of K at level 0 (6 for GF(2^192), 8 for GF(2^256))
                if log_q > 200.0 { 8 } else { 6 }
            } else {
                2
            };
            let carry = queries[i] + 1 + mask_len + aux_len;
            let next_aux = if let Some(&(next_fold, _)) = shape.get(i + 1) {
                (carry + (1 << next_fold)) >> next_fold
            } else {
                0
            };
            let lane_len = (1usize << main_vars) + carry;
            let log_lane_len = lane_len.next_power_of_two().ilog2() as usize;
            let log_domain = main_vars + r;
            levels.push((fold, r, main_vars, lane_len, log_lane_len, log_domain));
            main_vars_before = main_vars;
            aux_len = next_aux;
        }

        let mut next_q = Vec::with_capacity(levels.len());
        let mut meta = Vec::with_capacity(levels.len());
        for (i, &(_, _, _, lane_len, _, log_dom)) in levels.iter().enumerate() {
            let mu = if i == 0 { n } else { levels[i - 1].4 };
            let bl = (log_dom as f64).exp2();
            let rho = (lane_len - 1) as f64 / bl;
            if rho >= 1.0 {
                return Err((i, 0.0));
            }
            let mut best: Option<(usize, f64, f64)> = None;
            let mut max_fb = f64::NEG_INFINITY;
            for m in 3..=MAX_THETA {
                let (fb, list, gamma) = mca_fold_bits(log_q, bl, rho, m);
                if gamma <= 0.0 {
                    continue;
                }
                if fb > max_fb {
                    max_fb = fb;
                }
                if fb < sec_bits + ROUNDING_BITS {
                    break;
                }
                let ood = log_q - (list * list / 2.0 * (mu + 1) as f64).log2();
                let batch = log_q - ((if i == 0 { 3.0 } else { 1.0 }) * list).log2();
                if ood >= sec_bits + ROUNDING_BITS && batch >= sec_bits + ROUNDING_BITS {
                    let q = (q_target / -(1.0 - gamma).log2()).ceil() as usize;
                    if (q as f64) <= bl && best.is_none_or(|b| q < b.0) {
                        best = Some((q, list, gamma));
                    }
                }
            }
            match best {
                Some(b) => {
                    next_q.push(b.0);
                    meta.push((b.1, b.2, bl));
                }
                None => return Err((i, max_fb)),
            }
        }
        for i in 0..levels.len() {
            let next_list = meta.get(i + 1).map_or(0.0, |m| m.0);
            if next_list > 0.0 {
                let (_, gamma, bl) = meta[i];
                while {
                    let t = next_q[i];
                    let qbits = t as f64 * -(1.0 - gamma).log2();
                    let bbits = log_q - ((t + 1) as f64 * next_list).log2();
                    let (lo, hi) = (qbits.min(bbits), qbits.max(bbits));
                    let combined = lo - (1.0 + (lo - hi).exp2()).log2();
                    combined < q_target + ROUNDING_BITS
                } {
                    next_q[i] += 1;
                    if next_q[i] as f64 > bl {
                        return Err((i, 0.0));
                    }
                }
            }
        }
        if next_q == queries {
            return Ok(queries);
        }
        queries = next_q;
    }
    Err((0, 0.0))
}

/// Exact expected pruned Merkle sibling count for `q` uniform leaf openings in a tree of `2^depth` leaves.
fn expected_pruned_siblings(depth: usize, q: usize) -> f64 {
    let n = (1u64 << depth) as f64;
    let mut total = 0.0;
    for h in 0..depth {
        let s = (1u64 << h) as f64;
        let pairs = (1u64 << (depth - h - 1)) as f64;
        let p_miss1 = (1.0 - s / n).powi(q as i32);
        let p_miss2 = (1.0 - 2.0 * s / n).powi(q as i32);
        total += pairs * 2.0 * (p_miss1 - p_miss2);
    }
    total
}

/// Exact expected visited internal Merkle nodes for `q` uniform leaf openings in a tree of `2^depth` leaves.
fn expected_visited_internal(depth: usize, q: usize) -> f64 {
    let n = (1u64 << depth) as f64;
    let mut total = 0.0;
    for h in 1..=depth {
        let nodes = (1u64 << (depth - h)) as f64;
        let s = (1u64 << h) as f64;
        total += nodes * (1.0 - (1.0 - s / n).powi(q as i32));
    }
    total
}

/// Exact expected proof size (bytes) and verifier Merkle Keccak permutations (rate 136B, `floor(len/136)+1`).
pub fn estimate_proof_cost(
    levels: &[PlainLevelResult],
    ext_bytes: usize,
    digest_bytes: usize,
) -> ProofCost {
    let mut leaf_bytes = 0usize;
    let mut merkle_bytes = 0.0f64;
    let mut transcript_bytes = 0usize;
    let mut merkle_keccak_perms = 0.0f64;
    let mut total_queries = 0usize;
    let mut queries = Vec::with_capacity(levels.len());

    // Internal node hashes `2 * digest_bytes` bytes: `<= 136B` for both 32B (64B) and 40B (80B) => 1 perm!
    let node_perms = ((2 * digest_bytes) / 136 + 1) as f64;

    for (i, lv) in levels.iter().enumerate() {
        queries.push(lv.queries);
        total_queries += lv.queries;
        let depth = lv.log_msg_cols + lv.log_inv_rate;
        let row_bytes = (1usize << lv.fold) * if i == 0 { 8 } else { ext_bytes };
        leaf_bytes += lv.queries * row_bytes;
        let sibs = expected_pruned_siblings(depth, lv.queries);
        merkle_bytes += sibs * digest_bytes as f64;
        let leaf_perms = (row_bytes / 136 + 1) as f64;
        let internal = expected_visited_internal(depth, lv.queries);
        merkle_keccak_perms += lv.queries as f64 * leaf_perms + internal * node_perms;
        // Sumcheck (3 * fold scalars) + next root (digest) + OOD scalar + 8B grind nonce
        transcript_bytes += 3 * lv.fold * ext_bytes + digest_bytes + ext_bytes + 8;
    }
    let rem = levels.last().map_or(0, |l| l.log_msg_cols);
    // Final residual polynomial (2^rem scalars) + tail sumcheck (3 * rem scalars)
    transcript_bytes += ((1usize << rem) + 3 * rem) * ext_bytes;
    let total_bytes = leaf_bytes as f64 + merkle_bytes + transcript_bytes as f64;
    ProofCost {
        queries,
        total_queries,
        leaf_bytes,
        merkle_bytes,
        transcript_bytes,
        total_bytes,
        merkle_keccak_perms,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Confirm our `search_plain_whir` reproduces `leanVM` `crates/verifier/src/whir.rs` `WHIR_QUERIES[0]`
    /// across the full `MIN_STACKED_LOG = 16 ..= MAX_STACKED_LOG = 30` window.
    #[test]
    fn reproduces_leanvm_main_128bit_table_exactly() {
        let exact_rows: &[(usize, &[usize])] = &[
            (16, &[223, 56, 30]),
            (18, &[223, 56, 32]),
            (20, &[223, 56, 32, 22]),
            (22, &[224, 56, 32, 23]),
            (24, &[224, 56, 32, 23, 17]),
            (26, &[224, 56, 32, 23, 18]),
            (28, &[225, 56, 32, 23, 18, 14]),
            (30, &[226, 56, 32, 23, 18, 14]),
        ];
        for &(n, want) in exact_rows {
            let got: Vec<usize> = search_plain_whir(192.0, 128.0, 17, 0, n, 1, SoundnessMode::BchksJohnson)
                .unwrap()
                .into_iter()
                .map(|l| l.queries)
                .collect();
            assert_eq!(got, want, "plain leanVM n={n}");
        }
    }

    /// Confirm our `search_zook_whir` reproduces `leanVM#1179` `WHIR_QUERIES[0]` exactly!
    #[test]
    fn reproduces_leanpcs_1179_128bit_table_exactly() {
        let exact_rows: &[(usize, &[usize])] = &[
            (18, &[244, 62, 46]),
            (20, &[228, 58, 36, 34]),
            (22, &[225, 56, 33, 27]),
            (24, &[224, 56, 33, 24, 23]),
            (26, &[224, 56, 32, 23, 20]),
            (28, &[225, 56, 32, 23, 18, 17]),
            (30, &[226, 56, 32, 23, 18, 16]),
            (32, &[227, 56, 32, 23, 18, 15, 14]),
        ];
        for &(n, want) in exact_rows {
            let got = search_zook_whir(192.0, 128.0, 17, n, 1).unwrap();
            assert_eq!(got, want, "leanPCS#1179 n={n}");
        }
    }

    /// Confirm `GF(2^192)` fails `160-bit` `[BCHKS25]` for EVERY `n >= 20`, while `GF(2^256)` succeeds for ALL `n <= 32`!
    #[test]
    fn gf192_fails_160bit_for_all_n_ge_20_and_gf256_passes_all_to_32() {
        for n in 20..=32 {
            assert!(
                search_plain_whir(192.0, 160.0, 17, 0, n, 1, SoundnessMode::BchksJohnson).is_err(),
                "plain GF(2^192) should fail at n={n}"
            );
            assert!(
                search_zook_whir(192.0, 160.0, 17, n, 1).is_err(),
                "ZOOK GF(2^192) should fail at n={n}"
            );
            assert!(
                search_plain_whir(256.0, 160.0, 17, 0, n, 1, SoundnessMode::BchksJohnson).is_ok(),
                "plain GF(2^256) should pass at n={n}"
            );
            assert!(
                search_zook_whir(256.0, 160.0, 17, n, 1).is_ok(),
                "ZOOK GF(2^256) should pass at n={n}"
            );
        }
    }
}
