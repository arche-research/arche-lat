// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! Ajtai / Module-SIS linear commitments, multi-arity `L`-to-1 cyclotomic linear folding,
//! two-fork & coordinatewise multi-fork relaxed witness extraction, Module-SIS collision
//! extraction, zero-rejection constant-time centered 4-fold Irwin-Hall (cubic B-spline) Renyi-2
//! mask sampling, fail-closed 8-gate verifiers (`is_partial_split_prime`, challenge-set membership,
//! `R_2 < 2` blinding regime, `l_2^2` norm gate, and payload-plus-mask commitment binding),
//! compiler-barrier secret scrubbing (`scrub_slice_i128`, `scrub_cyc_vec`, `scrub_i192_slice`),
//! and comparative Renyi-2 search-game witness-hiding vs. statistical HVZK flooding (`k_stat = 28`),
//! matching `RelaxedExtraction.lean`, `BlindFoldRenyi.lean`, `ExecutableFoldingVerifier.lean`,
//! and `ArcheLatCert.lean` 1-to-1.

use core::hint::black_box;
use core::sync::atomic::{compiler_fence, Ordering};

use crate::challenges::{Shake256Xof, U192};
use crate::monomial::{
    balanced_capacity_checked, balanced_decomp_b32_ct, balanced_reconstruct_b32, encode_range_int,
    extract_monomial_range, verify_monomial_quadratic,
};
use crate::ring::{
    barrett_mu_u128, barrett_reduce_u128_with_mu_const, barrett_reduce_u192_with_mu, ct_abs_i128,
    ct_sub_mod_u64, mod_u64_from_i128, mul_mod_u64, pow_mod_u64_with_mu, CycMod, CycPoly,
};
use crate::{
    GELFAND_R2_L1_MAX, K_RENYI_BLIND, K_RENYI_PCD_K6, K_RENYI_PCD_K7, K_RENYI_TERM_IVC,
    K_RENYI_TERM_SYMPHONY, K_STAT_BLIND,
};

/// Maximum per-coefficient magnitude permitted at the untrusted verifier pre-gate (`2^60`),
/// certifying that `ct(w * conj(w))`, `||w||_2^2`, and `400 * ||w||_2^2` stay strictly within
/// `i128` / `u128` without overflow.
pub const VERIFIER_MAX_WITNESS_LINF: u128 = 1u128 << 60;

/// Maximum `sigma`, `b_w`, or `horizon_t` permitted at the untrusted `l_2^2` verifier pre-gate
/// (`2^56`), certifying that `(D * N) * (9 * sigma + 20 * b_w)^2` cannot overflow `u128`.
pub const VERIFIER_MAX_SCALE_PARAM: u128 = 1u128 << 56;

/// Exact proven deterministic Miller-Rabin witness bases for all 64-bit integers `q < 2^64`
/// (Sorenson & Webster 2017 / Jaeschke 1993), matching `mrDeterministicBases64` in
/// `ExecutableFoldingVerifier.lean`.
const MR_DETERMINISTIC_BASES_64: [u64; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];

/// Structured rejection codes returned by `blind_fold_verify_l2_gated_detailed`, aligned 1-to-1
/// with `ArcheLat.Verifier.ExecutableFoldingVerifier.VerifierError` (8 constructively reachable
/// variants, zero dead error variants).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// Invalid ring dimension (`D < 32` or non-power-of-two `D`), zero dimension, non-partial-split
    /// or composite modulus (`!is_partial_split_prime(q)`), modulus mismatch, or unreduced (`>= q`)
    /// `CycMod` input.
    InvalidDimensionsOrModulus,
    /// Witness coefficient or scale parameter exceeds safe arithmetic bounds (`2^60` / `2^56`),
    /// `K > 25`, or intermediate `u128` norm/budget product overflows.
    WitnessWidthOverflow,
    /// Invalid Renyi-2 blinding parameters: `sigma == 0`, `horizon_t == 0`, `128 * b_w > sigma`
    /// (`64 * B_w > L`), `sigma + b_w > M(32, K)`, or `(D * N) * horizon_t * 32 * b_w^2 >= sigma^2`
    /// (`R_2 >= 2`).
    InvalidBlindingParams,
    /// Explicit verifier `l_2^2` norm gate `400 * ||w_blind||_2^2 <= (D * N) * (9*sigma + 20*b_w)^2`
    /// was violated.
    L2GateExceeded,
    /// One or more balanced base-32 digit polynomials violated `||d_m||_inf <= 16`.
    DigitRangeViolation,
    /// Exact base-32 digit reconstruction `sum_{m=0}^{K-1} 32^m * d_m == w_blind` failed.
    ReconstructionMismatch,
    /// One or more Ajtai digit commitments `A * (d_m mod q) == cm_m` failed.
    CommitmentMismatch,
    /// Challenge-bound commitment binding `A * (w_blind mod q) == (cm_mask + c * cm_payload) mod q`
    /// failed.
    PayloadCommitmentMismatch,
}

/// Deterministic, zero-float, division-free 64-bit partial-splitting prime gate matching
/// `ArcheLat.Verifier.ExecutableFoldingVerifier.isPartialSplitPrime`:
/// enforces `17 <= q <= 2^62`, `q % 32 == 17` (`orderOf (q mod 128) = 8`), and 12-base
/// deterministic 64-bit Miller-Rabin primality (rejecting `q = 4`, `q = 49`, Carmichael `q = 561`,
/// full-splitting `KOALABEAR_P`, and `MERSENNE_Q31`).
pub const fn is_partial_split_prime(q: u64) -> bool {
    if q < 17 || q > (1u64 << 62) || (q & 31) != 17 {
        return false;
    }
    let q_minus_1 = q - 1;
    let s = q_minus_1.trailing_zeros();
    let d = q_minus_1 >> s;
    let mu = barrett_mu_u128(q);
    let mut b_idx = 0usize;
    while b_idx < 12 {
        let a = MR_DETERMINISTIC_BASES_64[b_idx];
        let a1 = if a >= q { a - q } else { a };
        let a_mod = if a1 >= q { a1 - q } else { a1 };
        if a_mod != 0 {
            let mut x = pow_mod_u64_with_mu(a_mod, d, q, mu);
            if x != 1 && x != q_minus_1 {
                let mut passed = false;
                let mut r = 1u32;
                while r < s {
                    x = barrett_reduce_u128_with_mu_const((x as u128) * (x as u128), q, mu);
                    if x == q_minus_1 {
                        passed = true;
                        break;
                    }
                    r += 1;
                }
                if !passed {
                    return false;
                }
            }
        }
        b_idx += 1;
    }
    true
}

/// Constant-time compiler-barrier zeroization of a mutable `i128` slice under
/// `#![forbid(unsafe_code)]`. Marked `#[inline(never)]` with per-element `core::hint::black_box`
/// and `compiler_fence(Ordering::SeqCst)` barriers so LLVM cannot dead-store-eliminate stack
/// scrubbing stores (verified in `scripts/verify_ct_asm_and_ville_gate.py` by asserting surviving
/// store instructions in `--release --emit=asm`).
#[inline(never)]
pub fn scrub_slice_i128(buf: &mut [i128]) {
    let mut i = 0;
    while i < buf.len() {
        buf[i] = black_box(0i128);
        i += 1;
    }
    compiler_fence(Ordering::SeqCst);
    black_box(buf);
}

/// Scrubs a slice of `CycPoly<D>` secret witness or blinding-mask polynomials in place.
#[inline(never)]
pub fn scrub_cyc_vec<const D: usize>(vec: &mut [CycPoly<D>]) {
    let mut j = 0;
    while j < vec.len() {
        scrub_slice_i128(&mut vec[j].coeffs);
        j += 1;
    }
    compiler_fence(Ordering::SeqCst);
    black_box(vec);
}

/// Scrubs a slice of `I192` 138-bit statistical-flooding mask limbs in place.
#[inline(never)]
pub fn scrub_i192_slice(buf: &mut [I192]) {
    let mut i = 0;
    while i < buf.len() {
        buf[i].neg = black_box(false);
        buf[i].mag.limbs[0] = black_box(0u64);
        buf[i].mag.limbs[1] = black_box(0u64);
        buf[i].mag.limbs[2] = black_box(0u64);
        i += 1;
    }
    compiler_fence(Ordering::SeqCst);
    black_box(buf);
}

/// Checks that `2 <= q <= 2^62` and every entry of `a_mat` is canonically reduced modulo `q`.
#[inline]
fn is_canonical_matrix<const D: usize, const KAPPA: usize, const N: usize>(
    a_mat: &[[CycMod<D>; N]; KAPPA],
    q: u64,
) -> bool {
    if (q < 2) | (q > (1u64 << 62)) {
        return false;
    }
    let mut ok = true;
    let mut row = 0;
    while row < KAPPA {
        let mut col = 0;
        while col < N {
            let cell_ok = (a_mat[row][col].modulus == q) & a_mat[row][col].is_canonical();
            ok &= cell_ok;
            col += 1;
        }
        row += 1;
    }
    ok
}

/// Checks that every commitment in `cms` is canonically reduced modulo `q`.
#[inline]
fn is_canonical_cm_vec<const D: usize, const KAPPA: usize>(
    cms: &[CycMod<D>; KAPPA],
    q: u64,
) -> bool {
    let mut row = 0;
    while row < KAPPA {
        if cms[row].modulus != q || !cms[row].is_canonical() {
            return false;
        }
        row += 1;
    }
    true
}

/// Exact vector `l_inf` norm `max_{j < N} linf_norm(w[j])` matching
/// `ArcheLat.Folding.vecLinfNorm` via `black_box`-guarded branchless max accumulation.
pub fn vec_linf_norm<const D: usize, const N: usize>(w: &[CycPoly<D>; N]) -> u128 {
    let mut max_v = 0u128;
    let mut j = 0;
    while j < N {
        let v = w[j].linf_norm();
        let gt_mask = black_box(0u128.wrapping_sub((v > max_v) as u128));
        max_v = (max_v & !gt_mask) | (v & gt_mask);
        j += 1;
    }
    max_v
}

/// Total, non-panicking exact vector squared Euclidean norm `sum_{j < N} l2_norm_sq(w[j])`.
pub fn vec_l2_norm_sq_checked<const D: usize, const N: usize>(w: &[CycPoly<D>; N]) -> Option<u128> {
    let mut acc = 0u128;
    let mut j = 0;
    while j < N {
        acc = acc.checked_add(w[j].l2_norm_sq_checked()?)?;
        j += 1;
    }
    Some(acc)
}

/// Exact vector squared Euclidean norm `sum_{j < N} l2_norm_sq(w[j])` matching
/// `ArcheLat.Folding.vecL2NormSq`.
pub fn vec_l2_norm_sq<const D: usize, const N: usize>(w: &[CycPoly<D>; N]) -> u128 {
    vec_l2_norm_sq_checked(w).expect("vec_l2_norm_sq overflow")
}

/// Total, non-panicking computation of `sum_{j < N} ct(w[j] * conj(w[j]))` via cyclotomic ring
/// constant terms, matching `ArcheLat.RangeProof.constCoeff_mul_conj_eq_l2NormSq`.
pub fn vec_const_coeff_conj_norm_sq_checked<const D: usize, const N: usize>(
    w: &[CycPoly<D>; N],
) -> Option<u128> {
    let mut acc = 0u128;
    let mut j = 0;
    while j < N {
        let conj = w[j].conj_negacyclic_checked()?;
        let prod = if w[j].linf_norm() <= VERIFIER_MAX_WITNESS_LINF && D <= 64 {
            w[j].mul_negacyclic_bounded_wrapping(&conj)
        } else {
            w[j].mul_negacyclic_checked(&conj)?
        };
        let ct = prod.const_coeff();
        if ct < 0 {
            return None;
        }
        acc = acc.checked_add(ct as u128)?;
        j += 1;
    }
    Some(acc)
}

/// Computes `sum_{j < N} ct(w[j] * conj(w[j]))` via cyclotomic ring constant terms.
pub fn vec_const_coeff_conj_norm_sq<const D: usize, const N: usize>(w: &[CycPoly<D>; N]) -> u128 {
    vec_const_coeff_conj_norm_sq_checked(w).expect("vec_const_coeff_conj_norm_sq overflow")
}

/// Verifies the algebraic constant-term `l_2^2` claim `sum_j ct(w_j * conj(w_j)) == ||w||_2^2`
/// without panicking on arbitrary untrusted inputs, returning `Some(||w||_2^2)` if valid.
pub fn check_const_term_l2_claim<const D: usize, const N: usize>(
    w: &[CycPoly<D>; N],
) -> Option<u128> {
    let ct_l2_sq = vec_const_coeff_conj_norm_sq_checked(w)?;
    let direct_l2_sq = vec_l2_norm_sq_checked(w)?;
    if ct_l2_sq == direct_l2_sq {
        Some(ct_l2_sq)
    } else {
        None
    }
}

/// Verifies a single balanced base-32 digit `v in [-16, 16]` via bit-free quadratic monomial
/// encoding and extraction (`encode_range_int` + `verify_monomial_quadratic` +
/// `extract_monomial_range`), never panicking on arbitrary inputs.
#[inline]
pub fn verify_monomial_digit_proof<const D: usize>(v: i128) -> bool {
    if (D < 32) | (ct_abs_i128(v) > 16) {
        return false;
    }
    let Some(mon) = encode_range_int::<D>(v) else {
        return false;
    };
    if !verify_monomial_quadratic(&mon) {
        return false;
    }
    extract_monomial_range::<D>(&mon) == Some(v)
}

/// Total, non-panicking exact square-root-free integer RHS `(D * N) * (9 * sigma + 20 * b_w)^2`
/// for the explicit verifier `l_2^2` norm gate. Returns `None` on overflow.
#[inline]
pub const fn blind_l2_gate_rhs_400_checked(
    d: usize,
    n: usize,
    sigma: u128,
    b_w: u128,
) -> Option<u128> {
    let Some(dn) = (d as u128).checked_mul(n as u128) else {
        return None;
    };
    let Some(s9) = 9u128.checked_mul(sigma) else {
        return None;
    };
    let Some(b20) = 20u128.checked_mul(b_w) else {
        return None;
    };
    let Some(lin) = s9.checked_add(b20) else {
        return None;
    };
    let Some(sq) = lin.checked_mul(lin) else {
        return None;
    };
    dn.checked_mul(sq)
}

/// Total, non-panicking exact `R_2 < 2` first-order quadratic budget
/// `(D * N) * horizon_t * 32 * b_w^2` compared strictly `< sigma^2`.
#[inline]
pub const fn renyi2_budget_lhs_checked(
    d: usize,
    n: usize,
    horizon_t: u128,
    b_w: u128,
) -> Option<u128> {
    let Some(dn) = (d as u128).checked_mul(n as u128) else {
        return None;
    };
    let Some(dnt) = dn.checked_mul(horizon_t) else {
        return None;
    };
    let Some(dnt32) = dnt.checked_mul(32) else {
        return None;
    };
    let Some(bw_sq) = b_w.checked_mul(b_w) else {
        return None;
    };
    dnt32.checked_mul(bw_sq)
}

/// Exact square-root-free integer RHS `(D * N) * (9 * sigma + 20 * b_w)^2` for the explicit
/// verifier `l_2^2` norm gate.
#[inline]
pub const fn blind_l2_gate_rhs_400(d: usize, n: usize, sigma: u128, b_w: u128) -> u128 {
    blind_l2_gate_rhs_400_checked(d, n, sigma, b_w).expect("blind_l2_gate_rhs_400 overflow")
}

/// Total, non-panicking explicit verifier `l_2^2` gate check
/// `400 * ||w_blind||_2^2 <= (D * N) * (9 * sigma + 20 * b_w)^2`.
#[inline]
pub fn check_blind_l2_sq_gate<const D: usize, const N: usize>(
    w_blind: &[CycPoly<D>; N],
    sigma: u128,
    b_w: u128,
) -> bool {
    let Some(l2_sq) = vec_l2_norm_sq_checked(w_blind) else {
        return false;
    };
    let Some(lhs) = 400u128.checked_mul(l2_sq) else {
        return false;
    };
    let Some(rhs) = blind_l2_gate_rhs_400_checked(D, N, sigma, b_w) else {
        return false;
    };
    lhs <= rhs
}

/// Width-certified branchless componentwise vector addition `u + v` in `R_D^N`.
#[inline]
pub fn vec_add_wrapping<const D: usize, const N: usize>(
    u: &[CycPoly<D>; N],
    v: &[CycPoly<D>; N],
) -> [CycPoly<D>; N] {
    let mut out = [CycPoly::<D>::zero(); N];
    let mut j = 0;
    while j < N {
        out[j] = u[j].add_wrapping(&v[j]);
        j += 1;
    }
    out
}

/// Width-certified branchless componentwise vector subtraction `u - v` in `R_D^N`.
#[inline]
pub fn vec_sub_wrapping<const D: usize, const N: usize>(
    u: &[CycPoly<D>; N],
    v: &[CycPoly<D>; N],
) -> [CycPoly<D>; N] {
    let mut out = [CycPoly::<D>::zero(); N];
    let mut j = 0;
    while j < N {
        out[j] = u[j].sub_wrapping(&v[j]);
        j += 1;
    }
    out
}

/// Componentwise vector addition `u + v` in `R_D^N`.
pub fn vec_add<const D: usize, const N: usize>(
    u: &[CycPoly<D>; N],
    v: &[CycPoly<D>; N],
) -> [CycPoly<D>; N] {
    let mut out = [CycPoly::<D>::zero(); N];
    let mut j = 0;
    while j < N {
        out[j] = u[j].add(&v[j]);
        j += 1;
    }
    out
}

/// Componentwise vector subtraction `u - v` in `R_D^N`.
pub fn vec_sub<const D: usize, const N: usize>(
    u: &[CycPoly<D>; N],
    v: &[CycPoly<D>; N],
) -> [CycPoly<D>; N] {
    let mut out = [CycPoly::<D>::zero(); N];
    let mut j = 0;
    while j < N {
        out[j] = u[j].sub(&v[j]);
        j += 1;
    }
    out
}

/// Ring-scalar action `c * w` on `w in R_D^N` matching `ArcheLat.Folding.polyScaleVec`.
pub fn poly_scale_vec<const D: usize, const N: usize>(
    c: &CycPoly<D>,
    w: &[CycPoly<D>; N],
) -> [CycPoly<D>; N] {
    let mut out = [CycPoly::<D>::zero(); N];
    let mut j = 0;
    while j < N {
        out[j] = c.mul_negacyclic(&w[j]);
        j += 1;
    }
    out
}

/// Width-certified branchless ring-scalar action `c * w` on `w in R_D^N` using
/// `CycPoly::mul_negacyclic_bounded_wrapping` when `D * ||c||_inf * ||w||_inf < 2^127` is
/// guaranteed by the caller (`c in C_{64, 47}` and bounded folding witnesses).
pub fn poly_scale_vec_bounded<const D: usize, const N: usize>(
    c: &CycPoly<D>,
    w: &[CycPoly<D>; N],
) -> [CycPoly<D>; N] {
    let mut out = [CycPoly::<D>::zero(); N];
    let mut j = 0;
    while j < N {
        out[j] = c.mul_negacyclic_bounded_wrapping(&w[j]);
        j += 1;
    }
    out
}

/// Projects an integer cyclotomic vector `w in R_D^N` modulo `q` into `R_{D, q}^N`
/// matching `ArcheLat.Folding.modVec`.
pub fn mod_vec<const D: usize, const N: usize>(w: &[CycPoly<D>; N], q: u64) -> [CycMod<D>; N] {
    assert!(
        q >= 2 && q <= (1u64 << 62),
        "modulus must satisfy 2 <= q <= 2^62"
    );
    let mu = barrett_mu_u128(q);
    let mut out = [CycMod::<D>::zero_unchecked(q); N];
    let mut j = 0;
    while j < N {
        out[j] = CycMod::from_cyc_poly_with_mu_unchecked(&w[j], q, mu);
        j += 1;
    }
    out
}

/// Internal branch-free Ajtai commitment for caller-validated canonical `a_mat` and `mu = barrett_mu_u128(q)`.
#[inline]
fn ajtai_commit_mod_with_mu_unchecked<const D: usize, const KAPPA: usize, const N: usize>(
    a_mat: &[[CycMod<D>; N]; KAPPA],
    w: &[CycPoly<D>; N],
    q: u64,
    mu: u128,
) -> [CycMod<D>; KAPPA] {
    let mut wm = [CycMod::<D>::zero_unchecked(q); N];
    let mut j = 0;
    while j < N {
        wm[j] = CycMod::from_cyc_poly_with_mu_unchecked(&w[j], q, mu);
        j += 1;
    }
    let mut out = [CycMod::<D>::zero_unchecked(q); KAPPA];
    let mut row = 0;
    while row < KAPPA {
        let mut acc = CycMod::<D>::zero_unchecked(q);
        let mut col = 0;
        while col < N {
            let prod = a_mat[row][col].mul_negacyclic_mod_with_mu_unchecked(&wm[col], mu);
            acc = acc.add_mod_unchecked(&prod);
            col += 1;
        }
        out[row] = acc;
        row += 1;
    }
    out
}

/// Ajtai / Module-SIS commitment `A * (w mod q)` over `R_{D, q}` matching
/// `ArcheLat.Folding.ajtaiCommit`.
pub fn ajtai_commit_mod_vec<const D: usize, const KAPPA: usize, const N: usize>(
    a_mat: &[[CycMod<D>; N]; KAPPA],
    w_mod: &[CycMod<D>; N],
    q: u64,
) -> [CycMod<D>; KAPPA] {
    assert!(
        is_canonical_matrix(a_mat, q),
        "ajtai_commit_mod_vec requires canonical a_mat with 2 <= q <= 2^62"
    );
    let mut col_chk = 0;
    while col_chk < N {
        assert!(
            w_mod[col_chk].modulus == q && w_mod[col_chk].is_canonical(),
            "ajtai_commit_mod_vec requires canonical w_mod"
        );
        col_chk += 1;
    }
    let mu = barrett_mu_u128(q);
    let mut out = [CycMod::<D>::zero_unchecked(q); KAPPA];
    let mut row = 0;
    while row < KAPPA {
        let mut acc = CycMod::<D>::zero_unchecked(q);
        let mut col = 0;
        while col < N {
            let prod = a_mat[row][col].mul_negacyclic_mod_with_mu_unchecked(&w_mod[col], mu);
            acc = acc.add_mod_unchecked(&prod);
            col += 1;
        }
        out[row] = acc;
        row += 1;
    }
    out
}

/// Ajtai commitment directly from an integer witness vector `w in R_D^N`.
#[inline]
pub fn ajtai_commit_mod<const D: usize, const KAPPA: usize, const N: usize>(
    a_mat: &[[CycMod<D>; N]; KAPPA],
    w: &[CycPoly<D>; N],
    q: u64,
) -> [CycMod<D>; KAPPA] {
    let wm = mod_vec(w, q);
    ajtai_commit_mod_vec(a_mat, &wm, q)
}

/// Constant-time multi-arity (`L`-to-1, `Symphony`-style) linear folding prover:
/// `w_fold = sum_{l=0}^{L-1} c_l * w_l`, matching `ArcheLat.EndToEnd.foldLinear`.
/// Routes exclusively through branchless `poly_scale_vec_bounded` and `vec_add_wrapping`
/// and scrubs intermediate scaled witness buffers before advancing.
pub fn fold_prove<const D: usize, const L: usize, const N: usize>(
    challenges: &[CycPoly<D>; L],
    witnesses: &[[CycPoly<D>; N]; L],
) -> [CycPoly<D>; N] {
    let mut acc = [CycPoly::<D>::zero(); N];
    let mut l = 0;
    while l < L {
        let mut term = poly_scale_vec_bounded(&challenges[l], &witnesses[l]);
        acc = vec_add_wrapping(&acc, &term);
        scrub_cyc_vec(&mut term);
        l += 1;
    }
    acc
}

/// Validates folding challenge-set membership for certified cyclotomic dimensions:
/// - `D == 64`: non-zero `c in C_{64, 47}^{spec}` (`1 <= ||c||_1 <= 47`, `||c||_inf <= 2`,
///   and `||(c * conj(c))^4||_1 <= 20^8 = 25,600,000,000`),
/// - `D == 128`: `c in C_{128, 31}` (`||c||_inf <= 1` and `||c||_1 == 31`, plus `c_0 == 1`
///   allowed at slot `0` of binary `L == 2` folding `w_0 + c_1 * w_1`).
#[inline]
fn is_valid_folding_challenge<const D: usize>(
    c: &CycPoly<D>,
    slot: usize,
    arity: usize,
) -> bool {
    if D == 64 {
        let Some(l1) = c.l1_norm_checked() else {
            return false;
        };
        if l1 == 0 || l1 > 47 || c.linf_norm() > 2 {
            return false;
        }
        match c.gelfand_gram_pow_l1_checked(2) {
            Some(g2) => g2 <= GELFAND_R2_L1_MAX,
            None => false,
        }
    } else if D == 128 {
        if arity == 2 && slot == 0 && *c == CycPoly::<D>::one() {
            return true;
        }
        c.linf_norm() <= 1 && c.l1_norm_checked() == Some(31)
    } else {
        false
    }
}

/// Total, fail-closed multi-arity (`L`-to-1) folding verifier:
/// 1. Validates `D in {64, 128}` (`D >= 32` power of two), `KAPPA >= 1`, `L >= 1`, `N >= 1`,
///    deterministic 64-bit Miller-Rabin partial-splitting primality `is_partial_split_prime(q)`
///    (`q % 32 == 17`), and canonical `< q` representatives in `a_mat` and `commitments`,
/// 2. Validates every challenge `challenges[l]` against `C_{64, 47}^{spec} \ {0}` (`D = 64`) or
///    `C_{128, 31}` (`D = 128`),
/// 3. Enforces `1 <= norm_bound <= 2^60`, anti-wraparound `2 * norm_bound < q`,
///    `vec_linf_norm(w_fold) <= norm_bound`, and the explicit `l_2^2` norm bound
///    `check_const_term_l2_claim(w_fold) <= (D * N) * norm_bound^2`, and
/// 4. Checks the homomorphic Ajtai commitment relation
///    `A * (w_fold mod q) == sum_{l=0}^{L-1} (c_l mod q) * cm_l`.
pub fn fold_verify<const D: usize, const KAPPA: usize, const L: usize, const N: usize>(
    a_mat: &[[CycMod<D>; N]; KAPPA],
    commitments: &[[CycMod<D>; KAPPA]; L],
    challenges: &[CycPoly<D>; L],
    w_fold: &[CycPoly<D>; N],
    norm_bound: u128,
    q: u64,
) -> bool {
    if D < 32
        || !D.is_power_of_two()
        || (D != 64 && D != 128)
        || KAPPA == 0
        || L == 0
        || N == 0
        || !is_partial_split_prime(q)
    {
        return false;
    }
    if norm_bound == 0 || norm_bound > VERIFIER_MAX_WITNESS_LINF {
        return false;
    }
    let Some(two_b) = norm_bound.checked_mul(2) else {
        return false;
    };
    if two_b >= (q as u128) {
        return false;
    }
    if !is_canonical_matrix(a_mat, q) {
        return false;
    }
    let mut l_chk = 0;
    while l_chk < L {
        if !is_canonical_cm_vec(&commitments[l_chk], q)
            || !is_valid_folding_challenge(&challenges[l_chk], l_chk, L)
        {
            return false;
        }
        l_chk += 1;
    }
    if vec_linf_norm(w_fold) > norm_bound {
        return false;
    }
    let Some(dn) = (D as u128).checked_mul(N as u128) else {
        return false;
    };
    let Some(b_sq) = norm_bound.checked_mul(norm_bound) else {
        return false;
    };
    let Some(max_l2_sq) = dn.checked_mul(b_sq) else {
        return false;
    };
    let Some(w_l2_sq) = check_const_term_l2_claim(w_fold) else {
        return false;
    };
    if w_l2_sq > max_l2_sq {
        return false;
    }

    let mu = barrett_mu_u128(q);
    let lhs = ajtai_commit_mod_with_mu_unchecked(a_mat, w_fold, q, mu);
    let mut rhs = [CycMod::<D>::zero_unchecked(q); KAPPA];
    let mut l = 0;
    while l < L {
        let cl_mod = CycMod::from_cyc_poly_with_mu_unchecked(&challenges[l], q, mu);
        let mut row = 0;
        while row < KAPPA {
            let term = cl_mod.mul_negacyclic_mod_with_mu_unchecked(&commitments[l][row], mu);
            rhs[row] = rhs[row].add_mod_unchecked(&term);
            row += 1;
        }
        l += 1;
    }
    lhs == rhs
}

/// Two-fork relaxed witness extractor for binary folding (`cm_0 + c_i * cm_1`, `i in {1, 2}`).
pub fn two_fork_extract<const D: usize, const N: usize>(
    c1: &CycPoly<D>,
    c2: &CycPoly<D>,
    w_fold1: &[CycPoly<D>; N],
    w_fold2: &[CycPoly<D>; N],
) -> (CycPoly<D>, [CycPoly<D>; N], [CycPoly<D>; N]) {
    let c_bar = c1.sub(c2);
    let c1_w2 = poly_scale_vec(c1, w_fold2);
    let c2_w1 = poly_scale_vec(c2, w_fold1);
    let w0_bar = vec_sub(&c1_w2, &c2_w1);
    let w1_bar = vec_sub(w_fold1, w_fold2);
    (c_bar, w0_bar, w1_bar)
}

/// Coordinatewise multi-fork relaxed witness extractor for `L`-to-1 linear folding.
pub fn coordinatewise_multi_fork_extract<const D: usize, const N: usize>(
    c_a: &CycPoly<D>,
    c_b: &CycPoly<D>,
    w_fold_a: &[CycPoly<D>; N],
    w_fold_b: &[CycPoly<D>; N],
) -> Option<(CycPoly<D>, [CycPoly<D>; N])> {
    if c_a == c_b {
        return None;
    }
    let c_bar = c_a.sub_checked(c_b)?;
    let mut w_coord_bar = [CycPoly::<D>::zero(); N];
    let mut j = 0;
    while j < N {
        w_coord_bar[j] = w_fold_a[j].sub_checked(&w_fold_b[j])?;
        j += 1;
    }
    Some((c_bar, w_coord_bar))
}

/// Total, non-panicking full unrelaxed modular witness extractor `(w0_mod, w1_mod)` in `R_{D, q}^N`
/// by inverting `(c_1 - c_2) mod q` via `CycMod::invert_mod_prime`.
pub fn two_fork_extract_unrelaxed_mod<const D: usize, const N: usize>(
    c1: &CycPoly<D>,
    c2: &CycPoly<D>,
    w_fold1: &[CycPoly<D>; N],
    w_fold2: &[CycPoly<D>; N],
    q: u64,
) -> Option<([CycMod<D>; N], [CycMod<D>; N])> {
    if D == 0 || !D.is_power_of_two() || D > 128 || N == 0 || q < 2 || q > (1u64 << 62) {
        return None;
    }
    let c_bar = c1.sub_checked(c2)?;
    let mut w0_bar = [CycPoly::<D>::zero(); N];
    let mut w1_bar = [CycPoly::<D>::zero(); N];
    let mut idx = 0;
    while idx < N {
        let c1_w2 = c1.mul_negacyclic_checked(&w_fold2[idx])?;
        let c2_w1 = c2.mul_negacyclic_checked(&w_fold1[idx])?;
        w0_bar[idx] = c1_w2.sub_checked(&c2_w1)?;
        w1_bar[idx] = w_fold1[idx].sub_checked(&w_fold2[idx])?;
        idx += 1;
    }
    let c_bar_mod = CycMod::from_cyc_poly(&c_bar, q);
    let c_inv = c_bar_mod.invert_mod_prime()?;
    let mu = barrett_mu_u128(q);
    let mut w0_mod = [CycMod::<D>::zero(q); N];
    let mut w1_mod = [CycMod::<D>::zero(q); N];
    let mut j = 0;
    while j < N {
        let w0j = CycMod::from_cyc_poly_with_mu_unchecked(&w0_bar[j], q, mu);
        let w1j = CycMod::from_cyc_poly_with_mu_unchecked(&w1_bar[j], q, mu);
        w0_mod[j] = c_inv.mul_negacyclic_mod_with_mu_unchecked(&w0j, mu);
        w1_mod[j] = c_inv.mul_negacyclic_mod_with_mu_unchecked(&w1j, mu);
        j += 1;
    }
    Some((w0_mod, w1_mod))
}

/// Module-SIS collision extractor matching `ArcheLat.Folding.ajtai_collision_yields_short_msis`.
pub fn extract_msis_collision<const D: usize, const KAPPA: usize, const N: usize>(
    a_mat: &[[CycMod<D>; N]; KAPPA],
    w: &[CycPoly<D>; N],
    w_alt: &[CycPoly<D>; N],
    bound_b: u128,
    q: u64,
) -> Option<[CycPoly<D>; N]> {
    if !is_canonical_matrix(a_mat, q) {
        return None;
    }
    if w == w_alt {
        return None;
    }
    if vec_linf_norm(w) > bound_b || vec_linf_norm(w_alt) > bound_b {
        return None;
    }
    let Some(two_b) = 2u128.checked_mul(bound_b) else {
        return None;
    };
    if two_b >= (q as u128) {
        return None;
    }
    if ajtai_commit_mod(a_mat, w, q) != ajtai_commit_mod(a_mat, w_alt, q) {
        return None;
    }
    // Width-certified: ||w||_inf <= bound_b, ||w_alt||_inf <= bound_b, and 2 * bound_b < q <= 2^62 < 2^127.
    let z = vec_sub_wrapping(w, w_alt);
    let z_mod = mod_vec(&z, q);
    let mut any_nonzero_mod = false;
    let mut j = 0;
    while j < N {
        if !z_mod[j].is_zero() {
            any_nonzero_mod = true;
            break;
        }
        j += 1;
    }
    if !any_nonzero_mod {
        return None;
    }
    let ker = ajtai_commit_mod_vec(a_mat, &z_mod, q);
    let mut row = 0;
    while row < KAPPA {
        if !ker[row].is_zero() {
            return None;
        }
        row += 1;
    }
    Some(z)
}

/// Zero-rejection, single-shot constant-time centered 4-fold Irwin-Hall (cubic B-spline) Renyi-2
/// mask sampler driven by `SHAKE256`.
pub fn sample_renyi_irwin_hall4_mask<const D: usize, const N: usize>(
    seed: &[u8],
    limb_bits: u32,
) -> [CycPoly<D>; N] {
    assert!(
        limb_bits >= 1 && limb_bits <= 32,
        "sample_renyi_irwin_hall4_mask requires 1 <= limb_bits <= 32"
    );
    let bit_mask: u64 = (1u64 << limb_bits) - 1;

    let mut xof = Shake256Xof::new();
    xof.absorb(b"ARCHE-LAT-v1-RENYI-IH4:");
    xof.absorb(&limb_bits.to_le_bytes());
    xof.absorb(seed);
    xof.finalize();

    let mut out = [CycPoly::<D>::zero(); N];
    let mut j = 0;
    while j < N {
        let mut i = 0;
        while i < D {
            let w0 = xof.next_u64();
            let w1 = xof.next_u64();
            let u1 = (w0 & bit_mask) as i128;
            let v1 = ((w0 >> 32) & bit_mask) as i128;
            let u2 = (w1 & bit_mask) as i128;
            let v2 = ((w1 >> 32) & bit_mask) as i128;
            out[j].coeffs[i] = (u1 - v1) + (u2 - v2);
            i += 1;
        }
        j += 1;
    }
    out
}

/// Output transcript of a `K`-digit Renyi-2 blind-folding step (`b = 32`, digits in `[-16, 16]`),
/// bound directly to `payload_commitment`, `mask_commitment`, and post-mask `challenge` (matching
/// `ArcheLat.Verifier.ExecutableFoldingVerifier.BlindFoldTranscript` 1-to-1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RenyiBlindTranscript<
    const D: usize,
    const KAPPA: usize,
    const N: usize,
    const K: usize,
> {
    pub blinded_witness: [CycPoly<D>; N],
    pub digit_witnesses: [[CycPoly<D>; N]; K],
    pub digit_commitments: [[CycMod<D>; KAPPA]; K],
    pub payload_commitment: [CycMod<D>; KAPPA],
    pub mask_commitment: [CycMod<D>; KAPPA],
    pub challenge: CycMod<D>,
}

/// Terminal single-prover IVC (`T_blind = 1`, `k_term = 4`) Renyi-2 blind-folding transcript alias.
pub type Renyi2TermIvcBlindTranscript<const D: usize, const KAPPA: usize, const N: usize> =
    RenyiBlindTranscript<D, KAPPA, N, K_RENYI_TERM_IVC>;

/// Terminal single-prover IVC `Symphony` `L = 16` (`k_term_sym = 5`) transcript alias.
pub type Renyi2TermSymphonyBlindTranscript<const D: usize, const KAPPA: usize, const N: usize> =
    RenyiBlindTranscript<D, KAPPA, N, K_RENYI_TERM_SYMPHONY>;

/// Single-coordinate (`k_renyi = 5`, `sigma = 2^24`) Renyi-2 blind-folding transcript alias.
pub type Renyi2BlindTranscript<const D: usize, const KAPPA: usize, const N: usize> =
    RenyiBlindTranscript<D, KAPPA, N, K_RENYI_BLIND>;

/// Full-vector per-round PCD (`k_pcd = 6`, `T = 2^20`) Renyi-2 transcript alias.
pub type Renyi2Vec256BlindTranscript<const D: usize, const KAPPA: usize, const N: usize> =
    RenyiBlindTranscript<D, KAPPA, N, K_RENYI_PCD_K6>;

/// High-margin per-round PCD (`k_pcd = 7`, `T = 2^20`, `R_2 <= 1.092 < 2`) transcript alias.
pub type Renyi2PcdK7BlindTranscript<const D: usize, const KAPPA: usize, const N: usize> =
    RenyiBlindTranscript<D, KAPPA, N, K_RENYI_PCD_K7>;

/// Constant-time secret-witness core of `K`-layer balanced base-32 Renyi-2 blind folding for
/// caller-validated public `(a_mat, challenge, q, mu)`. Computes `w_blind = r_mask + c * w_payload`
/// with zero secret-dependent conditional branches, zero early returns, and scrubs intermediate
/// `scaled_payload` and `decomp` buffers before returning `(transcript, status_ok)`.
#[inline]
pub(crate) fn blind_fold_renyi_ct_core<
    const D: usize,
    const KAPPA: usize,
    const N: usize,
    const K: usize,
>(
    a_mat: &[[CycMod<D>; N]; KAPPA],
    w_payload: &[CycPoly<D>; N],
    r_mask: &[CycPoly<D>; N],
    challenge: &CycPoly<D>,
    b_w: u128,
    sigma_renyi: u128,
    q: u64,
    mu: u128,
) -> (RenyiBlindTranscript<D, KAPPA, N, K>, u8) {
    let pay_raw_ok = black_box((vec_linf_norm(w_payload) <= b_w) as u8);
    let mut scaled_payload = poly_scale_vec_bounded(challenge, w_payload);
    let pay_scaled_ok = black_box((vec_linf_norm(&scaled_payload) <= b_w) as u8);
    let mask_ok = black_box((vec_linf_norm(r_mask) <= sigma_renyi) as u8);
    let mut status_ok = black_box((pay_raw_ok & pay_scaled_ok) & mask_ok);

    let challenge_mod = CycMod::from_cyc_poly_with_mu_unchecked(challenge, q, mu);
    let payload_commitment = ajtai_commit_mod_with_mu_unchecked(a_mat, w_payload, q, mu);
    let mask_commitment = ajtai_commit_mod_with_mu_unchecked(a_mat, r_mask, q, mu);

    let w_blind = vec_add_wrapping(r_mask, &scaled_payload);
    scrub_cyc_vec(&mut scaled_payload);
    let mut digit_witnesses = [[CycPoly::<D>::zero(); N]; K];

    let mut j = 0;
    while j < N {
        let (mut decomp, dec_ok) = balanced_decomp_b32_ct::<D, K>(&w_blind[j]);
        status_ok = black_box(status_ok & dec_ok);
        let mut m = 0;
        while m < K {
            digit_witnesses[m][j] = decomp[m];
            m += 1;
        }
        scrub_cyc_vec(&mut decomp);
        j += 1;
    }

    let mut digit_commitments = [[CycMod::<D>::zero_unchecked(q); KAPPA]; K];
    let mut m = 0;
    while m < K {
        digit_commitments[m] =
            ajtai_commit_mod_with_mu_unchecked(a_mat, &digit_witnesses[m], q, mu);
        m += 1;
    }

    (
        RenyiBlindTranscript {
            blinded_witness: w_blind,
            digit_witnesses,
            digit_commitments,
            payload_commitment,
            mask_commitment,
            challenge: challenge_mod,
        },
        status_ok,
    )
}

/// Generic `K`-layer balanced base-32 Renyi-2 blind-folding executor.
/// Routes all secret-witness operations through `blind_fold_renyi_ct_core` (`w_blind = r_mask + c * w_payload`
/// via branchless `poly_scale_vec_bounded` + wrapping addition, constant-time status mask accumulation,
/// zero secret early returns, and stack temporary scrubbing) and scrubs transcript buffers on rejection.
pub fn blind_fold_renyi_generic<
    const D: usize,
    const KAPPA: usize,
    const N: usize,
    const K: usize,
>(
    a_mat: &[[CycMod<D>; N]; KAPPA],
    w_payload: &[CycPoly<D>; N],
    r_mask: &[CycPoly<D>; N],
    challenge: &CycPoly<D>,
    b_w: u128,
    sigma_renyi: u128,
    verify_monomials: bool,
    q: u64,
) -> Option<RenyiBlindTranscript<D, KAPPA, N, K>> {
    let params_bad: bool = (D < 32)
        | (D > (1usize << 14))
        | (!D.is_power_of_two())
        | (KAPPA == 0)
        | (N == 0)
        | (K == 0)
        | (b_w >= VERIFIER_MAX_SCALE_PARAM)
        | (sigma_renyi >= VERIFIER_MAX_SCALE_PARAM)
        | (challenge.linf_norm() >= VERIFIER_MAX_SCALE_PARAM)
        | balanced_capacity_checked(32, K).is_none()
        | (!is_canonical_matrix(a_mat, q));
    if black_box(params_bad) {
        return None;
    }
    let mu = barrett_mu_u128(q);
    let (mut tr, mut status_ok) =
        blind_fold_renyi_ct_core(a_mat, w_payload, r_mask, challenge, b_w, sigma_renyi, q, mu);

    if verify_monomials {
        let mut j = 0;
        while j < N {
            let mut digits_j = [CycPoly::<D>::zero(); K];
            let mut m = 0;
            while m < K {
                digits_j[m] = tr.digit_witnesses[m][j];
                let mut i = 0;
                while i < D {
                    status_ok &=
                        black_box(verify_monomial_digit_proof::<D>(digits_j[m].coeffs[i]) as u8);
                    i += 1;
                }
                m += 1;
            }
            let recon_ok = balanced_reconstruct_b32::<D, K>(&digits_j) == Some(tr.blinded_witness[j]);
            status_ok &= black_box(recon_ok as u8);
            scrub_cyc_vec(&mut digits_j);
            j += 1;
        }

        let direct_cm =
            ajtai_commit_mod_with_mu_unchecked(a_mat, &tr.blinded_witness, q, mu);
        let mut recon_cm = [CycMod::<D>::zero_unchecked(q); KAPPA];
        let radix_mod = mod_u64_from_i128(32, q);
        let mut radix_pow = 1u64;
        let mut m2 = 0;
        while m2 < K {
            let mut row = 0;
            while row < KAPPA {
                let scaled = tr.digit_commitments[m2][row].scale_mod(radix_pow);
                recon_cm[row] = recon_cm[row].add_mod_unchecked(&scaled);
                row += 1;
            }
            radix_pow = mul_mod_u64(radix_pow, radix_mod, q);
            m2 += 1;
        }
        let mut sum_pay_mask = [CycMod::<D>::zero_unchecked(q); KAPPA];
        let mut r_idx = 0;
        while r_idx < KAPPA {
            let c_pay = tr
                .challenge
                .mul_negacyclic_mod_with_mu_unchecked(&tr.payload_commitment[r_idx], mu);
            sum_pay_mask[r_idx] = tr.mask_commitment[r_idx].add_mod_unchecked(&c_pay);
            r_idx += 1;
        }
        status_ok &= black_box((recon_cm == direct_cm) as u8);
        status_ok &= black_box((direct_cm == sum_pay_mask) as u8);
    }

    if black_box(status_ok) == 0 {
        scrub_cyc_vec(&mut tr.blinded_witness);
        let mut m = 0;
        while m < K {
            scrub_cyc_vec(&mut tr.digit_witnesses[m]);
            m += 1;
        }
        None
    } else {
        Some(tr)
    }
}

/// Total, fail-closed 8-gate verifier for `K`-digit Renyi-2 blind folding, aligned 1-to-1 with
/// `ArcheLat.Verifier.ExecutableFoldingVerifier.verifyBlindFoldTranscript`:
/// 1. `InvalidDimensionsOrModulus`: `D >= 32` power of two, `N, KAPPA, K >= 1`,
///    `is_partial_split_prime(q)` (12-base 64-bit Miller-Rabin + `q % 32 == 17`), and canonical
///    `< q` representatives in `a_mat`, `digit_commitments`, `payload_commitment`, and `mask_commitment`.
/// 2. `WitnessWidthOverflow`: checked strictly FIRST before `l_2^2`, enforcing `sigma, b_w, horizon_t < 2^56`,
///    `K <= 25`, `||w_blind||_inf <= 2^60`, and `u128` safety of `400 * ||w_blind||_2^2`,
///    `blind_l2_gate_rhs_400`, and `renyi2_budget_lhs`.
/// 3. `InvalidBlindingParams`: enforces `sigma >= 1`, `horizon_t >= 1`, `128 * b_w <= sigma`,
///    `sigma + b_w <= M(32, K)`, and `(D * N) * horizon_t * 32 * b_w^2 < sigma^2` (`R_2 < 2`).
/// 4. `L2GateExceeded`: enforces `400 * ||w_blind||_2^2 <= (D * N) * (9 * sigma + 20 * b_w)^2`.
/// 5. `DigitRangeViolation`: enforces `||d_{m,j}||_inf <= 16` across all `K * N` digit polynomials
///    (or bit-free quadratic monomial extraction `verify_monomial_digit_proof` when `verify_monomials == true`).
/// 6. `ReconstructionMismatch`: enforces `sum_{m=0}^{K-1} 32^m * d_{m,j} == w_blind[j]` for all `j`.
/// 7. `CommitmentMismatch`: enforces `A * (d_m mod q) == tr.digit_commitments[m]` for all `m`.
/// 8. `PayloadCommitmentMismatch`: enforces `A * (w_blind mod q) == (mask_commitment + challenge * payload_commitment) mod q`.
pub fn blind_fold_verify_l2_gated_detailed<
    const D: usize,
    const KAPPA: usize,
    const N: usize,
    const K: usize,
>(
    a_mat: &[[CycMod<D>; N]; KAPPA],
    tr: &RenyiBlindTranscript<D, KAPPA, N, K>,
    sigma: u128,
    b_w: u128,
    horizon_t: u128,
    verify_monomials: bool,
    q: u64,
) -> Result<(), VerifyError> {
    // Gate 1: InvalidDimensionsOrModulus
    if D < 32
        || !D.is_power_of_two()
        || N == 0
        || KAPPA == 0
        || K == 0
        || !is_partial_split_prime(q)
        || !is_canonical_matrix(a_mat, q)
        || !is_canonical_cm_vec(&tr.payload_commitment, q)
        || !is_canonical_cm_vec(&tr.mask_commitment, q)
        || tr.challenge.modulus != q
        || !tr.challenge.is_canonical()
    {
        return Err(VerifyError::InvalidDimensionsOrModulus);
    }
    let mut m_chk = 0;
    while m_chk < K {
        if !is_canonical_cm_vec(&tr.digit_commitments[m_chk], q) {
            return Err(VerifyError::InvalidDimensionsOrModulus);
        }
        m_chk += 1;
    }

    // Gate 2: WitnessWidthOverflow (strictly before computing vec_l2_norm_sq)
    if sigma >= VERIFIER_MAX_SCALE_PARAM
        || b_w >= VERIFIER_MAX_SCALE_PARAM
        || horizon_t >= VERIFIER_MAX_SCALE_PARAM
        || K > 25
        || vec_linf_norm(&tr.blinded_witness) > VERIFIER_MAX_WITNESS_LINF
    {
        return Err(VerifyError::WitnessWidthOverflow);
    }
    let Some(cap) = balanced_capacity_checked(32, K) else {
        return Err(VerifyError::WitnessWidthOverflow);
    };
    let Some(l2_sq) = vec_l2_norm_sq_checked(&tr.blinded_witness) else {
        return Err(VerifyError::WitnessWidthOverflow);
    };
    let Some(lhs_400) = 400u128.checked_mul(l2_sq) else {
        return Err(VerifyError::WitnessWidthOverflow);
    };
    let Some(rhs_400) = blind_l2_gate_rhs_400_checked(D, N, sigma, b_w) else {
        return Err(VerifyError::WitnessWidthOverflow);
    };
    let Some(renyi_lhs) = renyi2_budget_lhs_checked(D, N, horizon_t, b_w) else {
        return Err(VerifyError::WitnessWidthOverflow);
    };
    let Some(sigma_sq) = sigma.checked_mul(sigma) else {
        return Err(VerifyError::WitnessWidthOverflow);
    };

    // Gate 3: InvalidBlindingParams
    if sigma == 0
        || horizon_t == 0
        || b_w.checked_mul(128).map_or(true, |min_s| min_s > sigma)
        || sigma.checked_add(b_w).map_or(true, |sum_sb| sum_sb > cap)
        || renyi_lhs >= sigma_sq
    {
        return Err(VerifyError::InvalidBlindingParams);
    }

    // Gate 4: L2GateExceeded
    if lhs_400 > rhs_400 {
        return Err(VerifyError::L2GateExceeded);
    }

    // Gate 5: DigitRangeViolation
    let mut m_dig = 0;
    while m_dig < K {
        let mut j_dig = 0;
        while j_dig < N {
            if verify_monomials {
                let mut i = 0;
                while i < D {
                    if !verify_monomial_digit_proof::<D>(
                        tr.digit_witnesses[m_dig][j_dig].coeffs[i],
                    ) {
                        return Err(VerifyError::DigitRangeViolation);
                    }
                    i += 1;
                }
            } else if tr.digit_witnesses[m_dig][j_dig].linf_norm() > 16 {
                return Err(VerifyError::DigitRangeViolation);
            }
            j_dig += 1;
        }
        m_dig += 1;
    }

    // Gate 6: ReconstructionMismatch (width-certified: K <= 25, ||d_m||_inf <= 16, ||w_blind||_inf <= 2^60)
    let mut j = 0;
    while j < N {
        let mut digits_j = [CycPoly::<D>::zero(); K];
        let mut m = 0;
        while m < K {
            digits_j[m] = tr.digit_witnesses[m][j];
            m += 1;
        }
        let Some(recon_j) = balanced_reconstruct_b32::<D, K>(&digits_j) else {
            return Err(VerifyError::ReconstructionMismatch);
        };
        if tr.blinded_witness[j].sub_wrapping(&recon_j).linf_norm() != 0 {
            return Err(VerifyError::ReconstructionMismatch);
        }
        j += 1;
    }

    // Gate 7: CommitmentMismatch
    let mu = barrett_mu_u128(q);
    let mut m = 0;
    while m < K {
        if ajtai_commit_mod_with_mu_unchecked(a_mat, &tr.digit_witnesses[m], q, mu)
            != tr.digit_commitments[m]
        {
            return Err(VerifyError::CommitmentMismatch);
        }
        m += 1;
    }

    // Gate 8: PayloadCommitmentMismatch (`A * (w_blind mod q) == (mask_commitment + c * payload_commitment) mod q`)
    let w_blind_cm = ajtai_commit_mod_with_mu_unchecked(a_mat, &tr.blinded_witness, q, mu);
    let mut row = 0;
    while row < KAPPA {
        let c_pay = tr
            .challenge
            .mul_negacyclic_mod_with_mu_unchecked(&tr.payload_commitment[row], mu);
        let expected_row = tr.mask_commitment[row].add_mod_unchecked(&c_pay);
        if w_blind_cm[row] != expected_row {
            return Err(VerifyError::PayloadCommitmentMismatch);
        }
        row += 1;
    }

    Ok(())
}

/// Boolean wrapper around `blind_fold_verify_l2_gated_detailed` (`verify_monomials = false`).
pub fn blind_fold_verify_l2_gated<
    const D: usize,
    const KAPPA: usize,
    const N: usize,
    const K: usize,
>(
    a_mat: &[[CycMod<D>; N]; KAPPA],
    tr: &RenyiBlindTranscript<D, KAPPA, N, K>,
    sigma: u128,
    b_w: u128,
    horizon_t: u128,
    q: u64,
) -> bool {
    blind_fold_verify_l2_gated_detailed(a_mat, tr, sigma, b_w, horizon_t, false, q).is_ok()
}

/// Executes terminal single-prover IVC Renyi-2 blind folding (`T_blind = 1`, `k_term = 4`).
pub fn blind_fold_renyi2_terminal_ivc<const D: usize, const KAPPA: usize, const N: usize>(
    a_mat: &[[CycMod<D>; N]; KAPPA],
    w_payload: &[CycPoly<D>; N],
    r_mask: &[CycPoly<D>; N],
    challenge: &CycPoly<D>,
    b_w: u128,
    verify_monomials: bool,
    q: u64,
) -> Option<Renyi2TermIvcBlindTranscript<D, KAPPA, N>> {
    let m_coords = D.checked_mul(N)?;
    let mult = if m_coords <= 256 {
        256u128
    } else if m_coords <= 4096 {
        512u128
    } else {
        return None;
    };
    let sigma_term = mult.checked_mul(b_w)?;
    blind_fold_renyi_generic::<D, KAPPA, N, K_RENYI_TERM_IVC>(
        a_mat,
        w_payload,
        r_mask,
        challenge,
        b_w,
        sigma_term,
        verify_monomials,
        q,
    )
}

/// Executes terminal single-prover IVC Renyi-2 blind folding for `Symphony` `L = 16` folded payloads.
pub fn blind_fold_renyi2_terminal_symphony<const D: usize, const KAPPA: usize, const N: usize>(
    a_mat: &[[CycMod<D>; N]; KAPPA],
    w_payload: &[CycPoly<D>; N],
    r_mask: &[CycPoly<D>; N],
    challenge: &CycPoly<D>,
    b_w: u128,
    verify_monomials: bool,
    q: u64,
) -> Option<Renyi2TermSymphonyBlindTranscript<D, KAPPA, N>> {
    let sigma_term_sym = 1u128 << 22;
    blind_fold_renyi_generic::<D, KAPPA, N, K_RENYI_TERM_SYMPHONY>(
        a_mat,
        w_payload,
        r_mask,
        challenge,
        b_w,
        sigma_term_sym,
        verify_monomials,
        q,
    )
}

/// Executes single-coordinate-scale Renyi-2 blind folding (`sigma_renyi = 2^14 * B_w`, `k_renyi = 5`).
pub fn blind_fold_renyi2<const D: usize, const KAPPA: usize, const N: usize>(
    a_mat: &[[CycMod<D>; N]; KAPPA],
    w_payload: &[CycPoly<D>; N],
    r_mask: &[CycPoly<D>; N],
    challenge: &CycPoly<D>,
    b_w: u128,
    verify_monomials: bool,
    q: u64,
) -> Option<Renyi2BlindTranscript<D, KAPPA, N>> {
    let sigma_renyi = (1u128 << 14).checked_mul(b_w)?;
    blind_fold_renyi_generic::<D, KAPPA, N, K_RENYI_BLIND>(
        a_mat,
        w_payload,
        r_mask,
        challenge,
        b_w,
        sigma_renyi,
        verify_monomials,
        q,
    )
}

/// Executes per-round PCD (`T = 2^20` rounds, `k_pcd = 6`) Renyi-2 blind folding.
pub fn blind_fold_renyi2_pcd_k6<const D: usize, const KAPPA: usize, const N: usize>(
    a_mat: &[[CycMod<D>; N]; KAPPA],
    w_payload: &[CycPoly<D>; N],
    r_mask: &[CycPoly<D>; N],
    challenge: &CycPoly<D>,
    b_w: u128,
    verify_monomials: bool,
    q: u64,
) -> Option<Renyi2Vec256BlindTranscript<D, KAPPA, N>> {
    let m_coords = D.checked_mul(N)?;
    let mult = if m_coords <= 256 {
        1u128 << 18
    } else if m_coords <= 5760 {
        1u128 << 19
    } else {
        return None;
    };
    let sigma_pcd = mult.checked_mul(b_w)?;
    blind_fold_renyi_generic::<D, KAPPA, N, K_RENYI_PCD_K6>(
        a_mat,
        w_payload,
        r_mask,
        challenge,
        b_w,
        sigma_pcd,
        verify_monomials,
        q,
    )
}

/// Alias for `blind_fold_renyi2_pcd_k6`.
#[inline]
pub fn blind_fold_renyi2_vec256<const D: usize, const KAPPA: usize, const N: usize>(
    a_mat: &[[CycMod<D>; N]; KAPPA],
    w_payload: &[CycPoly<D>; N],
    r_mask: &[CycPoly<D>; N],
    challenge: &CycPoly<D>,
    b_w: u128,
    verify_monomials: bool,
    q: u64,
) -> Option<Renyi2Vec256BlindTranscript<D, KAPPA, N>> {
    blind_fold_renyi2_pcd_k6(a_mat, w_payload, r_mask, challenge, b_w, verify_monomials, q)
}

/// Executes high-margin per-round PCD (`T = 2^20`, `m <= 5,760`, `k_pcd = 7`, `sigma_pcd = 2^30`).
pub fn blind_fold_renyi2_pcd_k7<const D: usize, const KAPPA: usize, const N: usize>(
    a_mat: &[[CycMod<D>; N]; KAPPA],
    w_payload: &[CycPoly<D>; N],
    r_mask: &[CycPoly<D>; N],
    challenge: &CycPoly<D>,
    b_w: u128,
    verify_monomials: bool,
    q: u64,
) -> Option<Renyi2PcdK7BlindTranscript<D, KAPPA, N>> {
    let m_coords = D.checked_mul(N)?;
    if m_coords > 5760 {
        return None;
    }
    let sigma_pcd = (1u128 << 20).checked_mul(b_w)?;
    blind_fold_renyi_generic::<D, KAPPA, N, K_RENYI_PCD_K7>(
        a_mat,
        w_payload,
        r_mask,
        challenge,
        b_w,
        sigma_pcd,
        verify_monomials,
        q,
    )
}

/// Signed 192-bit integer (`(-1)^neg * mag`) used to execute real 139-bit statistical-flooding
/// masks (`sigma_stat = 2^128 * B_w = 2^138`) without floating point or truncation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct I192 {
    pub neg: bool,
    pub mag: U192,
}

#[inline]
const fn u192_wrapping_add(a: U192, b: U192) -> U192 {
    let (l0, c0) = a.limbs[0].overflowing_add(b.limbs[0]);
    let (t1, c1a) = a.limbs[1].overflowing_add(b.limbs[1]);
    let (l1, c1b) = t1.overflowing_add(c0 as u64);
    let c1 = (c1a as u64) | (c1b as u64);
    let l2 = a.limbs[2].wrapping_add(b.limbs[2]).wrapping_add(c1);
    U192 {
        limbs: [l0, l1, l2],
    }
}

#[inline]
const fn u192_wrapping_sub(a: U192, b: U192) -> (U192, u64) {
    let (l0, b0) = a.limbs[0].overflowing_sub(b.limbs[0]);
    let (t1, b1a) = a.limbs[1].overflowing_sub(b.limbs[1]);
    let (l1, b1b) = t1.overflowing_sub(b0 as u64);
    let b1 = (b1a as u64) | (b1b as u64);
    let (t2, b2a) = a.limbs[2].overflowing_sub(b.limbs[2]);
    let (l2, b2b) = t2.overflowing_sub(b1);
    let borrow = (b2a as u64) | (b2b as u64);
    (
        U192 {
            limbs: [l0, l1, l2],
        },
        borrow,
    )
}

#[inline]
const fn u192_select(mask: u64, if_true: U192, if_false: U192) -> U192 {
    U192 {
        limbs: [
            (if_true.limbs[0] & mask) | (if_false.limbs[0] & !mask),
            (if_true.limbs[1] & mask) | (if_false.limbs[1] & !mask),
            (if_true.limbs[2] & mask) | (if_false.limbs[2] & !mask),
        ],
    }
}

impl I192 {
    pub const ZERO: Self = Self {
        neg: false,
        mag: U192::ZERO,
    };

    #[inline]
    pub const fn from_i128(x: i128) -> Self {
        let mag = U192::from_u128(x.unsigned_abs());
        let nz = ((x != 0) as u8) & ((x < 0) as u8);
        Self { neg: nz != 0, mag }
    }

    /// Branchless signed 192-bit addition (`self + rhs`) with zero secret-dependent control flow.
    pub fn add(self, rhs: Self) -> Self {
        let sum_mag = u192_wrapping_add(self.mag, rhs.mag);
        let (sub_ab, a_lt_b) = u192_wrapping_sub(self.mag, rhs.mag);
        let (sub_ba, _) = u192_wrapping_sub(rhs.mag, self.mag);

        let a_lt_b_mask = black_box(0u64.wrapping_sub(a_lt_b));
        let diff_mag = u192_select(a_lt_b_mask, sub_ba, sub_ab);
        let diff_neg_bit =
            (((rhs.neg as u64) & a_lt_b_mask) | ((self.neg as u64) & !a_lt_b_mask)) & 1;

        let same_sign_mask = black_box(0u64.wrapping_sub((self.neg == rhs.neg) as u64));
        let res_mag = u192_select(same_sign_mask, sum_mag, diff_mag);
        let raw_neg_bit =
            (((self.neg as u64) & same_sign_mask) | (diff_neg_bit & !same_sign_mask)) & 1;

        let any_nz = res_mag.limbs[0] | res_mag.limbs[1] | res_mag.limbs[2];
        let nz_bit = (any_nz | any_nz.wrapping_neg()) >> 63;
        Self {
            neg: black_box(raw_neg_bit & nz_bit) != 0,
            mag: res_mag,
        }
    }

    /// Exact branchless balanced base-32 decomposition into `K_STAT_BLIND = 28` digits in
    /// `[-16, 16]` matching `ArcheLat.RangeProof.scalarBalDecomp` over 192-bit signed integers
    /// via register-resident bit-shifts and a hoisted two's-complement sign mask (zero inner-loop
    /// stack spills, zero short-circuit `&&`, zero division, zero secret branches).
    pub fn balanced_decomp_b32_28(self) -> [i128; K_STAT_BLIND] {
        let mut out = [0i128; K_STAT_BLIND];
        let mut l0 = self.mag.limbs[0];
        let mut l1 = self.mag.limbs[1];
        let mut l2 = self.mag.limbs[2];
        let sign_mask = black_box(0i64.wrapping_sub(((self.neg as u64) & 1) as i64));
        let mut m = 0;
        while m < K_STAT_BLIND {
            let rem = l0 & 31;
            let wrap = (16u64.wrapping_sub(rem)) >> 63;
            let nat_d64 = (rem as i64).wrapping_sub((wrap << 5) as i64);
            out[m] = ((nat_d64 ^ sign_mask).wrapping_sub(sign_mask)) as i128;
            let q0 = (l0 >> 5) | (l1 << 59);
            let q1 = (l1 >> 5) | (l2 << 59);
            let q2 = l2 >> 5;
            let (nl0, c0) = q0.overflowing_add(wrap);
            let (nl1, c1) = q1.overflowing_add(c0 as u64);
            l0 = nl0;
            l1 = nl1;
            l2 = q2.wrapping_add(c1 as u64);
            m += 1;
        }
        out
    }

    /// Reconstructs an `I192` from `28` balanced base-32 digits via Horner evaluation.
    pub fn reconstruct_b32_28(digits: &[i128; K_STAT_BLIND]) -> Self {
        let mut acc = Self::ZERO;
        let mut m = K_STAT_BLIND;
        while m > 0 {
            m -= 1;
            let scaled_mag = acc.mag.mul_u64(32);
            let any_nz = scaled_mag.limbs[0] | scaled_mag.limbs[1] | scaled_mag.limbs[2];
            let nz_bit = (any_nz | any_nz.wrapping_neg()) >> 63;
            let scaled = Self {
                neg: ((acc.neg as u64) & nz_bit) != 0,
                mag: scaled_mag,
            };
            acc = scaled.add(Self::from_i128(digits[m]));
        }
        acc
    }

    /// Division-free, zero-secret-branch modular reduction modulo `q` (`2 <= q <= 2^62`) into `[0, q)`.
    pub fn rem_mod_u64(self, q: u64) -> u64 {
        assert!(
            q >= 2 && q <= (1u64 << 62),
            "modulus must satisfy 2 <= q <= 2^62"
        );
        let mu = barrett_mu_u128(q);
        let lo = (self.mag.limbs[0] as u128) | ((self.mag.limbs[1] as u128) << 64);
        let hi = self.mag.limbs[2];
        let r = barrett_reduce_u192_with_mu(lo, hi, q, mu);
        let neg_nz = (self.neg as u64) & ((r | r.wrapping_neg()) >> 63);
        let mask = black_box(0u64.wrapping_sub(neg_nz));
        let flipped = ct_sub_mod_u64(0, r, q);
        (r & !mask) | (flipped & mask)
    }
}

/// Deterministic 138-bit statistical flooding mask sampler (`|r| < 2^138`) driven by `SHAKE256`
/// using pure bitwise `&` + `black_box` (zero short-circuit `&&` on secret sign bits).
pub fn sample_stat_flood_138_mask<const D: usize, const N: usize>(seed: &[u8]) -> [[I192; D]; N] {
    let mut xof = Shake256Xof::new();
    xof.absorb(b"ARCHE-LAT-v1-STAT-138:");
    xof.absorb(seed);
    xof.finalize();
    let mut stat_mask = [[I192::ZERO; D]; N];
    let mut j = 0;
    while j < N {
        let mut i = 0;
        while i < D {
            let lo = xof.next_u64();
            let mid = xof.next_u64();
            let hi_and_sign = xof.next_u64();
            let hi = hi_and_sign & 0x03FF;
            let sign_bit = (hi_and_sign >> 63) & 1;
            let any = lo | mid | hi;
            let nz_bit = (any | any.wrapping_neg()) >> 63;
            let neg_bit = black_box(sign_bit & nz_bit);
            stat_mask[j][i] = I192 {
                neg: neg_bit != 0,
                mag: U192 {
                    limbs: [lo, mid, hi],
                },
            };
            i += 1;
        }
        j += 1;
    }
    stat_mask
}

/// Output transcript of a 128-bit statistical-flooding blind-folding step (`k_stat = 28` layers).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StatBlindTranscript<const D: usize, const KAPPA: usize, const N: usize> {
    pub digit_witnesses: [[CycPoly<D>; N]; K_STAT_BLIND],
    pub digit_commitments: [[CycMod<D>; KAPPA]; K_STAT_BLIND],
}

/// Executes the `k_stat = 28` statistical-flooding blind-folding baseline (`sigma_stat >= 2^138`),
/// scrubbing temporary `I192` and digit buffers before returning.
pub fn blind_fold_stat_baseline<const D: usize, const KAPPA: usize, const N: usize>(
    a_mat: &[[CycMod<D>; N]; KAPPA],
    w_payload: &[CycPoly<D>; N],
    r_stat_mask: &[[I192; D]; N],
    verify_monomials: bool,
    q: u64,
) -> Option<StatBlindTranscript<D, KAPPA, N>> {
    if D < 32 || !D.is_power_of_two() || KAPPA == 0 || N == 0 || !is_canonical_matrix(a_mat, q) {
        return None;
    }
    let mu = barrett_mu_u128(q);
    let mut digit_witnesses = [[CycPoly::<D>::zero(); N]; K_STAT_BLIND];
    let mut status_ok = 1u8;

    let mut j = 0;
    while j < N {
        let mut i = 0;
        while i < D {
            let mut blinded = [I192::from_i128(w_payload[j].coeffs[i]).add(r_stat_mask[j][i])];
            let mut sc = blinded[0].balanced_decomp_b32_28();
            if verify_monomials {
                status_ok &= black_box((I192::reconstruct_b32_28(&sc) == blinded[0]) as u8);
            }
            let mut m = 0;
            while m < K_STAT_BLIND {
                status_ok &= black_box((ct_abs_i128(sc[m]) <= 16) as u8);
                if verify_monomials {
                    status_ok &= black_box(verify_monomial_digit_proof::<D>(sc[m]) as u8);
                }
                digit_witnesses[m][j].coeffs[i] = sc[m];
                m += 1;
            }
            scrub_slice_i128(&mut sc);
            scrub_i192_slice(&mut blinded);
            i += 1;
        }
        j += 1;
    }

    let mut digit_commitments = [[CycMod::<D>::zero_unchecked(q); KAPPA]; K_STAT_BLIND];
    let mut m = 0;
    while m < K_STAT_BLIND {
        digit_commitments[m] =
            ajtai_commit_mod_with_mu_unchecked(a_mat, &digit_witnesses[m], q, mu);
        m += 1;
    }

    if verify_monomials {
        let mut w_blind_mod = [CycMod::<D>::zero_unchecked(q); N];
        let mut j2 = 0;
        while j2 < N {
            let mut i2 = 0;
            while i2 < D {
                let mut blinded =
                    [I192::from_i128(w_payload[j2].coeffs[i2]).add(r_stat_mask[j2][i2])];
                w_blind_mod[j2].coeffs[i2] = blinded[0].rem_mod_u64(q);
                scrub_i192_slice(&mut blinded);
                i2 += 1;
            }
            j2 += 1;
        }
        let direct_cm = ajtai_commit_mod_vec(a_mat, &w_blind_mod, q);

        let mut recon_cm = [CycMod::<D>::zero_unchecked(q); KAPPA];
        let radix_mod = mod_u64_from_i128(32, q);
        let mut radix_pow = 1u64;
        let mut m2 = 0;
        while m2 < K_STAT_BLIND {
            let mut row = 0;
            while row < KAPPA {
                let scaled = digit_commitments[m2][row].scale_mod(radix_pow);
                recon_cm[row] = recon_cm[row].add_mod_unchecked(&scaled);
                row += 1;
            }
            radix_pow = mul_mod_u64(radix_pow, radix_mod, q);
            m2 += 1;
        }
        status_ok &= black_box((recon_cm == direct_cm) as u8);
    }

    if black_box(status_ok) == 0 {
        let mut m3 = 0;
        while m3 < K_STAT_BLIND {
            scrub_cyc_vec(&mut digit_witnesses[m3]);
            m3 += 1;
        }
        None
    } else {
        Some(StatBlindTranscript {
            digit_witnesses,
            digit_commitments,
        })
    }
}

/// Non-inlined concrete `D = 64` monomorphizations of all 9 secret-consuming prover kernels and
/// stack scrubbers so `cargo rustc --lib --release -- --emit=asm` always emits standalone machine
/// symbols audited by `scripts/verify_ct_asm_and_ville_gate.py`.
pub mod ct_audit {
    use core::hint::black_box;

    use super::{
        blind_fold_renyi_ct_core, fold_prove, poly_scale_vec_bounded, sample_stat_flood_138_mask,
        scrub_cyc_vec, scrub_i192_slice, scrub_slice_i128, I192, RenyiBlindTranscript,
    };
    use crate::monomial::{encode_range_int_ct, int_bal_digit, int_bal_quot};
    use crate::ring::{barrett_mu_u128, CycMod, CycPoly};
    use crate::{B_RADIX, K_STAT_BLIND};

    #[inline(never)]
    pub fn ct_sym_mul_negacyclic_bounded_wrapping(
        a: &CycPoly<64>,
        b: &CycPoly<64>,
    ) -> CycPoly<64> {
        a.mul_negacyclic_bounded_wrapping(b)
    }

    #[inline(never)]
    pub fn ct_sym_poly_scale_vec_bounded(
        c: &CycPoly<64>,
        w: &[CycPoly<64>; 2],
    ) -> [CycPoly<64>; 2] {
        poly_scale_vec_bounded(c, w)
    }

    #[inline(never)]
    pub fn ct_sym_encode_range_int(v: i128) -> (CycPoly<64>, u8) {
        encode_range_int_ct::<64>(v)
    }

    #[inline(never)]
    pub fn ct_sym_int_bal_digit(x: i128) -> i128 {
        int_bal_digit(B_RADIX, x)
    }

    #[inline(never)]
    pub fn ct_sym_int_bal_quot(x: i128) -> i128 {
        int_bal_quot(B_RADIX, x)
    }

    #[inline(never)]
    pub fn ct_sym_balanced_decomp_b32_28(x: I192) -> [i128; K_STAT_BLIND] {
        x.balanced_decomp_b32_28()
    }

    #[inline(never)]
    pub fn ct_sym_sample_stat_flood_138_mask(seed: &[u8]) -> [[I192; 64]; 2] {
        sample_stat_flood_138_mask::<64, 2>(seed)
    }

    /// Pre-validated secret-path entry point for `blind_fold_renyi_generic` (`verify_monomials = false`)
    /// taking precomputed public `mu = barrett_mu_u128(q)` so the entire emitted symbol contains
    /// zero forward conditional branches.
    #[inline(never)]
    pub fn ct_sym_blind_fold_renyi_generic(
        a_mat: &[[CycMod<64>; 2]; 1],
        w_payload: &[CycPoly<64>; 2],
        r_mask: &[CycPoly<64>; 2],
        challenge: &CycPoly<64>,
        b_w: u128,
        sigma_renyi: u128,
        q: u64,
        mu: u128,
    ) -> (RenyiBlindTranscript<64, 1, 2, 4>, u8) {
        blind_fold_renyi_ct_core(a_mat, w_payload, r_mask, challenge, b_w, sigma_renyi, q, mu)
    }

    #[inline(never)]
    pub fn ct_sym_fold_prove(
        challenges: &[CycPoly<64>; 2],
        witnesses: &[[CycPoly<64>; 2]; 2],
    ) -> [CycPoly<64>; 2] {
        fold_prove(challenges, witnesses)
    }

    #[inline(never)]
    pub fn ct_sym_scrub_all(
        raw: &mut [i128],
        polys: &mut [CycPoly<64>],
        limbs: &mut [I192],
        q: u64,
    ) -> u128 {
        scrub_slice_i128(raw);
        scrub_cyc_vec(polys);
        scrub_i192_slice(limbs);
        black_box(barrett_mu_u128(q))
    }
}
