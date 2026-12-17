// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! Ajtai / Module-SIS linear commitments, multi-arity `L`-to-1 cyclotomic linear folding,
//! two-fork relaxed witness & Module-SIS collision extraction, and comparative Renyi-2
//! (`k_renyi = 5`, `sigma = 2^24`) vs. statistical-flooding (`k_stat = 28`, `sigma = 2^138`)
//! blind folding, matching `RelaxedExtraction.lean`, `BlindFoldRenyi.lean`, and
//! `ArcheLatCert.lean`.

use crate::challenges::U192;
use crate::monomial::{
    balanced_decomp_b32, balanced_reconstruct_b32, encode_range_int, extract_monomial_range,
};
use crate::ring::{mod_u64_from_i128, mul_mod_u64, sub_mod_u64, CycMod, CycPoly};
use crate::{K_RENYI_BLIND, K_STAT_BLIND};

/// Exact vector `l_inf` norm `max_{j < N} linf_norm(w[j])` matching
/// `ArcheLat.Folding.vecLinfNorm`.
pub fn vec_linf_norm<const D: usize, const N: usize>(w: &[CycPoly<D>; N]) -> u128 {
    let mut max_v = 0u128;
    let mut j = 0;
    while j < N {
        let v = w[j].linf_norm();
        if v > max_v {
            max_v = v;
        }
        j += 1;
    }
    max_v
}

/// Exact vector squared Euclidean norm `sum_{j < N} l2_norm_sq(w[j])` matching
/// `ArcheLat.Folding.vecL2NormSq`.
pub fn vec_l2_norm_sq<const D: usize, const N: usize>(w: &[CycPoly<D>; N]) -> u128 {
    let mut acc = 0u128;
    let mut j = 0;
    while j < N {
        acc = acc
            .checked_add(w[j].l2_norm_sq())
            .expect("vec_l2_norm_sq overflow");
        j += 1;
    }
    acc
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

/// Projects an integer cyclotomic vector `w in R_D^N` modulo `q` into `R_{D, q}^N`
/// matching `ArcheLat.Folding.modVec`.
pub fn mod_vec<const D: usize, const N: usize>(w: &[CycPoly<D>; N], q: u64) -> [CycMod<D>; N] {
    let mut out = [CycMod::<D>::zero(q); N];
    let mut j = 0;
    while j < N {
        out[j] = CycMod::from_cyc_poly(&w[j], q);
        j += 1;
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
    let mut out = [CycMod::<D>::zero(q); KAPPA];
    let mut row = 0;
    while row < KAPPA {
        let mut acc = CycMod::<D>::zero(q);
        let mut col = 0;
        while col < N {
            let prod = a_mat[row][col].mul_negacyclic_mod(&w_mod[col]);
            acc = acc.add_mod(&prod);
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

/// Multi-arity (`L`-to-1, `Symphony`-style) linear folding prover:
/// `w_fold = sum_{l=0}^{L-1} c_l * w_l`, matching `ArcheLat.EndToEnd.foldLinear`.
pub fn fold_prove<const D: usize, const L: usize, const N: usize>(
    challenges: &[CycPoly<D>; L],
    witnesses: &[[CycPoly<D>; N]; L],
) -> [CycPoly<D>; N] {
    let mut acc = [CycPoly::<D>::zero(); N];
    let mut l = 0;
    while l < L {
        let term = poly_scale_vec(&challenges[l], &witnesses[l]);
        acc = vec_add(&acc, &term);
        l += 1;
    }
    acc
}

/// Multi-arity (`L`-to-1) folding verifier:
/// 1. Enforces the exact integer norm bound `vec_linf_norm(w_fold) <= norm_bound`
///    (rejecting any norm-overflowing witness), and
/// 2. Checks the homomorphic Ajtai commitment relation
///    `A * (w_fold mod q) == sum_{l=0}^{L-1} (c_l mod q) * cm_l`,
///    matching `ArcheLat.EndToEnd.ajtaiCommit_foldLinear_hom`.
pub fn fold_verify<const D: usize, const KAPPA: usize, const L: usize, const N: usize>(
    a_mat: &[[CycMod<D>; N]; KAPPA],
    commitments: &[[CycMod<D>; KAPPA]; L],
    challenges: &[CycPoly<D>; L],
    w_fold: &[CycPoly<D>; N],
    norm_bound: u128,
    q: u64,
) -> bool {
    if vec_linf_norm(w_fold) > norm_bound {
        return false;
    }
    let lhs = ajtai_commit_mod(a_mat, w_fold, q);
    let mut rhs = [CycMod::<D>::zero(q); KAPPA];
    let mut l = 0;
    while l < L {
        let cl_mod = CycMod::from_cyc_poly(&challenges[l], q);
        let mut row = 0;
        while row < KAPPA {
            let term = cl_mod.mul_negacyclic_mod(&commitments[l][row]);
            rhs[row] = rhs[row].add_mod(&term);
            row += 1;
        }
        l += 1;
    }
    lhs == rhs
}

/// Two-fork relaxed witness extractor for binary folding (`cm_0 + c_i * cm_1`, `i in {1, 2}`):
/// returns `(c_bar, w0_bar, w1_bar)` with `c_bar = c_1 - c_2`,
/// `w0_bar = c_1 * w_fold2 - c_2 * w_fold1`, and `w1_bar = w_fold1 - w_fold2`,
/// matching `ArcheLat.Folding.cyclotomic_two_fork_relaxed_extraction`.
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

/// Attempts full unrelaxed modular witness extraction `(w0_mod, w1_mod)` in `R_{D, q}^N`
/// by inverting `(c_1 - c_2) mod q` via `CycMod::invert_mod_prime`.
/// Returns `None` iff `c_1 - c_2` is zero or a zero divisor modulo `(q, X^D + 1)`.
pub fn two_fork_extract_unrelaxed_mod<const D: usize, const N: usize>(
    c1: &CycPoly<D>,
    c2: &CycPoly<D>,
    w_fold1: &[CycPoly<D>; N],
    w_fold2: &[CycPoly<D>; N],
    q: u64,
) -> Option<([CycMod<D>; N], [CycMod<D>; N])> {
    let (c_bar, w0_bar, w1_bar) = two_fork_extract(c1, c2, w_fold1, w_fold2);
    let c_bar_mod = CycMod::from_cyc_poly(&c_bar, q);
    let c_inv = c_bar_mod.invert_mod_prime()?;
    let mut w0_mod = [CycMod::<D>::zero(q); N];
    let mut w1_mod = [CycMod::<D>::zero(q); N];
    let mut j = 0;
    while j < N {
        w0_mod[j] = c_inv.mul_negacyclic_mod(&CycMod::from_cyc_poly(&w0_bar[j], q));
        w1_mod[j] = c_inv.mul_negacyclic_mod(&CycMod::from_cyc_poly(&w1_bar[j], q));
        j += 1;
    }
    Some((w0_mod, w1_mod))
}

/// Module-SIS collision extractor: given two distinct short witnesses `w != w_alt` with
/// `vec_linf_norm(w) <= bound_b`, `vec_linf_norm(w_alt) <= bound_b`, `2 * bound_b < q`, and
/// colliding Ajtai commitments, extracts a short non-trivial kernel vector `z = w - w_alt`
/// satisfying `z != 0`, `z mod q != 0`, `A * (z mod q) == 0`, and `vec_linf_norm(z) <= 2 * bound_b`,
/// matching `ArcheLat.Folding.ajtai_collision_yields_short_msis`.
pub fn extract_msis_collision<const D: usize, const KAPPA: usize, const N: usize>(
    a_mat: &[[CycMod<D>; N]; KAPPA],
    w: &[CycPoly<D>; N],
    w_alt: &[CycPoly<D>; N],
    bound_b: u128,
    q: u64,
) -> Option<[CycPoly<D>; N]> {
    if w == w_alt {
        return None;
    }
    if vec_linf_norm(w) > bound_b || vec_linf_norm(w_alt) > bound_b {
        return None;
    }
    if 2 * bound_b >= (q as u128) {
        return None;
    }
    if ajtai_commit_mod(a_mat, w, q) != ajtai_commit_mod(a_mat, w_alt, q) {
        return None;
    }
    let z = vec_sub(w, w_alt);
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

/// Output transcript of a Renyi-2 blind-folding step (`k_renyi = 5` balanced base-32 digit layers).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Renyi2BlindTranscript<const D: usize, const KAPPA: usize, const N: usize> {
    pub blinded_witness: [CycPoly<D>; N],
    pub digit_witnesses: [[CycPoly<D>; N]; K_RENYI_BLIND],
    pub digit_commitments: [[CycMod<D>; KAPPA]; K_RENYI_BLIND],
}

/// Executes and verifies Renyi-2 blind folding (`sigma_renyi = 2^14 * B_w`, `k_renyi = 5`
/// balanced base-32 digits, `|digit| <= 16`) together with bit-free monomial constant-term range
/// verification on every decomposed digit coefficient, matching
/// `ArcheLat.EndToEnd.blinded_monomial_range_soundness`.
pub fn blind_fold_renyi2<const D: usize, const KAPPA: usize, const N: usize>(
    a_mat: &[[CycMod<D>; N]; KAPPA],
    w_payload: &[CycPoly<D>; N],
    r_mask: &[CycPoly<D>; N],
    b_w: u128,
    verify_monomials: bool,
    q: u64,
) -> Option<Renyi2BlindTranscript<D, KAPPA, N>> {
    if D < 32 {
        return None;
    }
    let sigma_renyi = (1u128 << 14)
        .checked_mul(b_w)
        .expect("sigma_renyi overflow");
    if vec_linf_norm(w_payload) > b_w || vec_linf_norm(r_mask) > sigma_renyi {
        return None;
    }

    let w_blind = vec_add(w_payload, r_mask);
    let mut digit_witnesses = [[CycPoly::<D>::zero(); N]; K_RENYI_BLIND];

    let mut j = 0;
    while j < N {
        let decomp = balanced_decomp_b32::<D, K_RENYI_BLIND>(&w_blind[j])?;
        let recon = balanced_reconstruct_b32::<D, K_RENYI_BLIND>(&decomp)?;
        if recon != w_blind[j] {
            return None;
        }
        let mut m = 0;
        while m < K_RENYI_BLIND {
            if verify_monomials {
                let mut i = 0;
                while i < D {
                    let v = decomp[m].coeffs[i];
                    let mon = encode_range_int::<D>(v)?;
                    let extracted = extract_monomial_range::<D>(&mon)?;
                    if extracted != v {
                        return None;
                    }
                    i += 1;
                }
            }
            digit_witnesses[m][j] = decomp[m];
            m += 1;
        }
        j += 1;
    }

    let mut digit_commitments = [[CycMod::<D>::zero(q); KAPPA]; K_RENYI_BLIND];
    let mut m = 0;
    while m < K_RENYI_BLIND {
        digit_commitments[m] = ajtai_commit_mod(a_mat, &digit_witnesses[m], q);
        m += 1;
    }

    Some(Renyi2BlindTranscript {
        blinded_witness: w_blind,
        digit_witnesses,
        digit_commitments,
    })
}

/// Signed 192-bit integer (`(-1)^neg * mag`) used to execute real 139-bit statistical-flooding
/// masks (`sigma_stat = 2^128 * B_w = 2^138`) without floating point or truncation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct I192 {
    pub neg: bool,
    pub mag: U192,
}

impl I192 {
    pub const ZERO: Self = Self {
        neg: false,
        mag: U192::ZERO,
    };

    #[inline]
    pub const fn from_i128(x: i128) -> Self {
        if x == 0 {
            Self::ZERO
        } else {
            Self {
                neg: x < 0,
                mag: U192::from_u128(x.unsigned_abs()),
            }
        }
    }

    pub const fn add(self, rhs: Self) -> Self {
        if self.mag.limbs[0] == 0 && self.mag.limbs[1] == 0 && self.mag.limbs[2] == 0 {
            return rhs;
        }
        if rhs.mag.limbs[0] == 0 && rhs.mag.limbs[1] == 0 && rhs.mag.limbs[2] == 0 {
            return self;
        }
        if self.neg == rhs.neg {
            Self {
                neg: self.neg,
                mag: self.mag.add(rhs.mag),
            }
        } else if self.mag.lt(&rhs.mag) {
            Self {
                neg: rhs.neg,
                mag: rhs.mag.sub(self.mag),
            }
        } else {
            let diff = self.mag.sub(rhs.mag);
            let is_zero = diff.limbs[0] == 0 && diff.limbs[1] == 0 && diff.limbs[2] == 0;
            Self {
                neg: if is_zero { false } else { self.neg },
                mag: diff,
            }
        }
    }

    /// Exact balanced base-32 decomposition into `K_STAT_BLIND = 28` digits in `[-16, 16]`
    /// matching `ArcheLat.RangeProof.scalarBalDecomp` over 192-bit signed integers.
    pub const fn balanced_decomp_b32_28(self) -> [i128; K_STAT_BLIND] {
        let mut out = [0i128; K_STAT_BLIND];
        let mut cur_mag = self.mag;
        let mut cur_neg = self.neg;
        let mut m = 0;
        while m < K_STAT_BLIND {
            let (q, rem) = cur_mag.div_rem_u64(32);
            let (nat_d, next_mag) = if 2 * rem <= 32 {
                (rem as i128, q)
            } else {
                ((rem as i128) - 32, q.add(U192::ONE))
            };
            let next_zero =
                next_mag.limbs[0] == 0 && next_mag.limbs[1] == 0 && next_mag.limbs[2] == 0;
            out[m] = if cur_neg && nat_d != 0 { -nat_d } else { nat_d };
            cur_mag = next_mag;
            if next_zero {
                cur_neg = false;
            }
            m += 1;
        }
        out
    }

    /// Reconstructs an `I192` from `28` balanced base-32 digits via Horner evaluation.
    pub const fn reconstruct_b32_28(digits: &[i128; K_STAT_BLIND]) -> Self {
        let mut acc = Self::ZERO;
        let mut m = K_STAT_BLIND;
        while m > 0 {
            m -= 1;
            let scaled_mag = acc.mag.mul_u64(32);
            let scaled_zero =
                scaled_mag.limbs[0] == 0 && scaled_mag.limbs[1] == 0 && scaled_mag.limbs[2] == 0;
            let scaled = Self {
                neg: if scaled_zero { false } else { acc.neg },
                mag: scaled_mag,
            };
            acc = scaled.add(Self::from_i128(digits[m]));
        }
        acc
    }

    /// Modular reduction modulo `q` into `[0, q)`.
    pub const fn rem_mod_u64(self, q: u64) -> u64 {
        let (_, r) = self.mag.div_rem_u64(q);
        if !self.neg || r == 0 {
            r
        } else {
            sub_mod_u64(0, r, q)
        }
    }
}

/// Output transcript of a 128-bit statistical-flooding blind-folding step (`k_stat = 28` layers).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StatBlindTranscript<const D: usize, const KAPPA: usize, const N: usize> {
    pub digit_witnesses: [[CycPoly<D>; N]; K_STAT_BLIND],
    pub digit_commitments: [[CycMod<D>; KAPPA]; K_STAT_BLIND],
}

/// Executes the `k_stat = 28` statistical-flooding blind-folding baseline (`sigma_stat >= 2^138`,
/// 28 balanced base-32 digit vectors, 28 Ajtai commitment evaluations, plus monomial checks),
/// matching `ArcheLat.Folding.stat_distance_blinding_depth_blowup`.
pub fn blind_fold_stat_baseline<const D: usize, const KAPPA: usize, const N: usize>(
    a_mat: &[[CycMod<D>; N]; KAPPA],
    w_payload: &[CycPoly<D>; N],
    r_stat_mask: &[[I192; D]; N],
    verify_monomials: bool,
    q: u64,
) -> Option<StatBlindTranscript<D, KAPPA, N>> {
    if D < 32 {
        return None;
    }
    let mut digit_witnesses = [[CycPoly::<D>::zero(); N]; K_STAT_BLIND];

    let mut j = 0;
    while j < N {
        let mut i = 0;
        while i < D {
            let blinded = I192::from_i128(w_payload[j].coeffs[i]).add(r_stat_mask[j][i]);
            let sc = blinded.balanced_decomp_b32_28();
            if I192::reconstruct_b32_28(&sc) != blinded {
                return None;
            }
            let mut m = 0;
            while m < K_STAT_BLIND {
                if sc[m].unsigned_abs() > 16 {
                    return None;
                }
                if verify_monomials {
                    let mon = encode_range_int::<D>(sc[m])?;
                    let extracted = extract_monomial_range::<D>(&mon)?;
                    if extracted != sc[m] {
                        return None;
                    }
                }
                digit_witnesses[m][j].coeffs[i] = sc[m];
                m += 1;
            }
            i += 1;
        }
        j += 1;
    }

    let mut digit_commitments = [[CycMod::<D>::zero(q); KAPPA]; K_STAT_BLIND];
    let mut m = 0;
    while m < K_STAT_BLIND {
        digit_commitments[m] = ajtai_commit_mod(a_mat, &digit_witnesses[m], q);
        m += 1;
    }

    // Cross-check linear homomorphic reconstruction in R_{D, q}^KAPPA:
    // sum_{m=0}^{27} 32^m * cm_m == A * (w_blind mod q).
    let mut w_blind_mod = [CycMod::<D>::zero(q); N];
    let mut j2 = 0;
    while j2 < N {
        let mut i2 = 0;
        while i2 < D {
            let blinded = I192::from_i128(w_payload[j2].coeffs[i2]).add(r_stat_mask[j2][i2]);
            w_blind_mod[j2].coeffs[i2] = blinded.rem_mod_u64(q);
            i2 += 1;
        }
        j2 += 1;
    }
    let direct_cm = ajtai_commit_mod_vec(a_mat, &w_blind_mod, q);

    let mut recon_cm = [CycMod::<D>::zero(q); KAPPA];
    let mut radix_pow = 1u64;
    let mut m2 = 0;
    while m2 < K_STAT_BLIND {
        let mut row = 0;
        while row < KAPPA {
            let scaled = digit_commitments[m2][row].scale_mod(radix_pow);
            recon_cm[row] = recon_cm[row].add_mod(&scaled);
            row += 1;
        }
        radix_pow = mul_mod_u64(radix_pow, mod_u64_from_i128(32, q), q);
        m2 += 1;
    }
    if recon_cm != direct_cm {
        return None;
    }

    Some(StatBlindTranscript {
        digit_witnesses,
        digit_commitments,
    })
}
