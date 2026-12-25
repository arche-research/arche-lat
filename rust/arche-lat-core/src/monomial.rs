// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! Bit-free algebraic monomial-set range proofs (`M_D^+- = {0} U {+- X^k}`) and exact balanced
//! base-`b` decomposition/reconstruction, matching `ArcheLat/RangeProof/MonomialTable.lean`
//! bit-for-bit with secret-independent memory access, `core::hint::black_box` value barriers,
//! and branchless power-of-two radix extraction.

use core::hint::black_box;

use crate::ring::{ct_abs_i128, CycPoly};
use crate::B_RADIX;

/// Structural membership test in `M_D^+- = {0} U {+- X^k : 0 <= k < D}`,
/// matching `ArcheLat.RangeProof.isSignedMonomial` without early-return secret branches.
pub fn is_signed_monomial<const D: usize>(a: &CycPoly<D>) -> bool {
    let mut nonzero_count = 0usize;
    let mut any_gt_one = 0u8;
    let mut i = 0;
    while i < D {
        let abs_v = ct_abs_i128(a.coeffs[i]);
        any_gt_one |= black_box((abs_v > 1) as u8);
        nonzero_count = nonzero_count.wrapping_add(black_box((abs_v == 1) as usize));
        i += 1;
    }
    (black_box(any_gt_one == 0) as u8 & black_box(nonzero_count <= 1) as u8) != 0
}

/// Bit-free quadratic ring characterization of `M_D^+-`:
/// checks `||a||_inf <= 1`, `constCoeff(a * conj(a)) <= 1`, and `l2NormSq(a) <= 1`, matching
/// `ArcheLat.RangeProof.monomial_iff_l2Sq_le_one` and `monomial_iff_constCoeff_conj_le_one`.
/// Total and non-panicking on arbitrary untrusted inputs (including `1i128 << 64` and `i128::MIN`).
pub fn verify_monomial_quadratic<const D: usize>(a: &CycPoly<D>) -> bool {
    if a.linf_norm() > 1 {
        return false;
    }
    let Some(conj) = a.conj_negacyclic_checked() else {
        return false;
    };
    let Some(prod) = a.mul_negacyclic_checked(&conj) else {
        return false;
    };
    let ct = prod.const_coeff();
    let Some(l2_sq) = a.l2_norm_sq_checked() else {
        return false;
    };
    ct >= 0 && ct <= 1 && l2_sq <= 1
}

/// Table polynomial `T(X) = sum_{k=0}^{D-1} k * X^k` matching `ArcheLat.RangeProof.tablePoly`.
pub const fn table_poly<const D: usize>() -> CycPoly<D> {
    let mut coeffs = [0i128; D];
    let mut k = 0;
    while k < D {
        coeffs[k] = k as i128;
        k += 1;
    }
    CycPoly { coeffs }
}

/// Negacyclic dual table polynomial `psi(X) = conj(T(X))` matching
/// `ArcheLat.RangeProof.dualTablePoly`.
pub fn dual_table_poly<const D: usize>() -> CycPoly<D> {
    table_poly::<D>().conj_negacyclic()
}

/// Constant-time signed integer encoding `(-D, D) -> M_D^+-` (`0 -> 0`, `+k -> +X^k`, `-k -> -X^k`),
/// writing all `D` slots sequentially via `black_box`-shielded masks and returning `(poly, ok_u8)`
/// with zero conditional branches.
#[inline]
pub fn encode_range_int_ct<const D: usize>(v: i128) -> (CycPoly<D>, u8) {
    let mag = ct_abs_i128(v);
    let in_range = black_box((mag < (D as u128)) as u8);
    let is_nz = black_box((mag != 0) as i128);
    let neg_bit = black_box(((v >> 127) & 1) as i128);
    let sign = 1i128.wrapping_sub(2i128.wrapping_mul(neg_bit));
    let mut coeffs = [0i128; D];
    let mut k = 0;
    while k < D {
        let eq_k = black_box(((k as u128) == mag) as i128);
        let hit = 0i128.wrapping_sub(eq_k & is_nz);
        coeffs[k] = sign & hit;
        k += 1;
    }
    (CycPoly { coeffs }, in_range)
}

/// Encodes a signed integer `v` with `|v| < D` into `M_D^+-`:
/// `0 -> 0`, `+k -> +X^k`, `-k -> -X^k`, matching `ArcheLat.RangeProof.encodeRangeInt`.
/// Writes every slot `0..D` sequentially with `black_box`-shielded arithmetic masks and selects
/// `[None, Some(poly)]` via masked index `(in_range & 1)` (zero forward conditional branches).
pub fn encode_range_int<const D: usize>(v: i128) -> Option<CycPoly<D>> {
    let (poly, in_range) = encode_range_int_ct::<D>(v);
    let choices = [None, Some(poly)];
    choices[(in_range & 1) as usize]
}

/// Verifies that `u` satisfies the bit-free quadratic monomial check `l2^2(u) <= 1` and extracts
/// the integer `v = ct(u * psi) in (-D, D)`, matching
/// `ArcheLat.RangeProof.monomial_table_extract_exact`.
/// Rejects (`None`) any non-monomial witness with `l2^2(u) > 1` without panicking.
pub fn extract_monomial_range<const D: usize>(u: &CycPoly<D>) -> Option<i128> {
    if !verify_monomial_quadratic(u) {
        return None;
    }
    let psi = dual_table_poly::<D>();
    u.mul_negacyclic_checked(&psi).map(|p| p.const_coeff())
}

/// Total, non-panicking exact maximum `l_inf` norm representable by `k` balanced base-`b` digits
/// in `[-b/2, b/2]`: `M(b, k) = (b / 2) * sum_{j=0}^{k-1} b^j`. Returns `None` if `b < 2` or on
/// `u128` overflow.
pub const fn balanced_capacity_checked(b: u128, k: usize) -> Option<u128> {
    if b < 2 {
        return None;
    }
    let half = b >> 1;
    let mut sum_pows = 0u128;
    let mut p = 1u128;
    let mut j = 0;
    while j < k {
        let Some(next_sum) = sum_pows.checked_add(p) else {
            return None;
        };
        sum_pows = next_sum;
        if j + 1 < k {
            let Some(next_p) = p.checked_mul(b) else {
                return None;
            };
            p = next_p;
        }
        j += 1;
    }
    half.checked_mul(sum_pows)
}

/// Exact maximum `l_inf` norm representable by `k` balanced base-`b` digits in `[-b/2, b/2]`:
/// `M(b, k) = (b / 2) * sum_{j=0}^{k-1} b^j`, matching `ArcheLat.RangeProof.balancedCapacity`.
pub const fn balanced_capacity(b: u128, k: usize) -> u128 {
    balanced_capacity_checked(b, k).expect("balanced_capacity invalid radix or overflow")
}

/// Single-step balanced power-of-two base-`b` (`b = 2^s >= 2`, e.g., `b in {16, 32}`) digit on
/// `n >= 0`, matching `ArcheLat.RangeProof.natBalDigit` via division-free bitmasks and
/// `black_box`-guarded wrap selection (zero conditional branches, zero hardware division).
#[inline]
pub fn nat_bal_digit(b: u128, n: u128) -> i128 {
    let rem = n & b.wrapping_sub(1);
    let gt = black_box(((rem << 1) > b) as i128);
    let wrap_mask = 0i128.wrapping_sub(gt);
    (rem as i128).wrapping_sub((b as i128) & wrap_mask)
}

/// Single-step balanced power-of-two base-`b` (`b = 2^s >= 2`, e.g., `b in {16, 32}`) quotient on
/// `n >= 0`, matching `ArcheLat.RangeProof.natBalQuot` via division-free bit-shifts and
/// `black_box`-guarded carry addition (zero conditional branches, zero hardware division).
#[inline]
pub fn nat_bal_quot(b: u128, n: u128) -> u128 {
    let shift = b.trailing_zeros();
    let q0 = n.wrapping_shr(shift);
    let rem = n & b.wrapping_sub(1);
    let carry = black_box(((rem << 1) > b) as u128);
    q0.wrapping_add(carry)
}

/// Sign-symmetric single-step balanced power-of-two base-`b` (`b = 2^s >= 2`) digit on `Z`,
/// matching `ArcheLat.RangeProof.intBalDigit` via branchless `black_box`-shielded sign application.
#[inline]
pub fn int_bal_digit(b: u128, x: i128) -> i128 {
    let d = nat_bal_digit(b, ct_abs_i128(x));
    let neg_mask = black_box(x >> 127);
    (d ^ neg_mask).wrapping_sub(neg_mask)
}

/// Sign-symmetric single-step balanced power-of-two base-`b` (`b = 2^s >= 2`) quotient on `Z`,
/// matching `ArcheLat.RangeProof.intBalQuot` via branchless `black_box`-shielded sign application.
#[inline]
pub fn int_bal_quot(b: u128, x: i128) -> i128 {
    let q = nat_bal_quot(b, ct_abs_i128(x)) as i128;
    let neg_mask = black_box(x >> 127);
    (q ^ neg_mask).wrapping_sub(neg_mask)
}

/// Exact `K`-digit scalar balanced power-of-two base-`b` decomposition matching
/// `ArcheLat.RangeProof.scalarBalDecomp`.
pub fn scalar_bal_decomp<const K: usize>(b: u128, x: i128) -> [i128; K] {
    assert!(
        b >= 2 && b.is_power_of_two(),
        "radix b must be a power of two >= 2"
    );
    let mut out = [0i128; K];
    let mut cur = x;
    let mut j = 0;
    while j < K {
        out[j] = int_bal_digit(b, cur);
        cur = int_bal_quot(b, cur);
        j += 1;
    }
    out
}

/// Constant-time `K`-digit balanced power-of-two base-`b` (`b = 2^s >= 2`) decomposition of
/// `w : CycPoly<D>` without secret-dependent early returns. Returns `(digits, ok_mask)` where
/// `ok_mask == 1` iff every coefficient fits within `M(b, K)` (residual `K`-step quotient is `0`).
#[inline]
pub fn balanced_decomp_poly_ct<const D: usize, const K: usize>(
    b: u128,
    w: &CycPoly<D>,
) -> ([CycPoly<D>; K], u8) {
    let mut digits = [CycPoly::<D>::zero(); K];
    let mut any_rem_quot = 0i128;
    let mut i = 0;
    while i < D {
        let mut cur = w.coeffs[i];
        let mut m = 0;
        while m < K {
            digits[m].coeffs[i] = int_bal_digit(b, cur);
            cur = int_bal_quot(b, cur);
            m += 1;
        }
        any_rem_quot |= cur;
        i += 1;
    }
    let nz = ((any_rem_quot | any_rem_quot.wrapping_neg()) >> 127) & 1;
    let ok = black_box((1i128 - nz) as u8);
    (digits, ok)
}

/// Constant-time `K`-digit balanced base-32 (`b = 32`, digits in `[-16, 16]`) decomposition of
/// `w : CycPoly<D>` without secret-dependent early returns.
#[inline]
pub fn balanced_decomp_b32_ct<const D: usize, const K: usize>(
    w: &CycPoly<D>,
) -> ([CycPoly<D>; K], u8) {
    balanced_decomp_poly_ct::<D, K>(B_RADIX, w)
}

/// Coefficient-wise `K`-digit balanced power-of-two base-`b` decomposition of `w : CycPoly<D>`.
/// Rejects (`None`) any witness whose `l_inf` norm exceeds `balanced_capacity_checked(b, K)` or
/// any invalid non-power-of-two radix `b < 2` without panicking and without secret early returns.
pub fn balanced_decomp_poly<const D: usize, const K: usize>(
    b: u128,
    w: &CycPoly<D>,
) -> Option<[CycPoly<D>; K]> {
    if b < 2 || !b.is_power_of_two() {
        return None;
    }
    let _cap = balanced_capacity_checked(b, K)?;
    let (digits, ok) = balanced_decomp_poly_ct::<D, K>(b, w);
    let choices = [None, Some(digits)];
    choices[(ok & 1) as usize]
}

/// Total, non-panicking verifier/reconstructor: checks `b >= 2`, verifies every digit has
/// `linf_norm <= b / 2`, and reconstructs `sum_{m=0}^{K-1} b^m * digits[m]` using checked `i128`
/// arithmetic (returning `None` on any range violation or overflow).
pub fn balanced_reconstruct_poly<const D: usize, const K: usize>(
    b: u128,
    digits: &[CycPoly<D>; K],
) -> Option<CycPoly<D>> {
    if b < 2 || b > (i128::MAX as u128) {
        return None;
    }
    let b_i128 = b as i128;
    let half = b >> 1;
    let mut acc = CycPoly::<D>::zero();
    let mut scale = 1i128;
    let mut m = 0;
    while m < K {
        if digits[m].linf_norm() > half {
            return None;
        }
        let term = digits[m].scale_int_checked(scale)?;
        acc = acc.add_checked(&term)?;
        if m + 1 < K {
            scale = scale.checked_mul(b_i128)?;
        }
        m += 1;
    }
    Some(acc)
}

/// Specialized balanced base-32 (`b = 32`, digits in `[-16, 16]`) decomposition matching
/// `ArcheLat/Folding/BlindFoldRenyi.lean` and `ArcheLat/EndToEnd/ArcheLatCert.lean`.
#[inline]
pub fn balanced_decomp_b32<const D: usize, const K: usize>(
    w: &CycPoly<D>,
) -> Option<[CycPoly<D>; K]> {
    balanced_decomp_poly::<D, K>(B_RADIX, w)
}

/// Specialized balanced base-32 (`b = 32`, digits in `[-16, 16]`) reconstruction.
#[inline]
pub fn balanced_reconstruct_b32<const D: usize, const K: usize>(
    digits: &[CycPoly<D>; K],
) -> Option<CycPoly<D>> {
    balanced_reconstruct_poly::<D, K>(B_RADIX, digits)
}
