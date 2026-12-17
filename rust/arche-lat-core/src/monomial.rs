// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! Bit-free algebraic monomial-set range proofs (`M_D^+- = {0} U {+- X^k}`) and exact balanced
//! base-`b` decomposition/reconstruction, matching `ArcheLat/RangeProof/MonomialTable.lean`
//! bit-for-bit.

use crate::ring::CycPoly;
use crate::B_RADIX;

/// Structural membership test in `M_D^+- = {0} U {+- X^k : 0 <= k < D}`,
/// matching `ArcheLat.RangeProof.isSignedMonomial`.
pub const fn is_signed_monomial<const D: usize>(a: &CycPoly<D>) -> bool {
    let mut nonzero_count = 0usize;
    let mut i = 0;
    while i < D {
        let abs_v = a.coeffs[i].unsigned_abs();
        if abs_v > 1 {
            return false;
        }
        if abs_v == 1 {
            nonzero_count += 1;
            if nonzero_count > 1 {
                return false;
            }
        }
        i += 1;
    }
    true
}

/// Bit-free quadratic ring characterization of `M_D^+-`:
/// checks `constCoeff(a * conj(a)) <= 1` and `l2NormSq(a) <= 1`, matching
/// `ArcheLat.RangeProof.monomial_iff_l2Sq_le_one` and `monomial_iff_constCoeff_conj_le_one`.
pub fn verify_monomial_quadratic<const D: usize>(a: &CycPoly<D>) -> bool {
    let conj = a.conj_negacyclic();
    let ct = a.mul_negacyclic(&conj).const_coeff();
    ct >= 0 && ct <= 1 && a.l2_norm_sq() <= 1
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

/// Encodes a signed integer `v` with `|v| < D` into `M_D^+-`:
/// `0 -> 0`, `+k -> +X^k`, `-k -> -X^k`, matching `ArcheLat.RangeProof.encodeRangeInt`.
/// Returns `None` if `|v| >= D`.
pub const fn encode_range_int<const D: usize>(v: i128) -> Option<CycPoly<D>> {
    let mag = v.unsigned_abs();
    if mag >= (D as u128) {
        return None;
    }
    if v == 0 {
        return Some(CycPoly::zero());
    }
    let idx = mag as usize;
    Some(CycPoly::signed_monomial(v < 0, idx))
}

/// Verifies that `u` satisfies the bit-free quadratic monomial check `l2^2(u) <= 1` and extracts
/// the integer `v = ct(u * psi) in (-D, D)`, matching
/// `ArcheLat.RangeProof.monomial_table_extract_exact`.
/// Rejects (`None`) any non-monomial witness with `l2^2(u) > 1`.
pub fn extract_monomial_range<const D: usize>(u: &CycPoly<D>) -> Option<i128> {
    if !verify_monomial_quadratic(u) {
        return None;
    }
    let psi = dual_table_poly::<D>();
    Some(u.mul_negacyclic(&psi).const_coeff())
}

/// Exact maximum `l_inf` norm representable by `k` balanced base-`b` digits in `[-b/2, b/2]`:
/// `M(b, k) = (b / 2) * sum_{j=0}^{k-1} b^j`, matching `ArcheLat.RangeProof.balancedCapacity`.
pub const fn balanced_capacity(b: u128, k: usize) -> u128 {
    let half = b / 2;
    let mut sum_pows = 0u128;
    let mut p = 1u128;
    let mut j = 0;
    while j < k {
        sum_pows = sum_pows
            .checked_add(p)
            .expect("balanced_capacity sum overflow");
        if j + 1 < k {
            p = p.checked_mul(b).expect("balanced_capacity power overflow");
        }
        j += 1;
    }
    half.checked_mul(sum_pows)
        .expect("balanced_capacity product overflow")
}

/// Single-step balanced base-`b` digit on `n >= 0`, matching `ArcheLat.RangeProof.natBalDigit`.
#[inline]
pub const fn nat_bal_digit(b: u128, n: u128) -> i128 {
    let rem = n % b;
    if 2 * rem <= b {
        rem as i128
    } else {
        (rem as i128) - (b as i128)
    }
}

/// Single-step balanced base-`b` quotient on `n >= 0`, matching `ArcheLat.RangeProof.natBalQuot`.
#[inline]
pub const fn nat_bal_quot(b: u128, n: u128) -> u128 {
    let rem = n % b;
    if 2 * rem <= b {
        n / b
    } else {
        (n / b) + 1
    }
}

/// Sign-symmetric single-step balanced base-`b` digit on `Z`, matching
/// `ArcheLat.RangeProof.intBalDigit`.
#[inline]
pub const fn int_bal_digit(b: u128, x: i128) -> i128 {
    let d = nat_bal_digit(b, x.unsigned_abs());
    if x >= 0 {
        d
    } else {
        -d
    }
}

/// Sign-symmetric single-step balanced base-`b` quotient on `Z`, matching
/// `ArcheLat.RangeProof.intBalQuot`.
#[inline]
pub const fn int_bal_quot(b: u128, x: i128) -> i128 {
    let q = nat_bal_quot(b, x.unsigned_abs()) as i128;
    if x >= 0 {
        q
    } else {
        -q
    }
}

/// Exact `K`-digit scalar balanced base-`b` decomposition matching
/// `ArcheLat.RangeProof.scalarBalDecomp`.
pub const fn scalar_bal_decomp<const K: usize>(b: u128, x: i128) -> [i128; K] {
    assert!(b >= 2, "radix b must be >= 2");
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

/// Coefficient-wise `K`-digit balanced base-`b` decomposition of `w : CycPoly<D>`.
/// Rejects (`None`) any witness whose `l_inf` norm exceeds `balanced_capacity(b, K)`.
pub fn balanced_decomp_poly<const D: usize, const K: usize>(
    b: u128,
    w: &CycPoly<D>,
) -> Option<[CycPoly<D>; K]> {
    assert!(b >= 2, "radix b must be >= 2");
    let cap = balanced_capacity(b, K);
    if w.linf_norm() > cap {
        return None;
    }
    let mut digits = [CycPoly::<D>::zero(); K];
    let mut i = 0;
    while i < D {
        let sc = scalar_bal_decomp::<K>(b, w.coeffs[i]);
        let mut m = 0;
        while m < K {
            digits[m].coeffs[i] = sc[m];
            m += 1;
        }
        i += 1;
    }
    Some(digits)
}

/// Verifies every digit has `linf_norm <= b / 2` and reconstructs `sum_{m=0}^{K-1} b^m * digits[m]`.
pub fn balanced_reconstruct_poly<const D: usize, const K: usize>(
    b: u128,
    digits: &[CycPoly<D>; K],
) -> Option<CycPoly<D>> {
    assert!(b >= 2, "radix b must be >= 2");
    let half = b / 2;
    let mut acc = CycPoly::<D>::zero();
    let mut scale = 1i128;
    let mut m = 0;
    while m < K {
        if digits[m].linf_norm() > half {
            return None;
        }
        let term = digits[m].scale_int(scale);
        acc = acc.add(&term);
        if m + 1 < K {
            scale = scale
                .checked_mul(b as i128)
                .expect("balanced_reconstruct_poly radix overflow");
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
