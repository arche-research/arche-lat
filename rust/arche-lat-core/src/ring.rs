// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! Exact negacyclic cyclotomic polynomial arithmetic over `Z[X]/(X^D + 1)` (`CycPoly<D>`) and
//! `(Z/qZ)[X]/(X^D + 1)` (`CycMod<D>`), matching `ArcheLat/Ring/Negacyclic.lean` and
//! `ArcheLat/Obstructions/SplittingZeroDivisor.lean` bit-for-bit.
//!
//! Secret-witness hot paths (`signed_monomial`, `mul_negacyclic_bounded_wrapping`, `add_wrapping`,
//! `sub_wrapping`, `linf_norm`, `CycMod::from_cyc_poly`, `CycMod::add_mod`, `CycMod::sub_mod`, and
//! `CycMod::mul_negacyclic_mod` for all moduli `2 <= q <= 2^62`) execute with secret-independent
//! memory access patterns, fixed loop trip counts, zero hardware integer division (`udiv`/`sdiv`),
//! zero software 128-bit division helpers (`__udivti3`/`__umodti3`), and branchless arithmetic
//! borrow masking hardened with `core::hint::black_box` barriers.

use core::hint::black_box;

use crate::{KOALABEAR_BARRETT_MU, KOALABEAR_COLLISION_ZETA64, KOALABEAR_P};

/// Branchless two's-complement absolute value `|x|` on `i128` (exact even at `i128::MIN`)
/// guarded by `core::hint::black_box`.
#[inline(always)]
pub(crate) fn ct_abs_i128(x: i128) -> u128 {
    let sign = black_box(x >> 127);
    ((x ^ sign).wrapping_sub(sign)) as u128
}

/// Fast internal unchecked conditional subtraction `r - q` if `r >= q` else `r` for already
/// range-certified `2 <= q <= 2^62` and `r < 2 * q`.
#[inline(always)]
pub(crate) fn ct_sub_q_u64_unchecked(r: u64, q: u64) -> u64 {
    let diff = r.wrapping_sub(q);
    let borrow_mask = black_box(((diff as i64) >> 63) as u64);
    diff.wrapping_add(q & borrow_mask)
}

/// Branchless runtime conditional subtraction `r - q` if `r >= q` else `r`, valid whenever
/// `r < 2 * q` and `2 <= q <= 2^62` (`r < 2^63`). Uses the two's-complement sign bit of `r - q`
/// shielded by `black_box` so LLVM emits pure `subs` + `asr` + `and` + `add` with zero secret
/// branches after public domain validation.
#[inline]
pub fn ct_sub_q_u64(r: u64, q: u64) -> u64 {
    assert!(
        q >= 2 && q <= (1u64 << 62) && r < (q << 1),
        "ct_sub_q_u64 requires 2 <= q <= 2^62 and r < 2 * q"
    );
    ct_sub_q_u64_unchecked(r, q)
}

/// Fast internal unchecked modular addition `(a + b) mod q` for canonical `a, b < q <= 2^62`.
#[inline(always)]
pub(crate) fn ct_add_mod_u64_unchecked(a: u64, b: u64, q: u64) -> u64 {
    ct_sub_q_u64_unchecked(a.wrapping_add(b), q)
}

/// Branchless runtime modular addition `(a + b) mod q` for `a, b < q <= 2^62` (`2 <= q <= 2^62`).
#[inline]
pub fn ct_add_mod_u64(a: u64, b: u64, q: u64) -> u64 {
    assert!(
        q >= 2 && q <= (1u64 << 62) && a < q && b < q,
        "ct_add_mod_u64 requires 2 <= q <= 2^62 and a, b < q"
    );
    ct_add_mod_u64_unchecked(a, b, q)
}

/// Fast internal unchecked modular subtraction `(a - b) mod q` for canonical `a, b < q <= 2^62`.
#[inline(always)]
pub(crate) fn ct_sub_mod_u64_unchecked(a: u64, b: u64, q: u64) -> u64 {
    let diff = a.wrapping_sub(b);
    let borrow_mask = black_box(((diff as i64) >> 63) as u64);
    diff.wrapping_add(q & borrow_mask)
}

/// Branchless runtime modular subtraction `(a - b) mod q` for `a, b < q <= 2^62` (`2 <= q <= 2^62`).
#[inline]
pub fn ct_sub_mod_u64(a: u64, b: u64, q: u64) -> u64 {
    assert!(
        q >= 2 && q <= (1u64 << 62) && a < q && b < q,
        "ct_sub_mod_u64 requires 2 <= q <= 2^62 and a, b < q"
    );
    ct_sub_mod_u64_unchecked(a, b, q)
}

/// Exact high 128 bits `floor((a * b) / 2^128)` of a `128 x 128 -> 256`-bit unsigned product,
/// lowered directly to four `64 x 64 -> 128` hardware multiplies (`mul` + `umulh`) with zero
/// branches and zero compiler-rt calls.
#[inline]
pub const fn mul_u128_hi(a: u128, b: u128) -> u128 {
    let a_lo = (a as u64) as u128;
    let a_hi = (a >> 64) as u128;
    let b_lo = (b as u64) as u128;
    let b_hi = (b >> 64) as u128;

    let p0 = a_lo * b_lo;
    let p1 = a_lo * b_hi;
    let p2 = a_hi * b_lo;
    let p3 = a_hi * b_hi;

    let mid = (p0 >> 64) + (p1 as u64 as u128) + (p2 as u64 as u128);
    p3 + (p1 >> 64) + (p2 >> 64) + (mid >> 64)
}

/// Precomputes the exact 128-bit Barrett multiplier `mu = floor(2^128 / q)` for `2 <= q <= 2^62`
/// via fixed-128-step branchless 64-bit shift-subtract reduction of `(2^128 - q) / q + 1`
/// (emitting zero hardware `udiv` and zero software `__udivti3` instructions).
#[inline]
pub const fn barrett_mu_u128(q: u64) -> u128 {
    assert!(
        q >= 2 && q <= (1u64 << 62),
        "barrett_mu_u128 requires 2 <= q <= 2^62"
    );
    let n = (u128::MAX - (q as u128)).wrapping_add(1);
    let mut rem = 0u64;
    let mut quot = 0u128;
    let mut bit = 128usize;
    while bit > 0 {
        bit -= 1;
        let in_bit = ((n >> bit) as u64) & 1;
        rem = (rem << 1) | in_bit;
        let diff = rem.wrapping_sub(q);
        let no_borrow = ((!(diff >> 63)) & 1) as u128;
        let borrow_mask = ((diff as i64) >> 63) as u64;
        rem = diff.wrapping_add(q & borrow_mask);
        quot |= no_borrow << bit;
    }
    quot.wrapping_add(1)
}

/// Exact 256-bit predicate `mu == floor(2^128 / q)` (`2^128 - q < mu * q <= 2^128`) for
/// `2 <= q <= 2^62`, handling both non-powers-of-two (`hi == 0`) and powers-of-two (`hi == 1, lo == 0`).
#[inline]
const fn is_valid_barrett_mu_u128(q: u64, mu: u128) -> bool {
    let hi = mul_u128_hi(mu, q as u128);
    let lo = mu.wrapping_mul(q as u128);
    (hi == 1 && lo == 0) || (hi == 0 && lo != 0 && 0u128.wrapping_sub(lo) < (q as u128))
}

/// `const fn` 128-bit Barrett reduction for public/compile-time modular arithmetic (zero `udiv`).
#[inline(always)]
pub(crate) const fn barrett_reduce_u128_with_mu_const(x: u128, q: u64, mu: u128) -> u64 {
    let q_hat = mul_u128_hi(x, mu);
    let r = (x as u64).wrapping_sub((q_hat as u64).wrapping_mul(q));
    let diff = r.wrapping_sub(q);
    let borrow_mask = ((diff as i64) >> 63) as u64;
    diff.wrapping_add(q & borrow_mask)
}

/// `const fn` binary modular exponentiation with precomputed 128-bit Barrett `mu` (zero `udiv`).
#[inline]
pub(crate) const fn pow_mod_u64_with_mu(mut base: u64, mut exp: u64, q: u64, mu: u128) -> u64 {
    base = barrett_reduce_u128_with_mu_const(base as u128, q, mu);
    let mut result = 1u64;
    while exp > 0 {
        if (exp & 1) == 1 {
            result = barrett_reduce_u128_with_mu_const((result as u128) * (base as u128), q, mu);
        }
        base = barrett_reduce_u128_with_mu_const((base as u128) * (base as u128), q, mu);
        exp >>= 1;
    }
    result
}

/// Fast internal 128-bit Barrett reduction for caller-verified `2 <= q <= 2^62` and
/// `mu = barrett_mu_u128(q)`.
#[inline(always)]
pub(crate) fn barrett_reduce_u128_with_mu_unchecked(x: u128, q: u64, mu: u128) -> u64 {
    let q_hat = mul_u128_hi(x, mu);
    let r = (x as u64).wrapping_sub((q_hat as u64).wrapping_mul(q));
    ct_sub_q_u64_unchecked(r, q)
}

/// Division-free, zero-secret-branch 128-bit Barrett reduction `x mod q` given
/// `mu = barrett_mu_u128(q) = floor(2^128 / q)`, exact for **every** `x: u128` (`0 <= x < 2^128`)
/// and **every** `2 <= q <= 2^62`.
#[inline]
pub fn barrett_reduce_u128_with_mu(x: u128, q: u64, mu: u128) -> u64 {
    assert!(
        q >= 2 && q <= (1u64 << 62) && is_valid_barrett_mu_u128(q, mu),
        "barrett_reduce_u128_with_mu requires 2 <= q <= 2^62 and mu = floor(2^128 / q)"
    );
    barrett_reduce_u128_with_mu_unchecked(x, q, mu)
}

/// Fast internal 192-bit Barrett reduction for caller-verified `2 <= q <= 2^62` and
/// `mu = barrett_mu_u128(q)`.
#[inline(always)]
pub(crate) fn barrett_reduce_u192_with_mu_unchecked(lo: u128, hi: u64, q: u64, mu: u128) -> u64 {
    let r_128 = 0u128.wrapping_sub(mu.wrapping_mul(q as u128));
    let hi_term = (hi as u128) * r_128;
    let rem_hi = barrett_reduce_u128_with_mu_unchecked(hi_term, q, mu);
    let rem_lo = barrett_reduce_u128_with_mu_unchecked(lo, q, mu);
    ct_add_mod_u64_unchecked(rem_hi, rem_lo, q)
}

/// Division-free, zero-secret-branch 192-bit Barrett reduction `((hi << 128) + lo) mod q` given
/// `mu = barrett_mu_u128(q)`, exact for **every** `(lo: u128, hi: u64)` (`0 <= X < 2^192`) and
/// **every** `2 <= q <= 2^62`.
#[inline]
pub fn barrett_reduce_u192_with_mu(lo: u128, hi: u64, q: u64, mu: u128) -> u64 {
    assert!(
        q >= 2 && q <= (1u64 << 62) && is_valid_barrett_mu_u128(q, mu),
        "barrett_reduce_u192_with_mu requires 2 <= q <= 2^62 and mu = floor(2^128 / q)"
    );
    barrett_reduce_u192_with_mu_unchecked(lo, hi, q, mu)
}

/// Fast internal signed `i128 -> [0, q)` Barrett reduction for caller-verified `2 <= q <= 2^62`
/// and `mu = barrett_mu_u128(q)`.
#[inline(always)]
pub(crate) fn mod_u64_from_i128_with_mu_unchecked(x: i128, q: u64, mu: u128) -> u64 {
    let mag = ct_abs_i128(x);
    let r = barrett_reduce_u128_with_mu_unchecked(mag, q, mu);
    let nz_bit = (r | r.wrapping_neg()) >> 63;
    let nz_mask = 0u64.wrapping_sub(nz_bit);
    let sign_mask = ((x >> 127) as u64) & nz_mask;
    let mask = black_box(sign_mask);
    (r & !mask) | (q.wrapping_sub(r) & mask)
}

/// Division-free, zero-secret-branch signed `i128 -> [0, q)` canonical modular reduction given
/// `mu = barrett_mu_u128(q)` for `2 <= q <= 2^62`.
#[inline]
pub fn mod_u64_from_i128_with_mu(x: i128, q: u64, mu: u128) -> u64 {
    assert!(
        q >= 2 && q <= (1u64 << 62),
        "mod_u64_from_i128_with_mu requires 2 <= q <= 2^62"
    );
    let mag = ct_abs_i128(x);
    let r = barrett_reduce_u128_with_mu(mag, q, mu);
    let nz_bit = (r | r.wrapping_neg()) >> 63;
    let nz_mask = 0u64.wrapping_sub(nz_bit);
    let sign_mask = ((x >> 127) as u64) & nz_mask;
    let mask = black_box(sign_mask);
    (r & !mask) | (q.wrapping_sub(r) & mask)
}

/// Branchless, division-free 64-bit Barrett reduction modulo KoalaBear `p = 2^31 - 2^24 + 1`
/// valid for every `x < 2^63` (covering all `a * b` with `a, b < 2^31` and `a + b`).
#[inline]
pub const fn barrett_reduce_koalabear(x: u64) -> u64 {
    assert!(
        x < (1u64 << 63),
        "barrett_reduce_koalabear input must be < 2^63"
    );
    let q_hat = (((x as u128) * (KOALABEAR_BARRETT_MU as u128)) >> 64) as u64;
    let r = x.wrapping_sub(q_hat.wrapping_mul(KOALABEAR_P));
    let diff = r.wrapping_sub(KOALABEAR_P);
    let borrow_mask = ((diff as i64) >> 63) as u64;
    diff.wrapping_add(KOALABEAR_P & borrow_mask)
}

/// Precomputes `floor(2^64 / q)` for division-free 64-bit Barrett reduction when `2 <= q <= 2^31`
/// via 128-bit Barrett (zero hardware `udiv`).
#[inline]
pub const fn barrett_mu_u64(q: u64) -> u64 {
    assert!(
        q >= 2 && q <= (1u64 << 31),
        "barrett_mu_u64 requires 2 <= q <= 2^31"
    );
    let mu128 = barrett_mu_u128(q);
    mul_u128_hi(1u128 << 64, mu128) as u64
}

/// Branchless, division-free 64-bit Barrett reduction `x mod q` given `mu = floor(2^64 / q)`
/// for `2 <= q <= 2^31` and any `x < 2^63`.
#[inline]
pub const fn barrett_reduce_u64_with_mu(x: u64, q: u64, mu: u64) -> u64 {
    assert!(
        q >= 2 && q <= (1u64 << 31) && x < (1u64 << 63),
        "barrett_reduce_u64_with_mu requires 2 <= q <= 2^31 and x < 2^63"
    );
    let q_hat = (((x as u128) * (mu as u128)) >> 64) as u64;
    let q_prod = (q_hat as u128) * (q as u128);
    assert!(
        q_prod <= (x as u128) && ((x as u128) - q_prod) < ((q as u128) << 1),
        "barrett_reduce_u64_with_mu: invalid mu"
    );
    let r = (x as u128 - q_prod) as u64;
    let diff = r.wrapping_sub(q);
    let borrow_mask = ((diff as i64) >> 63) as u64;
    diff.wrapping_add(q & borrow_mask)
}

/// Integer cyclotomic polynomial in `R_D = Z[X]/(X^D + 1)` represented in the canonical monomial
/// basis `{1, X, ..., X^{D-1}}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CycPoly<const D: usize> {
    pub coeffs: [i128; D],
}

impl<const D: usize> CycPoly<D> {
    /// Additive identity `0`.
    #[inline]
    pub const fn zero() -> Self {
        Self { coeffs: [0; D] }
    }

    /// Multiplicative identity `1` (for `D >= 1`).
    #[inline]
    pub const fn one() -> Self {
        let mut coeffs = [0i128; D];
        if D > 0 {
            coeffs[0] = 1;
        }
        Self { coeffs }
    }

    /// Constructs a cyclotomic polynomial from raw coefficients.
    #[inline]
    pub const fn from_coeffs(coeffs: [i128; D]) -> Self {
        Self { coeffs }
    }

    /// Constant scalar polynomial `c * X^0`.
    #[inline]
    pub const fn scalar(c: i128) -> Self {
        let mut coeffs = [0i128; D];
        if D > 0 {
            coeffs[0] = c;
        }
        Self { coeffs }
    }

    /// Returns `true` iff every coefficient is `0`.
    #[inline]
    pub const fn is_zero(&self) -> bool {
        let mut acc = 0i128;
        let mut i = 0;
        while i < D {
            acc |= self.coeffs[i];
            i += 1;
        }
        acc == 0
    }

    /// Signed monomial `(-1)^neg * X^deg` matching `ArcheLat.CycPoly.signedMonomial`,
    /// implemented via a uniform sequential sweep across all `D` slots with arithmetic masking
    /// (zero secret-dependent cache-line indexing or branches).
    #[inline]
    pub const fn signed_monomial(neg: bool, deg: usize) -> Self {
        let sign: i128 = 1 - 2 * (neg as i128);
        let mut coeffs = [0i128; D];
        let mut k = 0;
        while k < D {
            let mask = -((k == deg) as i128);
            coeffs[k] = sign & mask;
            k += 1;
        }
        Self { coeffs }
    }

    /// Constant coefficient `ct(a) = a_0`.
    #[inline]
    pub const fn const_coeff(&self) -> i128 {
        if D > 0 {
            self.coeffs[0]
        } else {
            0
        }
    }

    /// Width-certified branchless coefficient-wise addition in `Z[X]/(X^D + 1)` for secret-witness
    /// hot paths where `||self||_inf + ||rhs||_inf < 2^127`.
    #[inline]
    pub fn add_wrapping(&self, rhs: &Self) -> Self {
        let mut out = [0i128; D];
        let mut i = 0;
        while i < D {
            out[i] = self.coeffs[i].wrapping_add(rhs.coeffs[i]);
            i += 1;
        }
        Self { coeffs: out }
    }

    /// Width-certified branchless coefficient-wise subtraction in `Z[X]/(X^D + 1)` for
    /// secret-witness hot paths where `||self||_inf + ||rhs||_inf < 2^127`.
    #[inline]
    pub fn sub_wrapping(&self, rhs: &Self) -> Self {
        let mut out = [0i128; D];
        let mut i = 0;
        while i < D {
            out[i] = self.coeffs[i].wrapping_sub(rhs.coeffs[i]);
            i += 1;
        }
        Self { coeffs: out }
    }

    /// Checked coefficient-wise addition in `Z[X]/(X^D + 1)` (total, never panics).
    #[inline]
    pub fn add_checked(&self, rhs: &Self) -> Option<Self> {
        let mut out = [0i128; D];
        let mut i = 0;
        while i < D {
            out[i] = self.coeffs[i].checked_add(rhs.coeffs[i])?;
            i += 1;
        }
        Some(Self { coeffs: out })
    }

    /// Exact coefficient-wise addition in `Z[X]/(X^D + 1)`.
    #[inline]
    pub fn add(&self, rhs: &Self) -> Self {
        self.add_checked(rhs).expect("CycPoly::add overflow")
    }

    /// Checked coefficient-wise subtraction in `Z[X]/(X^D + 1)` (total, never panics).
    #[inline]
    pub fn sub_checked(&self, rhs: &Self) -> Option<Self> {
        let mut out = [0i128; D];
        let mut i = 0;
        while i < D {
            out[i] = self.coeffs[i].checked_sub(rhs.coeffs[i])?;
            i += 1;
        }
        Some(Self { coeffs: out })
    }

    /// Exact coefficient-wise subtraction in `Z[X]/(X^D + 1)`.
    #[inline]
    pub fn sub(&self, rhs: &Self) -> Self {
        self.sub_checked(rhs).expect("CycPoly::sub overflow")
    }

    /// Checked additive negation `-a` (total, returns `None` on `i128::MIN`).
    #[inline]
    pub fn neg_poly_checked(&self) -> Option<Self> {
        let mut out = [0i128; D];
        let mut i = 0;
        while i < D {
            out[i] = self.coeffs[i].checked_neg()?;
            i += 1;
        }
        Some(Self { coeffs: out })
    }

    /// Exact additive negation `-a`.
    #[inline]
    pub fn neg_poly(&self) -> Self {
        self.neg_poly_checked().expect("CycPoly::neg overflow")
    }

    /// Checked scalar integer multiplication `s * a` (total, never panics).
    #[inline]
    pub fn scale_int_checked(&self, s: i128) -> Option<Self> {
        let mut out = [0i128; D];
        let mut i = 0;
        while i < D {
            out[i] = self.coeffs[i].checked_mul(s)?;
            i += 1;
        }
        Some(Self { coeffs: out })
    }

    /// Scalar integer multiplication `s * a`.
    #[inline]
    pub fn scale_int(&self, s: i128) -> Self {
        self.scale_int_checked(s).expect("CycPoly::scale_int overflow")
    }

    /// Checked negacyclic convolution `a * b mod (X^D + 1)` (total, never panics on overflow).
    pub fn mul_negacyclic_checked(&self, rhs: &Self) -> Option<Self> {
        let mut out = [0i128; D];
        let mut i = 0;
        while i < D {
            let ai = self.coeffs[i];
            let mut j = 0;
            while j < D {
                let prod = ai.checked_mul(rhs.coeffs[j])?;
                let idx = i + j;
                if idx < D {
                    out[idx] = out[idx].checked_add(prod)?;
                } else {
                    let wrap = idx - D;
                    out[wrap] = out[wrap].checked_sub(prod)?;
                }
                j += 1;
            }
            i += 1;
        }
        Some(Self { coeffs: out })
    }

    /// Width-certified branchless negacyclic convolution `a * b mod (X^D + 1)` for secret-witness
    /// hot paths where `D * ||self||_inf * ||rhs||_inf < 2^127` is guaranteed by the caller.
    /// When `D` is a power of two (`D in {32, 64, 128, ...}`), indexes `out[(i + j) & (D - 1)]`
    /// and applies the negacyclic sign flip via `black_box`-shielded mask arithmetic, emitting
    /// zero forward conditional branches and zero array bounds-check branches.
    #[inline]
    pub fn mul_negacyclic_bounded_wrapping(&self, rhs: &Self) -> Self {
        let mut out = [0i128; D];
        if D > 0 && D.is_power_of_two() {
            let mask_d = D - 1;
            let mut i = 0;
            while i < D {
                let ai = self.coeffs[i];
                let mut j = 0;
                while j < D {
                    let prod = ai.wrapping_mul(rhs.coeffs[j]);
                    let raw = i + j;
                    let slot = raw & mask_d;
                    let wrap_neg = black_box(0i128.wrapping_sub((raw >= D) as i128));
                    let signed_prod = (prod ^ wrap_neg).wrapping_sub(wrap_neg);
                    out[slot] = out[slot].wrapping_add(signed_prod);
                    j += 1;
                }
                i += 1;
            }
        } else {
            let mut i = 0;
            while i < D {
                let ai = self.coeffs[i];
                let mut j = 0;
                while j < D {
                    let prod = ai.wrapping_mul(rhs.coeffs[j]);
                    let idx = i + j;
                    if idx < D {
                        out[idx] = out[idx].wrapping_add(prod);
                    } else {
                        let wrap = idx - D;
                        out[wrap] = out[wrap].wrapping_sub(prod);
                    }
                    j += 1;
                }
                i += 1;
            }
        }
        Self { coeffs: out }
    }

    /// Exact negacyclic convolution `a * b mod (X^D + 1)` matching
    /// `ArcheLat.CycPoly.negacyclicMul`, with fixed `D * D` iteration schedule independent of
    /// zero coefficients in `self` or `rhs`.
    pub fn mul_negacyclic(&self, rhs: &Self) -> Self {
        self.mul_negacyclic_checked(rhs)
            .expect("CycPoly::mul_negacyclic overflow")
    }

    /// Checked canonical negacyclic involution `a(X^{-1}) = a_0 - sum_{k=1}^{D-1} a_{D-k} X^k`
    /// (total, returns `None` if any `coeffs[D - k] == i128::MIN`).
    #[inline]
    pub fn conj_negacyclic_checked(&self) -> Option<Self> {
        let mut out = [0i128; D];
        if D > 0 {
            out[0] = self.coeffs[0];
            let mut k = 1;
            while k < D {
                out[k] = self.coeffs[D - k].checked_neg()?;
                k += 1;
            }
        }
        Some(Self { coeffs: out })
    }

    /// Canonical negacyclic involution `a(X^{-1}) = a_0 - sum_{k=1}^{D-1} a_{D-k} X^k`
    /// matching `ArcheLat.RangeProof.negacyclicConj`.
    #[inline]
    pub fn conj_negacyclic(&self) -> Self {
        self.conj_negacyclic_checked()
            .expect("CycPoly::conj_negacyclic overflow")
    }

    /// `const fn` `l_inf` norm for public/compile-time challenge validators.
    #[inline]
    pub const fn linf_norm_const(&self) -> u128 {
        let mut max_val = 0u128;
        let mut i = 0;
        while i < D {
            let v = self.coeffs[i].unsigned_abs();
            let gt_mask = 0u128.wrapping_sub((v > max_val) as u128);
            max_val = (max_val & !gt_mask) | (v & gt_mask);
            i += 1;
        }
        max_val
    }

    /// Exact `l_inf` norm `max_i |a_i|` matching `ArcheLat.CycPoly.linfNorm` via branchless
    /// `black_box`-guarded max accumulation.
    #[inline]
    pub fn linf_norm(&self) -> u128 {
        let mut max_val = 0u128;
        let mut i = 0;
        while i < D {
            let v = ct_abs_i128(self.coeffs[i]);
            let gt_mask = black_box(0u128.wrapping_sub((v > max_val) as u128));
            max_val = (max_val & !gt_mask) | (v & gt_mask);
            i += 1;
        }
        max_val
    }

    /// Checked `l_1` norm `sum_i |a_i|` (total, never panics).
    #[inline]
    pub const fn l1_norm_checked(&self) -> Option<u128> {
        let mut acc = 0u128;
        let mut i = 0;
        while i < D {
            let Some(next) = acc.checked_add(self.coeffs[i].unsigned_abs()) else {
                return None;
            };
            acc = next;
            i += 1;
        }
        Some(acc)
    }

    /// Exact `l_1` norm `sum_i |a_i|` matching `ArcheLat.CycPoly.l1Norm`.
    #[inline]
    pub const fn l1_norm(&self) -> u128 {
        self.l1_norm_checked().expect("CycPoly::l1_norm overflow")
    }

    /// Checked squared Euclidean `l_2^2` norm `sum_i |a_i|^2` (total, never panics).
    #[inline]
    pub const fn l2_norm_sq_checked(&self) -> Option<u128> {
        let mut acc = 0u128;
        let mut i = 0;
        while i < D {
            let v = self.coeffs[i].unsigned_abs();
            let Some(sq) = v.checked_mul(v) else {
                return None;
            };
            let Some(next) = acc.checked_add(sq) else {
                return None;
            };
            acc = next;
            i += 1;
        }
        Some(acc)
    }

    /// Exact squared Euclidean `l_2^2` norm `sum_i |a_i|^2` matching
    /// `ArcheLat.CycPoly.l2NormSq`.
    #[inline]
    pub const fn l2_norm_sq(&self) -> u128 {
        self.l2_norm_sq_checked()
            .expect("CycPoly::l2_norm_sq overflow")
    }

    /// Checked pure-integer iterated Gelfand Gram power `l_1` norm `||(self * conj(self))^(2^r)||_1`
    /// (total, never panics on untrusted inputs).
    pub fn gelfand_gram_pow_l1_checked(&self, r: usize) -> Option<u128> {
        let conj = self.conj_negacyclic_checked()?;
        let mut gram = self.mul_negacyclic_checked(&conj)?;
        let mut step = 0usize;
        while step < r {
            gram = gram.mul_negacyclic_checked(&gram)?;
            step += 1;
        }
        gram.l1_norm_checked()
    }

    /// Pure-integer iterated Gelfand Gram power `l_1` norm `||(self * conj(self))^(2^r)||_1`.
    pub fn gelfand_gram_pow_l1(&self, r: usize) -> u128 {
        self.gelfand_gram_pow_l1_checked(r)
            .expect("CycPoly::gelfand_gram_pow_l1 overflow")
    }

    /// Projects `self` modulo `q` into `CycMod<D>`.
    #[inline]
    pub fn to_mod(&self, q: u64) -> CycMod<D> {
        CycMod::from_cyc_poly(self, q)
    }
}

/// Modular cyclotomic ring element in `R_{D, q} = (Z/qZ)[X]/(X^D + 1)` with coefficients
/// canonically reduced into `[0, q)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CycMod<const D: usize> {
    pub coeffs: [u64; D],
    pub modulus: u64,
}

/// Division-free signed modular reduction `x mod q` into `[0, q)` for all `2 <= q <= 2^62`.
#[inline]
pub fn mod_u64_from_i128(x: i128, q: u64) -> u64 {
    assert!(
        q >= 2 && q <= (1u64 << 62),
        "modulus must satisfy 2 <= q <= 2^62"
    );
    let mu = barrett_mu_u128(q);
    mod_u64_from_i128_with_mu(x, q, mu)
}

#[inline]
pub const fn add_mod_u64(a: u64, b: u64, q: u64) -> u64 {
    assert!(
        q >= 2 && q <= (1u64 << 62) && a < q && b < q,
        "add_mod_u64 requires a, b < q <= 2^62"
    );
    let s = a + b;
    let diff = s.wrapping_sub(q);
    let borrow_mask = ((diff as i64) >> 63) as u64;
    diff.wrapping_add(q & borrow_mask)
}

#[inline]
pub const fn sub_mod_u64(a: u64, b: u64, q: u64) -> u64 {
    assert!(
        q >= 2 && q <= (1u64 << 62) && a < q && b < q,
        "sub_mod_u64 requires a, b < q <= 2^62"
    );
    let diff = a.wrapping_sub(b);
    let borrow_mask = ((diff as i64) >> 63) as u64;
    diff.wrapping_add(q & borrow_mask)
}

#[inline]
pub const fn mul_mod_u64(a: u64, b: u64, q: u64) -> u64 {
    assert!(
        q >= 2 && q <= (1u64 << 62),
        "mul_mod_u64 requires 2 <= q <= 2^62"
    );
    if q == KOALABEAR_P && a < KOALABEAR_P && b < KOALABEAR_P {
        barrett_reduce_koalabear(a * b)
    } else if q <= (1u64 << 31) && a < q && b < q {
        barrett_reduce_u64_with_mu(a * b, q, barrett_mu_u64(q))
    } else {
        let mu = barrett_mu_u128(q);
        barrett_reduce_u128_with_mu_const((a as u128) * (b as u128), q, mu)
    }
}

/// Binary modular exponentiation `base^exp mod q` for `2 <= q <= 2^62` (division-free).
pub const fn pow_mod_u64(base: u64, exp: u64, q: u64) -> u64 {
    assert!(
        q >= 2 && q <= (1u64 << 62),
        "pow_mod_u64 requires 2 <= q <= 2^62"
    );
    let mu = barrett_mu_u128(q);
    pow_mod_u64_with_mu(base, exp, q, mu)
}

/// Division-free binary extended GCD modular inverse on public moduli/elements (`gcd(a, q) == 1`);
/// returns `None` if `q < 2` or `gcd(a, q) != 1` (emitting zero hardware `udiv`/`sdiv` instructions).
pub const fn inv_mod_u64(a: u64, q: u64) -> Option<u64> {
    if q < 2 || q > (1u64 << 62) {
        return None;
    }
    let mu = barrett_mu_u128(q);
    let a_red = barrett_reduce_u128_with_mu_const(a as u128, q, mu);
    if a_red == 0 {
        return None;
    }
    // Binary extended GCD (Stein's algorithm) over public (u, v) in [0, q]:
    // Maintains u_coeff * a_red == u (mod q) and v_coeff * a_red == v (mod q).
    let mut u = a_red;
    let mut v = q;
    let mut x1: u64 = 1;
    let mut x2: u64 = 0;

    // Handle even q if any: if both a_red and q are even, gcd >= 2 -> None.
    if (u & 1) == 0 && (v & 1) == 0 {
        return None;
    }

    let mut guard = 0usize;
    while u != 1 && v != 1 && guard < 256 {
        guard += 1;
        while (u & 1) == 0 && u > 0 {
            if (v & 1) == 0 {
                return None;
            }
            u >>= 1;
            if (x1 & 1) == 0 {
                x1 >>= 1;
            } else {
                // q is odd here since v is odd or gcd check passed; if q is even and x1 odd, use EEA shift
                if (q & 1) == 0 {
                    return inv_mod_u64_shift_sub(a_red, q);
                }
                x1 = (x1 + q) >> 1;
            }
        }
        while (v & 1) == 0 && v > 0 {
            if (u & 1) == 0 {
                return None;
            }
            v >>= 1;
            if (x2 & 1) == 0 {
                x2 >>= 1;
            } else {
                if (q & 1) == 0 {
                    return inv_mod_u64_shift_sub(a_red, q);
                }
                x2 = (x2 + q) >> 1;
            }
        }
        if u == 0 || v == 0 {
            return None;
        }
        if u >= v {
            u -= v;
            x1 = sub_mod_u64(x1, x2, q);
        } else {
            v -= u;
            x2 = sub_mod_u64(x2, x1, q);
        }
    }
    let cand = if u == 1 {
        x1
    } else if v == 1 {
        x2
    } else {
        return None;
    };
    if barrett_reduce_u128_with_mu_const((cand as u128) * (a_red as u128), q, mu) == 1 {
        Some(cand)
    } else {
        None
    }
}

/// Division-free bitwise shift-subtract extended Euclidean fallback for even `q`.
const fn inv_mod_u64_shift_sub(a_red: u64, q: u64) -> Option<u64> {
    let mut t: i128 = 0;
    let mut new_t: i128 = 1;
    let mut r: u64 = q;
    let mut new_r: u64 = a_red;

    while new_r != 0 {
        let mut quot = 0u64;
        let mut rem = 0u64;
        let mut bit = 64usize;
        while bit > 0 {
            bit -= 1;
            rem = (rem << 1) | ((r >> bit) & 1);
            if rem >= new_r {
                rem -= new_r;
                quot |= 1u64 << bit;
            }
        }
        let next_t = t - (quot as i128) * new_t;
        t = new_t;
        new_t = next_t;
        r = new_r;
        new_r = rem;
    }
    if r != 1 {
        return None;
    }
    if t < 0 {
        t += q as i128;
    }
    Some(t as u64)
}

impl<const D: usize> CycMod<D> {
    /// Zero element in `R_{D, q}` (`2 <= q <= 2^62`).
    #[inline]
    pub const fn zero(q: u64) -> Self {
        assert!(
            q >= 2 && q <= (1u64 << 62),
            "modulus must satisfy 2 <= q <= 2^62"
        );
        Self {
            coeffs: [0; D],
            modulus: q,
        }
    }

    /// Internal unchecked zero element for caller-validated `2 <= q <= 2^62`.
    #[inline(always)]
    pub(crate) const fn zero_unchecked(q: u64) -> Self {
        Self {
            coeffs: [0; D],
            modulus: q,
        }
    }

    /// Multiplicative identity `1` in `R_{D, q}` (`2 <= q <= 2^62`).
    #[inline]
    pub const fn one(q: u64) -> Self {
        assert!(
            q >= 2 && q <= (1u64 << 62),
            "modulus must satisfy 2 <= q <= 2^62"
        );
        let mut coeffs = [0u64; D];
        if D > 0 {
            coeffs[0] = 1;
        }
        Self {
            coeffs,
            modulus: q,
        }
    }

    /// Internal zero-branch modular projection `Z[X]/(X^D + 1) -> (Z/qZ)[X]/(X^D + 1)` with
    /// caller-precomputed `mu = barrett_mu_u128(q)` and validated `2 <= q <= 2^62`.
    #[inline]
    pub(crate) fn from_cyc_poly_with_mu_unchecked(p: &CycPoly<D>, q: u64, mu: u128) -> Self {
        let mut coeffs = [0u64; D];
        let mut i = 0;
        while i < D {
            coeffs[i] = mod_u64_from_i128_with_mu_unchecked(p.coeffs[i], q, mu);
            i += 1;
        }
        Self {
            coeffs,
            modulus: q,
        }
    }

    /// Division-free, zero-secret-branch modular reduction `Z[X]/(X^D + 1) -> (Z/qZ)[X]/(X^D + 1)`
    /// matching `ArcheLat.CycPoly.modReduction` for all `2 <= q <= 2^62`.
    #[inline]
    pub fn from_cyc_poly(p: &CycPoly<D>, q: u64) -> Self {
        assert!(
            q >= 2 && q <= (1u64 << 62),
            "modulus must satisfy 2 <= q <= 2^62"
        );
        let mu = barrett_mu_u128(q);
        Self::from_cyc_poly_with_mu_unchecked(p, q, mu)
    }

    /// Returns `true` iff `2 <= self.modulus <= 2^62` and every coefficient lies canonically in
    /// `[0, self.modulus)`.
    #[inline]
    pub const fn is_canonical(&self) -> bool {
        if self.modulus < 2 || self.modulus > (1u64 << 62) {
            return false;
        }
        let mut i = 0;
        while i < D {
            if self.coeffs[i] >= self.modulus {
                return false;
            }
            i += 1;
        }
        true
    }

    /// Constructs a `CycMod<D>` from raw coefficients only if `2 <= q <= 2^62` and every
    /// coefficient is already canonically reduced (`< q`).
    #[inline]
    pub const fn from_raw_checked(coeffs: [u64; D], q: u64) -> Option<Self> {
        let cand = Self { coeffs, modulus: q };
        if cand.is_canonical() {
            Some(cand)
        } else {
            None
        }
    }

    /// Returns `true` iff every coefficient is `0 mod q`.
    #[inline]
    pub const fn is_zero(&self) -> bool {
        let mut acc = 0u64;
        let mut i = 0;
        while i < D {
            acc |= self.coeffs[i];
            i += 1;
        }
        acc == 0
    }

    /// Internal unchecked branchless modular addition for caller-validated canonical operands.
    #[inline]
    pub(crate) fn add_mod_unchecked(&self, rhs: &Self) -> Self {
        let q = self.modulus;
        let mut coeffs = [0u64; D];
        let mut i = 0;
        while i < D {
            coeffs[i] = ct_add_mod_u64_unchecked(self.coeffs[i], rhs.coeffs[i], q);
            i += 1;
        }
        Self {
            coeffs,
            modulus: q,
        }
    }

    /// Branchless modular addition in `R_{D, q}`.
    #[inline]
    pub fn add_mod(&self, rhs: &Self) -> Self {
        assert_eq!(self.modulus, rhs.modulus, "modulus mismatch");
        assert!(
            self.is_canonical() && rhs.is_canonical(),
            "CycMod::add_mod requires canonical operands with 2 <= q <= 2^62"
        );
        self.add_mod_unchecked(rhs)
    }

    /// Branchless modular subtraction in `R_{D, q}`.
    #[inline]
    pub fn sub_mod(&self, rhs: &Self) -> Self {
        assert_eq!(self.modulus, rhs.modulus, "modulus mismatch");
        assert!(
            self.is_canonical() && rhs.is_canonical(),
            "CycMod::sub_mod requires canonical operands with 2 <= q <= 2^62"
        );
        let q = self.modulus;
        let mut coeffs = [0u64; D];
        let mut i = 0;
        while i < D {
            coeffs[i] = ct_sub_mod_u64_unchecked(self.coeffs[i], rhs.coeffs[i], q);
            i += 1;
        }
        Self {
            coeffs,
            modulus: q,
        }
    }

    /// Division-free modular scalar multiplication `s * a` in `R_{D, q}` for all `2 <= q <= 2^62`.
    #[inline]
    pub fn scale_mod(&self, s: u64) -> Self {
        assert!(
            self.is_canonical(),
            "CycMod::scale_mod requires canonical operand with 2 <= q <= 2^62"
        );
        let q = self.modulus;
        let mu = barrett_mu_u128(q);
        let s_red = barrett_reduce_u128_with_mu_unchecked(s as u128, q, mu);
        let mut coeffs = [0u64; D];
        let mut i = 0;
        while i < D {
            let prod = (self.coeffs[i] as u128) * (s_red as u128);
            coeffs[i] = barrett_reduce_u128_with_mu_unchecked(prod, q, mu);
            i += 1;
        }
        Self {
            coeffs,
            modulus: q,
        }
    }

    /// Internal branch-free modular negacyclic convolution with precomputed `mu = barrett_mu_u128(q)`
    /// for caller-validated canonical operands (`2 <= q <= 2^62`).
    #[inline]
    pub(crate) fn mul_negacyclic_mod_with_mu_unchecked(&self, rhs: &Self, mu: u128) -> Self {
        let q = self.modulus;
        let mut pos_lo = [0u128; D];
        let mut pos_hi = [0u64; D];
        let mut neg_lo = [0u128; D];
        let mut neg_hi = [0u64; D];

        if D > 0 && D.is_power_of_two() {
            let mask_d = D - 1;
            let mut i = 0;
            while i < D {
                let ai = self.coeffs[i] as u128;
                let mut j = 0;
                while j < D {
                    let prod = ai * (rhs.coeffs[j] as u128);
                    let raw = i + j;
                    let slot = raw & mask_d;
                    let wrap_mask = black_box(0u128.wrapping_sub((raw >= D) as u128));
                    let pos_add = prod & !wrap_mask;
                    let neg_add = prod & wrap_mask;

                    let (sp, cp) = pos_lo[slot].overflowing_add(pos_add);
                    pos_lo[slot] = sp;
                    pos_hi[slot] = pos_hi[slot].wrapping_add(cp as u64);

                    let (sn, cn) = neg_lo[slot].overflowing_add(neg_add);
                    neg_lo[slot] = sn;
                    neg_hi[slot] = neg_hi[slot].wrapping_add(cn as u64);
                    j += 1;
                }
                i += 1;
            }
        } else {
            let mut i = 0;
            while i < D {
                let ai = self.coeffs[i] as u128;
                let mut j = 0;
                while j < D {
                    let prod = ai * (rhs.coeffs[j] as u128);
                    let idx = i + j;
                    if idx < D {
                        let (s, c) = pos_lo[idx].overflowing_add(prod);
                        pos_lo[idx] = s;
                        pos_hi[idx] = pos_hi[idx].wrapping_add(c as u64);
                    } else {
                        let wrap = idx - D;
                        let (s, c) = neg_lo[wrap].overflowing_add(prod);
                        neg_lo[wrap] = s;
                        neg_hi[wrap] = neg_hi[wrap].wrapping_add(c as u64);
                    }
                    j += 1;
                }
                i += 1;
            }
        }

        let mut coeffs = [0u64; D];
        let mut k = 0;
        while k < D {
            let pos_rem = barrett_reduce_u192_with_mu_unchecked(pos_lo[k], pos_hi[k], q, mu);
            let neg_rem = barrett_reduce_u192_with_mu_unchecked(neg_lo[k], neg_hi[k], q, mu);
            coeffs[k] = ct_sub_mod_u64_unchecked(pos_rem, neg_rem, q);
            k += 1;
        }
        Self {
            coeffs,
            modulus: q,
        }
    }

    /// Modular negacyclic multiplication `a * b mod (q, X^D + 1)` with fixed `D * D` iteration
    /// count, 192-bit lazy accumulation, and division-free, zero-secret-branch 128-bit Barrett
    /// reduction for **every** modulus `2 <= q <= 2^62`.
    pub fn mul_negacyclic_mod(&self, rhs: &Self) -> Self {
        assert_eq!(self.modulus, rhs.modulus, "modulus mismatch");
        assert!(
            self.is_canonical() && rhs.is_canonical(),
            "CycMod::mul_negacyclic_mod requires canonical operands with 2 <= q <= 2^62"
        );
        let mu = barrett_mu_u128(self.modulus);
        self.mul_negacyclic_mod_with_mu_unchecked(rhs, mu)
    }

    /// Evaluates the canonical representative in `(Z/qZ)[X]_{< D}` at `x mod q`
    /// (matching `ArcheLat.CycMod.evalAtRoot` whenever `x^D == -1 mod q`).
    pub const fn eval_at(&self, x: u64) -> u64 {
        assert!(
            self.is_canonical(),
            "CycMod::eval_at requires canonical operand with 2 <= q <= 2^62"
        );
        let q = self.modulus;
        let mut acc = 0u64;
        let mut i = D;
        while i > 0 {
            i -= 1;
            acc = add_mod_u64(mul_mod_u64(acc, x, q), self.coeffs[i], q);
        }
        acc
    }

    /// Computes the exact multiplicative inverse of a public ring element (e.g., challenge
    /// difference `c_1 - c_2`) in `(Z/qZ)[X]/(X^D + 1)` over prime `q` (`D <= 128`) using the
    /// polynomial extended Euclidean algorithm against `X^D + 1`.
    /// Returns `None` if and only if `self` is zero or a zero divisor in `R_{D, q}`.
    pub fn invert_mod_prime(&self) -> Option<Self> {
        assert!(D > 0 && D <= 128, "invert_mod_prime supports 1 <= D <= 128");
        assert!(
            self.is_canonical(),
            "CycMod::invert_mod_prime requires canonical operand with 2 <= q <= 2^62"
        );
        let q = self.modulus;
        if self.is_zero() {
            return None;
        }
        let mu = barrett_mu_u128(q);

        let mut r0 = [0u64; 129];
        r0[0] = 1;
        r0[D] = 1;

        let mut r1 = [0u64; 129];
        let mut i = 0;
        while i < D {
            r1[i] = barrett_reduce_u128_with_mu_unchecked(self.coeffs[i] as u128, q, mu);
            i += 1;
        }

        let mut t0 = Self::zero(q);
        let mut t1 = Self::one(q);

        loop {
            let deg1 = poly129_degree(&r1);
            let Some(d1) = deg1 else {
                break;
            };
            if d1 == 0 {
                let lc_inv = inv_mod_u64(r1[0], q)?;
                return Some(t1.scale_mod(lc_inv));
            }

            let lc1_inv = inv_mod_u64(r1[d1], q)?;
            let mut quot = [0u64; 129];
            while let Some(d0) = poly129_degree(&r0) {
                if d0 < d1 {
                    break;
                }
                let shift = d0 - d1;
                let factor = mul_mod_u64(r0[d0], lc1_inv, q);
                quot[shift] = add_mod_u64(quot[shift], factor, q);
                let mut k = 0;
                while k <= d1 {
                    let sub_term = mul_mod_u64(factor, r1[k], q);
                    r0[k + shift] = sub_mod_u64(r0[k + shift], sub_term, q);
                    k += 1;
                }
            }

            let mut quot_cyc = Self::zero(q);
            let mut m = 0;
            while m < D {
                quot_cyc.coeffs[m] = quot[m];
                m += 1;
            }
            let q_times_t1 = quot_cyc.mul_negacyclic_mod_with_mu_unchecked(&t1, mu);
            let next_t = t0.sub_mod(&q_times_t1);

            let next_r = r0;
            r0 = r1;
            r1 = next_r;
            t0 = t1;
            t1 = next_t;
        }

        None
    }
}

#[inline]
const fn poly129_degree(p: &[u64; 129]) -> Option<usize> {
    let mut i = 129;
    while i > 0 {
        i -= 1;
        if p[i] != 0 {
            return Some(i);
        }
    }
    None
}

/// Returns the explicit Lean 4 weight-4 binary challenge pair `(c_1, c_2)` over `CycPoly<64>` and
/// nonzero zero-divisor cofactor `Q(X) = (X^64 + 1) / (X - 699882112)` in `CycMod<64>` over
/// KoalaBear `p = 2,130,706,433`, matching `ArcheLat.CycMod.koalabear_d64_sparse_binary_zero_divisor`.
pub fn koalabear_d64_weight4_zero_divisor_witness() -> (CycPoly<64>, CycPoly<64>, CycMod<64>) {
    let c1 = CycPoly::<64>::signed_monomial(false, 7)
        .add(&CycPoly::<64>::signed_monomial(false, 11))
        .add(&CycPoly::<64>::signed_monomial(false, 26))
        .add(&CycPoly::<64>::signed_monomial(false, 31));

    let c2 = CycPoly::<64>::signed_monomial(false, 0)
        .add(&CycPoly::<64>::signed_monomial(false, 3))
        .add(&CycPoly::<64>::signed_monomial(false, 10))
        .add(&CycPoly::<64>::signed_monomial(false, 18));

    let mut q_coeffs = [0u64; 64];
    let mut zeta_pow = 1u64;
    let mut k = 0;
    while k < 64 {
        q_coeffs[63 - k] = zeta_pow;
        zeta_pow = mul_mod_u64(zeta_pow, KOALABEAR_COLLISION_ZETA64, KOALABEAR_P);
        k += 1;
    }

    let cofactor = CycMod::<64> {
        coeffs: q_coeffs,
        modulus: KOALABEAR_P,
    };

    (c1, c2, cofactor)
}
