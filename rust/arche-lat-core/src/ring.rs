// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! Exact negacyclic cyclotomic polynomial arithmetic over `Z[X]/(X^D + 1)` (`CycPoly<D>`) and
//! `(Z/qZ)[X]/(X^D + 1)` (`CycMod<D>`), matching `ArcheLat/Ring/Negacyclic.lean` and
//! `ArcheLat/Obstructions/SplittingZeroDivisor.lean` bit-for-bit.

use crate::{KOALABEAR_COLLISION_ZETA64, KOALABEAR_P};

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

    /// Signed monomial `(-1)^neg * X^deg` matching `ArcheLat.CycPoly.signedMonomial`.
    #[inline]
    pub const fn signed_monomial(neg: bool, deg: usize) -> Self {
        let mut coeffs = [0i128; D];
        if deg < D {
            coeffs[deg] = if neg { -1 } else { 1 };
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

    /// Exact coefficient-wise addition in `Z[X]/(X^D + 1)`.
    #[inline]
    pub fn add(&self, rhs: &Self) -> Self {
        let mut out = [0i128; D];
        let mut i = 0;
        while i < D {
            out[i] = self.coeffs[i]
                .checked_add(rhs.coeffs[i])
                .expect("CycPoly::add overflow");
            i += 1;
        }
        Self { coeffs: out }
    }

    /// Exact coefficient-wise subtraction in `Z[X]/(X^D + 1)`.
    #[inline]
    pub fn sub(&self, rhs: &Self) -> Self {
        let mut out = [0i128; D];
        let mut i = 0;
        while i < D {
            out[i] = self.coeffs[i]
                .checked_sub(rhs.coeffs[i])
                .expect("CycPoly::sub overflow");
            i += 1;
        }
        Self { coeffs: out }
    }

    /// Exact additive negation `-a`.
    #[inline]
    pub fn neg_poly(&self) -> Self {
        let mut out = [0i128; D];
        let mut i = 0;
        while i < D {
            out[i] = self.coeffs[i].checked_neg().expect("CycPoly::neg overflow");
            i += 1;
        }
        Self { coeffs: out }
    }

    /// Scalar integer multiplication `s * a`.
    #[inline]
    pub fn scale_int(&self, s: i128) -> Self {
        let mut out = [0i128; D];
        let mut i = 0;
        while i < D {
            out[i] = self.coeffs[i]
                .checked_mul(s)
                .expect("CycPoly::scale_int overflow");
            i += 1;
        }
        Self { coeffs: out }
    }

    /// Exact negacyclic convolution `a * b mod (X^D + 1)` matching
    /// `ArcheLat.CycPoly.negacyclicMul`.
    pub fn mul_negacyclic(&self, rhs: &Self) -> Self {
        let mut out = [0i128; D];
        let mut i = 0;
        while i < D {
            let ai = self.coeffs[i];
            if ai != 0 {
                let mut j = 0;
                while j < D {
                    let prod = ai
                        .checked_mul(rhs.coeffs[j])
                        .expect("CycPoly::mul_negacyclic product overflow");
                    let idx = i + j;
                    if idx < D {
                        out[idx] = out[idx]
                            .checked_add(prod)
                            .expect("CycPoly::mul_negacyclic accumulate overflow");
                    } else {
                        let wrap = idx - D;
                        out[wrap] = out[wrap]
                            .checked_sub(prod)
                            .expect("CycPoly::mul_negacyclic wrap overflow");
                    }
                    j += 1;
                }
            }
            i += 1;
        }
        Self { coeffs: out }
    }

    /// Canonical negacyclic involution `a(X^{-1}) = a_0 - sum_{k=1}^{D-1} a_{D-k} X^k`
    /// matching `ArcheLat.RangeProof.negacyclicConj`.
    #[inline]
    pub fn conj_negacyclic(&self) -> Self {
        let mut out = [0i128; D];
        if D > 0 {
            out[0] = self.coeffs[0];
            let mut k = 1;
            while k < D {
                out[k] = -self.coeffs[D - k];
                k += 1;
            }
        }
        Self { coeffs: out }
    }

    /// Exact `l_inf` norm `max_i |a_i|` matching `ArcheLat.CycPoly.linfNorm`.
    #[inline]
    pub const fn linf_norm(&self) -> u128 {
        let mut max_val = 0u128;
        let mut i = 0;
        while i < D {
            let v = self.coeffs[i].unsigned_abs();
            if v > max_val {
                max_val = v;
            }
            i += 1;
        }
        max_val
    }

    /// Exact `l_1` norm `sum_i |a_i|` matching `ArcheLat.CycPoly.l1Norm`.
    #[inline]
    pub const fn l1_norm(&self) -> u128 {
        let mut acc = 0u128;
        let mut i = 0;
        while i < D {
            acc = acc
                .checked_add(self.coeffs[i].unsigned_abs())
                .expect("CycPoly::l1_norm overflow");
            i += 1;
        }
        acc
    }

    /// Exact squared Euclidean `l_2^2` norm `sum_i |a_i|^2` matching
    /// `ArcheLat.CycPoly.l2NormSq`.
    #[inline]
    pub const fn l2_norm_sq(&self) -> u128 {
        let mut acc = 0u128;
        let mut i = 0;
        while i < D {
            let v = self.coeffs[i].unsigned_abs();
            let sq = v.checked_mul(v).expect("CycPoly::l2_norm_sq square overflow");
            acc = acc
                .checked_add(sq)
                .expect("CycPoly::l2_norm_sq sum overflow");
            i += 1;
        }
        acc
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

#[inline]
pub const fn mod_u64_from_i128(x: i128, q: u64) -> u64 {
    assert!(q >= 2, "modulus must be >= 2");
    let q_i128 = q as i128;
    let rem = x.rem_euclid(q_i128);
    rem as u64
}

#[inline]
pub const fn add_mod_u64(a: u64, b: u64, q: u64) -> u64 {
    let sum = (a as u128) + (b as u128);
    (sum % (q as u128)) as u64
}

#[inline]
pub const fn sub_mod_u64(a: u64, b: u64, q: u64) -> u64 {
    if a >= b {
        (a - b) % q
    } else {
        let diff = (q as u128) + (a as u128) - (b as u128);
        (diff % (q as u128)) as u64
    }
}

#[inline]
pub const fn mul_mod_u64(a: u64, b: u64, q: u64) -> u64 {
    (((a as u128) * (b as u128)) % (q as u128)) as u64
}

/// Binary modular exponentiation `base^exp mod q`.
pub const fn pow_mod_u64(mut base: u64, mut exp: u64, q: u64) -> u64 {
    assert!(q >= 2, "modulus must be >= 2");
    base %= q;
    let mut result = 1u64 % q;
    while exp > 0 {
        if (exp & 1) == 1 {
            result = mul_mod_u64(result, base, q);
        }
        base = mul_mod_u64(base, base, q);
        exp >>= 1;
    }
    result
}

/// Modular multiplicative inverse via extended Euclidean algorithm; returns `None` if `gcd(a, q) != 1`.
pub const fn inv_mod_u64(a: u64, q: u64) -> Option<u64> {
    if q < 2 {
        return None;
    }
    let mut t: i128 = 0;
    let mut new_t: i128 = 1;
    let mut r: i128 = q as i128;
    let mut new_r: i128 = (a % q) as i128;

    while new_r != 0 {
        let quotient = r / new_r;
        let next_t = t - quotient * new_t;
        t = new_t;
        new_t = next_t;

        let next_r = r - quotient * new_r;
        r = new_r;
        new_r = next_r;
    }

    if r != 1 {
        return None;
    }
    if t < 0 {
        t += q as i128;
    }
    Some((t % (q as i128)) as u64)
}

impl<const D: usize> CycMod<D> {
    /// Zero element in `R_{D, q}`.
    #[inline]
    pub const fn zero(q: u64) -> Self {
        assert!(q >= 2, "modulus must be >= 2");
        Self {
            coeffs: [0; D],
            modulus: q,
        }
    }

    /// Multiplicative identity `1` in `R_{D, q}`.
    #[inline]
    pub const fn one(q: u64) -> Self {
        assert!(q >= 2, "modulus must be >= 2");
        let mut coeffs = [0u64; D];
        if D > 0 {
            coeffs[0] = 1 % q;
        }
        Self {
            coeffs,
            modulus: q,
        }
    }

    /// Modular reduction `Z[X]/(X^D + 1) -> (Z/qZ)[X]/(X^D + 1)` matching
    /// `ArcheLat.CycPoly.modReduction`.
    #[inline]
    pub const fn from_cyc_poly(p: &CycPoly<D>, q: u64) -> Self {
        assert!(q >= 2, "modulus must be >= 2");
        let mut coeffs = [0u64; D];
        let mut i = 0;
        while i < D {
            coeffs[i] = mod_u64_from_i128(p.coeffs[i], q);
            i += 1;
        }
        Self {
            coeffs,
            modulus: q,
        }
    }

    /// Returns `true` iff every coefficient is `0 mod q`.
    #[inline]
    pub const fn is_zero(&self) -> bool {
        let mut i = 0;
        while i < D {
            if self.coeffs[i] != 0 {
                return false;
            }
            i += 1;
        }
        true
    }

    /// Modular addition in `R_{D, q}`.
    #[inline]
    pub fn add_mod(&self, rhs: &Self) -> Self {
        assert_eq!(self.modulus, rhs.modulus, "modulus mismatch");
        let q = self.modulus;
        let mut coeffs = [0u64; D];
        let mut i = 0;
        while i < D {
            coeffs[i] = add_mod_u64(self.coeffs[i], rhs.coeffs[i], q);
            i += 1;
        }
        Self {
            coeffs,
            modulus: q,
        }
    }

    /// Modular subtraction in `R_{D, q}`.
    #[inline]
    pub fn sub_mod(&self, rhs: &Self) -> Self {
        assert_eq!(self.modulus, rhs.modulus, "modulus mismatch");
        let q = self.modulus;
        let mut coeffs = [0u64; D];
        let mut i = 0;
        while i < D {
            coeffs[i] = sub_mod_u64(self.coeffs[i], rhs.coeffs[i], q);
            i += 1;
        }
        Self {
            coeffs,
            modulus: q,
        }
    }

    /// Modular scalar multiplication `s * a` in `R_{D, q}`.
    #[inline]
    pub fn scale_mod(&self, s: u64) -> Self {
        let q = self.modulus;
        let s_red = s % q;
        let mut coeffs = [0u64; D];
        let mut i = 0;
        while i < D {
            coeffs[i] = mul_mod_u64(self.coeffs[i], s_red, q);
            i += 1;
        }
        Self {
            coeffs,
            modulus: q,
        }
    }

    /// Modular negacyclic multiplication `a * b mod (q, X^D + 1)`.
    pub fn mul_negacyclic_mod(&self, rhs: &Self) -> Self {
        assert_eq!(self.modulus, rhs.modulus, "modulus mismatch");
        let q = self.modulus;
        let q128 = q as u128;
        let mut acc = [0u128; D];
        let mut i = 0;
        while i < D {
            let ai = self.coeffs[i] as u128;
            if ai != 0 {
                let mut j = 0;
                while j < D {
                    let prod = (ai * (rhs.coeffs[j] as u128)) % q128;
                    let idx = i + j;
                    if idx < D {
                        acc[idx] = (acc[idx] + prod) % q128;
                    } else {
                        let wrap = idx - D;
                        acc[wrap] = (acc[wrap] + q128 - prod) % q128;
                    }
                    j += 1;
                }
            }
            i += 1;
        }
        let mut coeffs = [0u64; D];
        let mut k = 0;
        while k < D {
            coeffs[k] = acc[k] as u64;
            k += 1;
        }
        Self {
            coeffs,
            modulus: q,
        }
    }

    /// Evaluates the canonical representative in `(Z/qZ)[X]_{< D}` at `x mod q`
    /// (matching `ArcheLat.CycMod.evalAtRoot` whenever `x^D == -1 mod q`).
    pub const fn eval_at(&self, x: u64) -> u64 {
        let q = self.modulus;
        let mut acc = 0u64;
        let mut i = D;
        while i > 0 {
            i -= 1;
            acc = add_mod_u64(mul_mod_u64(acc, x, q), self.coeffs[i], q);
        }
        acc
    }

    /// Computes the exact multiplicative inverse in `(Z/qZ)[X]/(X^D + 1)` over prime `q`
    /// (`D <= 128`) using the polynomial extended Euclidean algorithm against `X^D + 1`.
    /// Returns `None` if and only if `self` is zero or a zero divisor in `R_{D, q}`.
    pub fn invert_mod_prime(&self) -> Option<Self> {
        assert!(D > 0 && D <= 128, "invert_mod_prime supports 1 <= D <= 128");
        let q = self.modulus;
        if self.is_zero() {
            return None;
        }

        // Polynomials of degree <= 128 stored in fixed-capacity `[u64; 129]`.
        let mut r0 = [0u64; 129];
        r0[0] = 1 % q;
        r0[D] = 1 % q;

        let mut r1 = [0u64; 129];
        let mut i = 0;
        while i < D {
            r1[i] = self.coeffs[i] % q;
            i += 1;
        }

        // Bezout tracking: `t0 * self == r0 (mod X^D + 1)` and `t1 * self == r1 (mod X^D + 1)`.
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
            // Note: `deg(r1) >= 1` and `deg(r0_initial) == D`, so `deg(quot) <= D - 1 < D`.
            let q_times_t1 = quot_cyc.mul_negacyclic_mod(&t1);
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
    // c1 = X^7 + X^11 + X^26 + X^31
    let c1 = CycPoly::<64>::signed_monomial(false, 7)
        .add(&CycPoly::<64>::signed_monomial(false, 11))
        .add(&CycPoly::<64>::signed_monomial(false, 26))
        .add(&CycPoly::<64>::signed_monomial(false, 31));

    // c2 = 1 + X^3 + X^10 + X^18
    let c2 = CycPoly::<64>::signed_monomial(false, 0)
        .add(&CycPoly::<64>::signed_monomial(false, 3))
        .add(&CycPoly::<64>::signed_monomial(false, 10))
        .add(&CycPoly::<64>::signed_monomial(false, 18));

    // Since zeta^64 == -1 (mod p), (X^64 + 1) / (X - zeta) = sum_{k=0}^{63} zeta^{63 - k} X^k.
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
