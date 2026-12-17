// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! Complete executable `Northstar` Univariate Negacyclic Coefficient <-> NTT Sumcheck Prover &
//! Verifier over KoalaBear `p = 2,130,706,433` and its Rabin-certified degree-4 (`Fp4`) and
//! degree-12 (`Fp12`) extension fields, matching `ArcheLat/Bridge/NorthstarNegacyclic.lean`.

use crate::challenges::Shake256Xof;
use crate::ring::{add_mod_u64, mul_mod_u64, pow_mod_u64, sub_mod_u64};
use crate::KOALABEAR_P;

/// Element of the 31-bit KoalaBear prime field `F_p` (`p = 2^31 - 2^24 + 1 = 2,130,706,433`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Fp(pub u64);

impl Fp {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    #[inline]
    pub const fn new(v: u64) -> Self {
        Self(v % KOALABEAR_P)
    }

    #[inline]
    pub const fn add(self, rhs: Self) -> Self {
        let s = self.0 + rhs.0;
        if s >= KOALABEAR_P {
            Self(s - KOALABEAR_P)
        } else {
            Self(s)
        }
    }

    #[inline]
    pub const fn sub(self, rhs: Self) -> Self {
        if self.0 >= rhs.0 {
            Self(self.0 - rhs.0)
        } else {
            Self(KOALABEAR_P + self.0 - rhs.0)
        }
    }

    #[inline]
    pub const fn neg_fp(self) -> Self {
        if self.0 == 0 {
            Self::ZERO
        } else {
            Self(KOALABEAR_P - self.0)
        }
    }

    #[inline]
    pub const fn mul(self, rhs: Self) -> Self {
        Self((((self.0 as u128) * (rhs.0 as u128)) % (KOALABEAR_P as u128)) as u64)
    }

    #[inline]
    pub const fn pow(self, exp: u64) -> Self {
        Self(pow_mod_u64(self.0, exp, KOALABEAR_P))
    }

    #[inline]
    pub const fn inv(self) -> Option<Self> {
        if self.0 == 0 {
            None
        } else {
            Some(self.pow(KOALABEAR_P - 2))
        }
    }
}

/// Multiplies two degree `< 3` polynomials modulo `Y^3 - Y - c` over `F_p` (used at compile time
/// to verify cubic irreducibility via Rabin's criterion).
const fn cubic_mod_mul_fp(a: [u64; 3], b: [u64; 3], c: u64) -> [u64; 3] {
    let p = KOALABEAR_P;
    let d0 = mul_mod_u64(a[0], b[0], p);
    let d1 = add_mod_u64(mul_mod_u64(a[0], b[1], p), mul_mod_u64(a[1], b[0], p), p);
    let d2 = add_mod_u64(
        add_mod_u64(mul_mod_u64(a[0], b[2], p), mul_mod_u64(a[1], b[1], p), p),
        mul_mod_u64(a[2], b[0], p),
        p,
    );
    let d3 = add_mod_u64(mul_mod_u64(a[1], b[2], p), mul_mod_u64(a[2], b[1], p), p);
    let d4 = mul_mod_u64(a[2], b[2], p);

    // Y^3 == Y + c, Y^4 == Y^2 + c * Y.
    let r0 = add_mod_u64(d0, mul_mod_u64(d3, c, p), p);
    let r1 = add_mod_u64(add_mod_u64(d1, d3, p), mul_mod_u64(d4, c, p), p);
    let r2 = add_mod_u64(d2, d4, p);
    [r0, r1, r2]
}

const fn cubic_mod_pow_fp(mut base: [u64; 3], mut exp: u64, c: u64) -> [u64; 3] {
    let mut acc = [1u64, 0, 0];
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = cubic_mod_mul_fp(acc, base, c);
        }
        base = cubic_mod_mul_fp(base, base, c);
        exp >>= 1;
    }
    acc
}

/// Pure-integer Rabin irreducibility test for `g(Y) = Y^3 - Y - c` over `F_p`:
/// since `deg(g) = 3` is prime, `g` is irreducible over `F_p` iff `gcd(Y^p - Y, g(Y)) = 1`
/// and `Y^(p^3) == Y (mod g(Y))`.
pub const fn is_cubic_irreducible_over_koalabear(c: u64) -> bool {
    let p = KOALABEAR_P;
    let yp = cubic_mod_pow_fp([0, 1, 0], p, c);
    // diff = Y^p - Y mod g(Y)
    let diff = [yp[0], sub_mod_u64(yp[1], 1, p), yp[2]];
    if diff[0] == 0 && diff[1] == 0 && diff[2] == 0 {
        return false;
    }

    // Check gcd(diff, Y^3 - Y - c) == 1 via Euclidean division in F_p[Y].
    let neg_c = sub_mod_u64(0, c % p, p);
    let neg_1 = p - 1;
    let mut r0 = [neg_c, neg_1, 0, 1u64];
    let mut r1 = [diff[0], diff[1], diff[2], 0u64];

    loop {
        let mut d1_opt: Option<usize> = None;
        let mut i = 4;
        while i > 0 {
            i -= 1;
            if r1[i] != 0 {
                d1_opt = Some(i);
                break;
            }
        }
        let Some(d1) = d1_opt else {
            return false;
        };
        if d1 == 0 {
            break;
        }
        let lc_inv = pow_mod_u64(r1[d1], p - 2, p);
        loop {
            let mut d0_opt: Option<usize> = None;
            let mut j = 4;
            while j > 0 {
                j -= 1;
                if r0[j] != 0 {
                    d0_opt = Some(j);
                    break;
                }
            }
            let Some(d0) = d0_opt else {
                break;
            };
            if d0 < d1 {
                break;
            }
            let shift = d0 - d1;
            let factor = mul_mod_u64(r0[d0], lc_inv, p);
            let mut k = 0;
            while k <= d1 {
                let sub_t = mul_mod_u64(factor, r1[k], p);
                r0[k + shift] = sub_mod_u64(r0[k + shift], sub_t, p);
                k += 1;
            }
        }
        let tmp = r0;
        r0 = r1;
        r1 = tmp;
    }

    // Verify Frobenius closure: Y^(p^3) == ((Y^p)^p)^p == Y mod g(Y).
    let yp2 = cubic_mod_AddFrob_pow(yp, p, c);
    let yp3 = cubic_mod_AddFrob_pow(yp2, p, c);
    yp3[0] == 0 && yp3[1] == 1 && yp3[2] == 0
}

#[allow(non_snake_case)]
const fn cubic_mod_AddFrob_pow(poly: [u64; 3], exp: u64, c: u64) -> [u64; 3] {
    cubic_mod_pow_fp(poly, exp, c)
}

const fn select_koalabear_cubic_c() -> u64 {
    let mut c = 1u64;
    while c < 64 {
        if is_cubic_irreducible_over_koalabear(c) {
            return c;
        }
        c += 1;
    }
    panic!("no irreducible cubic found");
}

/// Compile-time Rabin-certified constant `c` such that `Y^3 - Y - KOALABEAR_CUBIC_C` is
/// irreducible over `F_p` (and hence over `Fp4` since `gcd(3, 4) = 1`).
pub const KOALABEAR_CUBIC_C: u64 = select_koalabear_cubic_c();

/// Quartic extension field `Fp4 = F_p[u] / (u^4 - 3)` (`|Fp4| = p^4 > 2^123`).
/// Irreducible over `F_p` because `3` is a primitive root mod `p` and `(-3 / p) = -1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Fp4(pub [Fp; 4]);

impl Fp4 {
    pub const ZERO: Self = Self([Fp::ZERO; 4]);
    pub const ONE: Self = Self([Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
    pub const NONRESIDUE_U4: Fp = Fp(3);

    #[inline]
    pub const fn from_fp(x: Fp) -> Self {
        Self([x, Fp::ZERO, Fp::ZERO, Fp::ZERO])
    }

    #[inline]
    pub const fn add(self, rhs: Self) -> Self {
        Self([
            self.0[0].add(rhs.0[0]),
            self.0[1].add(rhs.0[1]),
            self.0[2].add(rhs.0[2]),
            self.0[3].add(rhs.0[3]),
        ])
    }

    #[inline]
    pub const fn sub(self, rhs: Self) -> Self {
        Self([
            self.0[0].sub(rhs.0[0]),
            self.0[1].sub(rhs.0[1]),
            self.0[2].sub(rhs.0[2]),
            self.0[3].sub(rhs.0[3]),
        ])
    }

    #[inline]
    pub const fn neg_ext(self) -> Self {
        Self([
            self.0[0].neg_fp(),
            self.0[1].neg_fp(),
            self.0[2].neg_fp(),
            self.0[3].neg_fp(),
        ])
    }

    #[inline]
    pub const fn scale_fp(self, s: Fp) -> Self {
        Self([
            self.0[0].mul(s),
            self.0[1].mul(s),
            self.0[2].mul(s),
            self.0[3].mul(s),
        ])
    }

    /// Multiplication in `F_p[u] / (u^4 - 3)`.
    #[inline]
    pub const fn mul(self, rhs: Self) -> Self {
        let a = self.0;
        let b = rhs.0;
        let w = Self::NONRESIDUE_U4;

        // c0 = a0*b0 + 3*(a1*b3 + a2*b2 + a3*b1)
        let t0 = a[1].mul(b[3]).add(a[2].mul(b[2])).add(a[3].mul(b[1]));
        let c0 = a[0].mul(b[0]).add(w.mul(t0));

        // c1 = a0*b1 + a1*b0 + 3*(a2*b3 + a3*b2)
        let t1 = a[2].mul(b[3]).add(a[3].mul(b[2]));
        let c1 = a[0].mul(b[1]).add(a[1].mul(b[0])).add(w.mul(t1));

        // c2 = a0*b2 + a1*b1 + a2*b0 + 3*(a3*b3)
        let c2 = a[0]
            .mul(b[2])
            .add(a[1].mul(b[1]))
            .add(a[2].mul(b[0]))
            .add(w.mul(a[3].mul(b[3])));

        // c3 = a0*b3 + a1*b2 + a2*b1 + a3*b0
        let c3 = a[0]
            .mul(b[3])
            .add(a[1].mul(b[2]))
            .add(a[2].mul(b[1]))
            .add(a[3].mul(b[0]));

        Self([c0, c1, c2, c3])
    }

    /// Multiplicative inverse in `Fp4` via quadratic-over-quadratic norm tower
    /// `Fp4 = Fp2[u] / (u^2 - w)` where `w = u^2`, `w^2 = 3`:
    /// write `self = (a0 + a2 w) + (a1 + a3 w) u = A + B u`, conjugate `A - B u`,
    /// norm `N = A^2 - w B^2 in Fp[w]/(w^2 - 3)`.
    pub const fn inv(self) -> Option<Self> {
        if self.0[0].0 == 0 && self.0[1].0 == 0 && self.0[2].0 == 0 && self.0[3].0 == 0 {
            return None;
        }
        let a0 = self.0[0];
        let a1 = self.0[1];
        let a2 = self.0[2];
        let a3 = self.0[3];
        let three = Fp(3);

        // A = (a0, a2), B = (a1, a3) in Fp2 = Fp[w]/(w^2 - 3)
        let aa0 = a0.mul(a0).add(three.mul(a2.mul(a2)));
        let aa1 = a0.mul(a2).add(a2.mul(a0));

        let bb0 = a1.mul(a1).add(three.mul(a3.mul(a3)));
        let bb1 = a1.mul(a3).add(a3.mul(a1));

        // w * B^2 = w * (bb0 + bb1 w) = 3 * bb1 + bb0 w
        let n0 = aa0.sub(three.mul(bb1));
        let n1 = aa1.sub(bb0);

        // Invert N = n0 + n1 w in Fp[w]/(w^2 - 3): norm_fp = n0^2 - 3 * n1^2
        let norm_fp = n0.mul(n0).sub(three.mul(n1.mul(n1)));
        let Some(norm_inv) = norm_fp.inv() else {
            return None;
        };
        let n_inv0 = n0.mul(norm_inv);
        let n_inv1 = n1.neg_fp().mul(norm_inv);

        // Multiply (A - B u) by (n_inv0 + n_inv1 w):
        // even part: (a0 + a2 w) * (n_inv0 + n_inv1 w)
        let r0 = a0.mul(n_inv0).add(three.mul(a2.mul(n_inv1)));
        let r2 = a0.mul(n_inv1).add(a2.mul(n_inv0));

        // odd part: -(a1 + a3 w) * (n_inv0 + n_inv1 w)
        let neg_b0 = a1.neg_fp();
        let neg_b1 = a3.neg_fp();
        let r1 = neg_b0.mul(n_inv0).add(three.mul(neg_b1.mul(n_inv1)));
        let r3 = neg_b0.mul(n_inv1).add(neg_b1.mul(n_inv0));

        Some(Self([r0, r1, r2, r3]))
    }

    /// Binary exponentiation in `Fp4`.
    pub const fn pow_u64(mut self, mut exp: u64) -> Self {
        let mut acc = Self::ONE;
        while exp > 0 {
            if (exp & 1) == 1 {
                acc = acc.mul(self);
            }
            self = self.mul(self);
            exp >>= 1;
        }
        acc
    }
}

/// Degree-12 extension field `Fp12 = Fp4[v] / (v^3 - v - KOALABEAR_CUBIC_C)`
/// (`|Fp12| = 2,130,706,433^12 > 2^372`), matching `ArcheLat.Bridge.northstar_koalabear_ext12_bridge_cert`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Fp12(pub [Fp4; 3]);

impl Fp12 {
    pub const ZERO: Self = Self([Fp4::ZERO; 3]);
    pub const ONE: Self = Self([Fp4::ONE, Fp4::ZERO, Fp4::ZERO]);

    #[inline]
    pub const fn from_fp(x: Fp) -> Self {
        Self([Fp4::from_fp(x), Fp4::ZERO, Fp4::ZERO])
    }

    #[inline]
    pub const fn from_fp4(x: Fp4) -> Self {
        Self([x, Fp4::ZERO, Fp4::ZERO])
    }

    #[inline]
    pub const fn add(self, rhs: Self) -> Self {
        Self([
            self.0[0].add(rhs.0[0]),
            self.0[1].add(rhs.0[1]),
            self.0[2].add(rhs.0[2]),
        ])
    }

    #[inline]
    pub const fn sub(self, rhs: Self) -> Self {
        Self([
            self.0[0].sub(rhs.0[0]),
            self.0[1].sub(rhs.0[1]),
            self.0[2].sub(rhs.0[2]),
        ])
    }

    #[inline]
    pub const fn neg_ext(self) -> Self {
        Self([
            self.0[0].neg_ext(),
            self.0[1].neg_ext(),
            self.0[2].neg_ext(),
        ])
    }

    #[inline]
    pub const fn scale_fp(self, s: Fp) -> Self {
        Self([
            self.0[0].scale_fp(s),
            self.0[1].scale_fp(s),
            self.0[2].scale_fp(s),
        ])
    }

    /// Multiplication in `Fp4[v] / (v^3 - v - c)` (`v^3 = v + c`, `v^4 = v^2 + c * v`).
    #[inline]
    pub const fn mul(self, rhs: Self) -> Self {
        let a = self.0;
        let b = rhs.0;
        let c = Fp(KOALABEAR_CUBIC_C);

        let d0 = a[0].mul(b[0]);
        let d1 = a[0].mul(b[1]).add(a[1].mul(b[0]));
        let d2 = a[0].mul(b[2]).add(a[1].mul(b[1])).add(a[2].mul(b[0]));
        let d3 = a[1].mul(b[2]).add(a[2].mul(b[1]));
        let d4 = a[2].mul(b[2]);

        let r0 = d0.add(d3.scale_fp(c));
        let r1 = d1.add(d3).add(d4.scale_fp(c));
        let r2 = d2.add(d4);
        Self([r0, r1, r2])
    }

    /// Exact cofactor / Cramer's-rule inverse in `Fp4[v] / (v^3 - v - c)`.
    /// Multiplication by `a0 + a1 v + a2 v^2` in basis `(1, v, v^2)` has columns:
    /// - col 0 (`* 1`): `[a0, a1, a2]`
    /// - col 1 (`* v`): `[c * a2, a0 + a2, a1]`
    /// - col 2 (`* v^2`): `[c * a1, c * a2 + a1, a0 + a2]`
    pub const fn inv(self) -> Option<Self> {
        let a0 = self.0[0];
        let a1 = self.0[1];
        let a2 = self.0[2];
        if a0.0[0].0 == 0
            && a0.0[1].0 == 0
            && a0.0[2].0 == 0
            && a0.0[3].0 == 0
            && a1.0[0].0 == 0
            && a1.0[1].0 == 0
            && a1.0[2].0 == 0
            && a1.0[3].0 == 0
            && a2.0[0].0 == 0
            && a2.0[1].0 == 0
            && a2.0[2].0 == 0
            && a2.0[3].0 == 0
        {
            return None;
        }
        let c = Fp(KOALABEAR_CUBIC_C);

        let m00 = a0;
        let m10 = a1;
        let m20 = a2;

        let m01 = a2.scale_fp(c);
        let m11 = a0.add(a2);
        let m21 = a1;

        let m02 = a1.scale_fp(c);
        let m12 = a2.scale_fp(c).add(a1);
        let m22 = a0.add(a2);

        // First column of adjugate(M) = [C_00, C_01, C_02]^T where C_0j = (-1)^j minor(0, j)
        // Wait: M * inv_vec = [1, 0, 0]^T => inv_vec_i = adj(M)_{i, 0} / det(M) = C_{0, i} / det(M).
        let cof00 = m11.mul(m22).sub(m12.mul(m21));
        let cof01 = m12.mul(m20).sub(m10.mul(m22));
        let cof02 = m10.mul(m21).sub(m11.mul(m20));

        let det = m00
            .mul(cof00)
            .add(m01.mul(cof01))
            .add(m02.mul(cof02));
        let Some(det_inv) = det.inv() else {
            return None;
        };

        Some(Self([
            cof00.mul(det_inv),
            cof01.mul(det_inv),
            cof02.mul(det_inv),
        ]))
    }

    /// Binary exponentiation in `Fp12`.
    pub const fn pow_u64(mut self, mut exp: u64) -> Self {
        let mut acc = Self::ONE;
        while exp > 0 {
            if (exp & 1) == 1 {
                acc = acc.mul(self);
            }
            self = self.mul(self);
            exp >>= 1;
        }
        acc
    }
}

/// Extension-field abstraction over KoalaBear `F_p` implemented by both `Fp4` (`F_{p^4}`)
/// and `Fp12` (`F_{p^{12}}`).
pub trait KoalaExtField: Copy + Clone + PartialEq + Eq + core::fmt::Debug + Default {
    const ZERO: Self;
    const ONE: Self;

    fn from_fp(x: Fp) -> Self;
    fn add_e(self, rhs: Self) -> Self;
    fn sub_e(self, rhs: Self) -> Self;
    fn neg_e(self) -> Self;
    fn mul_e(self, rhs: Self) -> Self;
    fn scale_fp_e(self, s: Fp) -> Self;
    fn inv_e(self) -> Option<Self>;
    fn sample_from_xof(xof: &mut Shake256Xof) -> Self;

    #[inline]
    fn pow_e(mut self, mut exp: u64) -> Self {
        let mut acc = Self::ONE;
        while exp > 0 {
            if (exp & 1) == 1 {
                acc = acc.mul_e(self);
            }
            self = self.mul_e(self);
            exp >>= 1;
        }
        acc
    }
}

#[inline]
fn sample_fp_from_xof(xof: &mut Shake256Xof) -> Fp {
    loop {
        let v = xof.next_u64() & 0x7FFF_FFFF;
        if v < KOALABEAR_P {
            return Fp(v);
        }
    }
}

impl KoalaExtField for Fp4 {
    const ZERO: Self = Self::ZERO;
    const ONE: Self = Self::ONE;

    #[inline]
    fn from_fp(x: Fp) -> Self {
        Self::from_fp(x)
    }
    #[inline]
    fn add_e(self, rhs: Self) -> Self {
        self.add(rhs)
    }
    #[inline]
    fn sub_e(self, rhs: Self) -> Self {
        self.sub(rhs)
    }
    #[inline]
    fn neg_e(self) -> Self {
        self.neg_ext()
    }
    #[inline]
    fn mul_e(self, rhs: Self) -> Self {
        self.mul(rhs)
    }
    #[inline]
    fn scale_fp_e(self, s: Fp) -> Self {
        self.scale_fp(s)
    }
    #[inline]
    fn inv_e(self) -> Option<Self> {
        self.inv()
    }
    fn sample_from_xof(xof: &mut Shake256Xof) -> Self {
        Self([
            sample_fp_from_xof(xof),
            sample_fp_from_xof(xof),
            sample_fp_from_xof(xof),
            sample_fp_from_xof(xof),
        ])
    }
}

impl KoalaExtField for Fp12 {
    const ZERO: Self = Self::ZERO;
    const ONE: Self = Self::ONE;

    #[inline]
    fn from_fp(x: Fp) -> Self {
        Self::from_fp(x)
    }
    #[inline]
    fn add_e(self, rhs: Self) -> Self {
        self.add(rhs)
    }
    #[inline]
    fn sub_e(self, rhs: Self) -> Self {
        self.sub(rhs)
    }
    #[inline]
    fn neg_e(self) -> Self {
        self.neg_ext()
    }
    #[inline]
    fn mul_e(self, rhs: Self) -> Self {
        self.mul(rhs)
    }
    #[inline]
    fn scale_fp_e(self, s: Fp) -> Self {
        self.scale_fp(s)
    }
    #[inline]
    fn inv_e(self) -> Option<Self> {
        self.inv()
    }
    fn sample_from_xof(xof: &mut Shake256Xof) -> Self {
        Self([
            Fp4::sample_from_xof(xof),
            Fp4::sample_from_xof(xof),
            Fp4::sample_from_xof(xof),
        ])
    }
}

/// Deterministic challenge sampler over `Fp4` or `Fp12` from a byte seed.
pub fn sample_ext_challenge<E: KoalaExtField>(label: &[u8], seed: &[u8]) -> E {
    let mut xof = Shake256Xof::new();
    xof.absorb(b"ARCHE-LAT-v1-NORTHSTAR:");
    xof.absorb(label);
    xof.absorb(seed);
    xof.finalize();
    E::sample_from_xof(&mut xof)
}

/// Canonical primitive `2N`-th root of unity `psi in F_p` (`psi^N == -1`, `omega = psi^2` of
/// exact order `N`) for any power-of-two `1 <= N <= 2^23`.
pub const fn koalabear_psi(n: usize) -> Fp {
    assert!(n >= 1 && n.is_power_of_two(), "N must be a power of two");
    let two_n = (2 * n) as u64;
    assert!((KOALABEAR_P - 1) % two_n == 0, "2N must divide p - 1");
    Fp(3).pow((KOALABEAR_P - 1) / two_n)
}

/// Primitive `M`-th root of unity `omega_M in F_p` (`omega_M^M == 1`) for power-of-two `M <= 2^24`.
pub const fn koalabear_omega(m: usize) -> Fp {
    assert!(m >= 1 && m.is_power_of_two(), "M must be a power of two");
    let m64 = m as u64;
    assert!((KOALABEAR_P - 1) % m64 == 0, "M must divide p - 1");
    Fp(3).pow((KOALABEAR_P - 1) / m64)
}

#[inline]
fn bit_reverse_permute<T: Copy>(a: &mut [T]) {
    let n = a.len();
    let mut j = 0usize;
    let mut i = 1usize;
    while i < n {
        let mut bit = n >> 1;
        while (j & bit) != 0 {
            j ^= bit;
            bit >>= 1;
        }
        j ^= bit;
        if i < j {
            let tmp = a[i];
            a[i] = a[j];
            a[j] = tmp;
        }
        i += 1;
    }
}

/// In-place radix-2 Cooley-Tukey cyclic NTT over `F_p`: computes `out[j] = sum_{i < M} a[i] * omega^{i * j}`.
pub fn cyclic_ntt_fp_in_place(a: &mut [Fp], omega: Fp) {
    let n = a.len();
    assert!(n.is_power_of_two(), "NTT size must be a power of two");
    if n <= 1 {
        return;
    }
    bit_reverse_permute(a);
    let mut len = 2usize;
    while len <= n {
        let step = (n / len) as u64;
        let w_len = omega.pow(step);
        let half = len / 2;
        let mut start = 0usize;
        while start < n {
            let mut w = Fp::ONE;
            let mut k = 0usize;
            while k < half {
                let u = a[start + k];
                let v = a[start + k + half].mul(w);
                a[start + k] = u.add(v);
                a[start + k + half] = u.sub(v);
                w = w.mul(w_len);
                k += 1;
            }
            start += len;
        }
        len <<= 1;
    }
}

/// In-place inverse cyclic NTT over `F_p`: interpolates `g` on `H = {omega^j : j < M}`.
pub fn cyclic_intt_fp_in_place(a: &mut [Fp], omega: Fp) {
    let n = a.len();
    if n <= 1 {
        return;
    }
    let omega_inv = omega.inv().expect("omega nonzero");
    cyclic_ntt_fp_in_place(a, omega_inv);
    let n_inv = Fp::new(n as u64).inv().expect("N invertible in F_p");
    let mut i = 0;
    while i < n {
        a[i] = a[i].mul(n_inv);
        i += 1;
    }
}

/// In-place radix-2 cyclic NTT over `E: KoalaExtField` using base-field twiddles `omega in F_p`.
pub fn cyclic_ntt_ext_in_place<E: KoalaExtField>(a: &mut [E], omega: Fp) {
    let n = a.len();
    assert!(n.is_power_of_two(), "NTT size must be a power of two");
    if n <= 1 {
        return;
    }
    bit_reverse_permute(a);
    let mut len = 2usize;
    while len <= n {
        let step = (n / len) as u64;
        let w_len = omega.pow(step);
        let half = len / 2;
        let mut start = 0usize;
        while start < n {
            let mut w = Fp::ONE;
            let mut k = 0usize;
            while k < half {
                let u = a[start + k];
                let v = a[start + k + half].scale_fp_e(w);
                a[start + k] = u.add_e(v);
                a[start + k + half] = u.sub_e(v);
                w = w.mul(w_len);
                k += 1;
            }
            start += len;
        }
        len <<= 1;
    }
}

/// In-place inverse cyclic NTT over `E: KoalaExtField`.
pub fn cyclic_intt_ext_in_place<E: KoalaExtField>(a: &mut [E], omega: Fp) {
    let n = a.len();
    if n <= 1 {
        return;
    }
    let omega_inv = omega.inv().expect("omega nonzero");
    cyclic_ntt_ext_in_place(a, omega_inv);
    let n_inv = Fp::new(n as u64).inv().expect("N invertible in F_p");
    let mut i = 0;
    while i < n {
        a[i] = a[i].scale_fp_e(n_inv);
        i += 1;
    }
}

/// Computes the exact negacyclic NTT evaluation table `g[j] = f(psi * (psi^2)^j)` in `O(N log N)`
/// time, matching `ArcheLat.Bridge.negacyclicEval`.
pub fn negacyclic_ntt_fp<const N: usize>(f_coeffs: &[Fp; N], psi: Fp) -> [Fp; N] {
    let mut out = *f_coeffs;
    let mut psi_pow = Fp::ONE;
    let mut i = 0;
    while i < N {
        out[i] = out[i].mul(psi_pow);
        psi_pow = psi_pow.mul(psi);
        i += 1;
    }
    let omega = psi.mul(psi);
    cyclic_ntt_fp_in_place(&mut out, omega);
    out
}

/// Direct reference `negacyclicEval` (`Horner` evaluation of `f` at `psi * (psi^2)^j`) used in
/// differential parity tests against `ArcheLat.Bridge.negacyclicEval`.
pub fn negacyclic_eval_direct<const N: usize>(f_coeffs: &[Fp; N], psi: Fp, j: usize) -> Fp {
    let omega = psi.mul(psi);
    let node = psi.mul(omega.pow(j as u64));
    let mut acc = Fp::ZERO;
    let mut i = N;
    while i > 0 {
        i -= 1;
        acc = acc.mul(node).add(f_coeffs[i]);
    }
    acc
}

/// Montgomery batch inversion of `N` non-zero elements in `E` using a single field inversion.
/// Entries equal to `E::ZERO` remain `E::ZERO`.
fn batch_invert_ext<E: KoalaExtField, const N: usize>(vals: &[E; N]) -> [E; N] {
    let mut prefix = [E::ONE; N];
    let mut running = E::ONE;
    let mut any_nonzero = false;
    let mut i = 0;
    while i < N {
        prefix[i] = running;
        if vals[i] != E::ZERO {
            running = running.mul_e(vals[i]);
            any_nonzero = true;
        }
        i += 1;
    }
    if !any_nonzero {
        return [E::ZERO; N];
    }
    let mut inv_running = running.inv_e().expect("running product nonzero");
    let mut out = [E::ZERO; N];
    let mut k = N;
    while k > 0 {
        k -= 1;
        if vals[k] != E::ZERO {
            out[k] = prefix[k].mul_e(inv_running);
            inv_running = inv_running.mul_e(vals[k]);
        }
    }
    out
}

/// Computes `coeffSideClaim N f psi alpha = sum_{i < N} f_i * psi^i * sum_{j < N} (alpha * omega^i)^j`
/// in `O(N)` operations with a single field inversion, matching
/// `ArcheLat.Bridge.coeffSideClaim` bit-for-bit for every `alpha in E`.
pub fn coeff_side_claim_fast<E: KoalaExtField, const N: usize>(
    f_coeffs: &[Fp; N],
    psi: Fp,
    alpha: E,
) -> E {
    let omega = psi.mul(psi);
    let alpha_pow_n = alpha.pow_e(N as u64);
    let num_common = alpha_pow_n.sub_e(E::ONE);

    let mut denoms = [E::ZERO; N];
    let mut omega_pow = Fp::ONE;
    let mut i = 0;
    while i < N {
        // alpha * omega^i - 1
        denoms[i] = alpha.scale_fp_e(omega_pow).sub_e(E::ONE);
        omega_pow = omega_pow.mul(omega);
        i += 1;
    }
    let inv_denoms = batch_invert_ext::<E, N>(&denoms);

    let n_as_ext = E::from_fp(Fp::new(N as u64));
    let mut acc = E::ZERO;
    let mut psi_pow = Fp::ONE;
    i = 0;
    while i < N {
        let geom_sum = if denoms[i] == E::ZERO {
            // alpha * omega^i == 1 => sum_{j < N} 1^j = N
            n_as_ext
        } else {
            num_common.mul_e(inv_denoms[i])
        };
        let weight = geom_sum.scale_fp_e(psi_pow);
        acc = acc.add_e(weight.scale_fp_e(f_coeffs[i]));
        psi_pow = psi_pow.mul(psi);
        i += 1;
    }
    acc
}

/// Computes `nttSideClaim g alpha = sum_{j < N} alpha^j * g_j` in `O(N)` time,
/// matching `ArcheLat.Bridge.nttSideClaim`.
pub fn ntt_side_claim<E: KoalaExtField, const N: usize>(g_ntt: &[Fp; N], alpha: E) -> E {
    let mut acc = E::ZERO;
    let mut alpha_pow = E::ONE;
    let mut j = 0;
    while j < N {
        acc = acc.add_e(alpha_pow.scale_fp_e(g_ntt[j]));
        alpha_pow = alpha_pow.mul_e(alpha);
        j += 1;
    }
    acc
}

/// Evaluates `discrepancyPoly f g psi` at `alpha`:
/// `D(alpha) = sum_{j < N} (negacyclicEval(f, psi, j) - g_j) * alpha^j`,
/// matching `ArcheLat.Bridge.discrepancyPoly`.
pub fn eval_discrepancy_poly<E: KoalaExtField, const N: usize>(
    f_coeffs: &[Fp; N],
    g_ntt: &[Fp; N],
    psi: Fp,
    alpha: E,
) -> E {
    let true_ntt = negacyclic_ntt_fp::<N>(f_coeffs, psi);
    let mut acc = E::ZERO;
    let mut alpha_pow = E::ONE;
    let mut j = 0;
    while j < N {
        let diff = true_ntt[j].sub(g_ntt[j]);
        acc = acc.add_e(alpha_pow.scale_fp_e(diff));
        alpha_pow = alpha_pow.mul_e(alpha);
        j += 1;
    }
    acc
}

/// Northstar univariate sumcheck proof transcript over extension field `E` (`Fp4` or `Fp12`):
/// witnesses `P_alpha(X) = X * R(X) + (X^N - 1) * Q(X)` with `deg(R) < N - 1` (`r_poly[N - 1] == 0`)
/// and `deg(Q) < N - 1` (`q_poly[N - 1] == 0`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NorthstarProof<E: KoalaExtField, const N: usize> {
    pub coeff_claim: E,
    pub ntt_claim: E,
    pub r_poly: [E; N],
    pub q_poly: [E; N],
}

/// Executes the `O(N log N)` Northstar Univariate Negacyclic Coeff <-> NTT Sumcheck Prover
/// (`TWO_N` must equal `2 * N`).
/// Returns `None` if the honest zero-sum remainder condition `rem(0) == 0` fails.
pub fn northstar_prove<E: KoalaExtField, const N: usize, const TWO_N: usize>(
    f_coeffs: &[Fp; N],
    g_ntt: &[Fp; N],
    alpha: E,
) -> Option<NorthstarProof<E, N>> {
    assert!(N >= 2 && N.is_power_of_two(), "N must be a power of two >= 2");
    assert_eq!(TWO_N, 2 * N, "TWO_N must equal 2 * N");

    let psi = koalabear_psi(N);
    let omega = psi.mul(psi);

    // 1. Interpolate g_hat(X) in F_p[X]_{< N} on H = {omega^j}.
    let mut g_hat_fp = *g_ntt;
    cyclic_intt_fp_in_place(&mut g_hat_fp, omega);

    // 2. Interpolate sigma_alpha(X) in E[X]_{< N} on H = {omega^j}.
    let mut sigma_alpha = [E::ZERO; N];
    let mut alpha_pow = E::ONE;
    let mut j = 0;
    while j < N {
        sigma_alpha[j] = alpha_pow;
        alpha_pow = alpha_pow.mul_e(alpha);
        j += 1;
    }
    cyclic_intt_ext_in_place(&mut sigma_alpha, omega);

    // 3. Compute dual coefficient-side and NTT-side claims.
    let coeff_claim = coeff_side_claim_fast::<E, N>(f_coeffs, psi, alpha);
    let ntt_claim = ntt_side_claim::<E, N>(g_ntt, alpha);

    // 4. Multiply sigma_alpha(X) * g_hat(X) in E[X] via length-2N cyclic NTT.
    let omega_2n = koalabear_omega(TWO_N);
    let mut lhs_2n = [E::ZERO; TWO_N];
    let mut rhs_2n = [Fp::ZERO; TWO_N];
    let mut i = 0;
    while i < N {
        lhs_2n[i] = sigma_alpha[i];
        rhs_2n[i] = g_hat_fp[i];
        i += 1;
    }
    cyclic_ntt_ext_in_place(&mut lhs_2n, omega_2n);
    cyclic_ntt_fp_in_place(&mut rhs_2n, omega_2n);
    let mut k = 0;
    while k < TWO_N {
        lhs_2n[k] = lhs_2n[k].scale_fp_e(rhs_2n[k]);
        k += 1;
    }
    cyclic_intt_ext_in_place(&mut lhs_2n, omega_2n);

    // Subtract C(coeff_claim * N^{-1}) to form P_alpha(X).
    let n_inv = Fp::new(N as u64).inv().expect("N invertible");
    lhs_2n[0] = lhs_2n[0].sub_e(coeff_claim.scale_fp_e(n_inv));

    // 5. Divide P_alpha(X) by (X^N - 1):
    //    Q(X) = sum_{m=0}^{N-1} lhs_2n[N + m] X^m,
    //    rem(X) = sum_{m=0}^{N-1} (lhs_2n[m] + lhs_2n[N + m]) X^m.
    let mut q_poly = [E::ZERO; N];
    let mut rem_poly = [E::ZERO; N];
    let mut m = 0;
    while m < N {
        q_poly[m] = lhs_2n[N + m];
        rem_poly[m] = lhs_2n[m].add_e(lhs_2n[N + m]);
        m += 1;
    }
    if rem_poly[0] != E::ZERO {
        return None;
    }

    let mut r_poly = [E::ZERO; N];
    let mut r_idx = 0;
    while r_idx < N - 1 {
        r_poly[r_idx] = rem_poly[r_idx + 1];
        r_idx += 1;
    }
    // Enforce deg(R) < N - 1: r_poly[N - 1] = 0.
    r_poly[N - 1] = E::ZERO;

    Some(NorthstarProof {
        coeff_claim,
        ntt_claim,
        r_poly,
        q_poly,
    })
}

#[inline]
fn eval_ext_poly<E: KoalaExtField, const N: usize>(coeffs: &[E; N], x: E) -> E {
    let mut acc = E::ZERO;
    let mut i = N;
    while i > 0 {
        i -= 1;
        acc = acc.mul_e(x).add_e(coeffs[i]);
    }
    acc
}

/// Succinct `O(N)` Northstar Verifier (zero NTT transforms, single batch field inversion):
/// 1. Enforces the strict Aurora degree bound `deg(R) < N - 1` (`r_poly[N - 1] == 0`) and
///    `deg(Q) < N - 1` (`q_poly[N - 1] == 0`),
/// 2. Recomputes `coeffSideClaim(N, f, psi, alpha)` and `nttSideClaim(g, alpha)` and verifies
///    their equality with the transcript claims, and
/// 3. Evaluates `sigma_alpha(beta)` and `g_hat(beta)` directly via cyclic-subgroup Barycentric
///    Lagrange interpolation at `beta in E` and verifies:
///    `sigma_alpha(beta) * g_hat(beta) - coeff_claim * N^{-1} == beta * R(beta) + (beta^N - 1) * Q(beta)`.
pub fn northstar_verify_succinct<E: KoalaExtField, const N: usize>(
    f_coeffs: &[Fp; N],
    g_ntt: &[Fp; N],
    alpha: E,
    beta: E,
    proof: &NorthstarProof<E, N>,
) -> bool {
    if N < 2 || !N.is_power_of_two() {
        return false;
    }
    // Strict Aurora degree bound: R in degreeLT F (N - 1) and Q in degreeLT F (N - 1).
    if proof.r_poly[N - 1] != E::ZERO || proof.q_poly[N - 1] != E::ZERO {
        return false;
    }

    let psi = koalabear_psi(N);
    let omega = psi.mul(psi);

    let expected_coeff_claim = coeff_side_claim_fast::<E, N>(f_coeffs, psi, alpha);
    let expected_ntt_claim = ntt_side_claim::<E, N>(g_ntt, alpha);
    if proof.coeff_claim != expected_coeff_claim
        || proof.ntt_claim != expected_ntt_claim
        || expected_coeff_claim != expected_ntt_claim
    {
        return false;
    }

    // Evaluate sigma_alpha(beta) and g_hat(beta) on H = {omega^j} via Barycentric Lagrange formula:
    // L_j(beta) = ((beta^N - 1) / N) * omega^j / (beta - omega^j) when beta not in H.
    let mut diffs = [E::ZERO; N];
    let mut omega_pows = [Fp::ONE; N];
    let mut hit_node: Option<usize> = None;
    let mut cur_w = Fp::ONE;
    let mut j = 0;
    while j < N {
        omega_pows[j] = cur_w;
        let d = beta.sub_e(E::from_fp(cur_w));
        if d == E::ZERO {
            hit_node = Some(j);
        }
        diffs[j] = d;
        cur_w = cur_w.mul(omega);
        j += 1;
    }

    let n_inv = Fp::new(N as u64).inv().expect("N invertible");
    let beta_pow_n_minus_1 = beta.pow_e(N as u64).sub_e(E::ONE);

    let (sigma_at_beta, g_hat_at_beta) = if let Some(idx) = hit_node {
        (alpha.pow_e(idx as u64), E::from_fp(g_ntt[idx]))
    } else {
        let inv_diffs = batch_invert_ext::<E, N>(&diffs);
        let scale = beta_pow_n_minus_1.scale_fp_e(n_inv);
        let mut sum_sigma = E::ZERO;
        let mut sum_g = E::ZERO;
        let mut alpha_pow = E::ONE;
        let mut k = 0;
        while k < N {
            // kernel_k = omega^k / (beta - omega^k)
            let kernel_k = inv_diffs[k].scale_fp_e(omega_pows[k]);
            sum_sigma = sum_sigma.add_e(alpha_pow.mul_e(kernel_k));
            sum_g = sum_g.add_e(kernel_k.scale_fp_e(g_ntt[k]));
            alpha_pow = alpha_pow.mul_e(alpha);
            k += 1;
        }
        (scale.mul_e(sum_sigma), scale.mul_e(sum_g))
    };

    let lhs = sigma_at_beta
        .mul_e(g_hat_at_beta)
        .sub_e(expected_coeff_claim.scale_fp_e(n_inv));

    let r_at_beta = eval_ext_poly::<E, N>(&proof.r_poly, beta);
    let q_at_beta = eval_ext_poly::<E, N>(&proof.q_poly, beta);
    let rhs = beta
        .mul_e(r_at_beta)
        .add_e(beta_pow_n_minus_1.mul_e(q_at_beta));

    lhs == rhs
}

/// Evaluates `X * R(X) + (X^N - 1) * Q(X)` against `sigma_alpha(X) * g_hat(X) - coeff_claim * N^{-1}`
/// across all `2N` coefficients (`TWO_N == 2 * N`), providing exact polynomial-level verification
/// matching `ArcheLat.Bridge.northstar_univariate_sumcheck_completeness`.
pub fn northstar_verify_polynomial_identity<E: KoalaExtField, const N: usize, const TWO_N: usize>(
    f_coeffs: &[Fp; N],
    g_ntt: &[Fp; N],
    alpha: E,
    proof: &NorthstarProof<E, N>,
) -> bool {
    assert_eq!(TWO_N, 2 * N, "TWO_N must equal 2 * N");
    if proof.r_poly[N - 1] != E::ZERO || proof.q_poly[N - 1] != E::ZERO {
        return false;
    }

    let psi = koalabear_psi(N);
    let omega = psi.mul(psi);
    let expected_coeff_claim = coeff_side_claim_fast::<E, N>(f_coeffs, psi, alpha);
    let n_inv = Fp::new(N as u64).inv().expect("N invertible");

    let mut g_hat_fp = *g_ntt;
    cyclic_intt_fp_in_place(&mut g_hat_fp, omega);

    let mut sigma_alpha = [E::ZERO; N];
    let mut alpha_pow = E::ONE;
    let mut j = 0;
    while j < N {
        sigma_alpha[j] = alpha_pow;
        alpha_pow = alpha_pow.mul_e(alpha);
        j += 1;
    }
    cyclic_intt_ext_in_place(&mut sigma_alpha, omega);

    let omega_2n = koalabear_omega(TWO_N);
    let mut lhs_2n = [E::ZERO; TWO_N];
    let mut rhs_ntt = [Fp::ZERO; TWO_N];
    let mut i = 0;
    while i < N {
        lhs_2n[i] = sigma_alpha[i];
        rhs_ntt[i] = g_hat_fp[i];
        i += 1;
    }
    cyclic_ntt_ext_in_place(&mut lhs_2n, omega_2n);
    cyclic_ntt_fp_in_place(&mut rhs_ntt, omega_2n);
    let mut k = 0;
    while k < TWO_N {
        lhs_2n[k] = lhs_2n[k].scale_fp_e(rhs_ntt[k]);
        k += 1;
    }
    cyclic_intt_ext_in_place(&mut lhs_2n, omega_2n);
    lhs_2n[0] = lhs_2n[0].sub_e(expected_coeff_claim.scale_fp_e(n_inv));

    // Construct rhs_poly(X) = X * R(X) + (X^N - 1) * Q(X) of degree < 2N.
    let mut decomp_2n = [E::ZERO; TWO_N];
    let mut m = 0;
    while m < N - 1 {
        // + X * R(X)
        decomp_2n[m + 1] = decomp_2n[m + 1].add_e(proof.r_poly[m]);
        m += 1;
    }
    m = 0;
    while m < N {
        // - Q(X) + X^N * Q(X)
        decomp_2n[m] = decomp_2n[m].sub_e(proof.q_poly[m]);
        decomp_2n[N + m] = decomp_2n[N + m].add_e(proof.q_poly[m]);
        m += 1;
    }

    lhs_2n == decomp_2n
}
