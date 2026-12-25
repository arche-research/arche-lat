// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! Complete executable `Northstar` Univariate Negacyclic Coefficient <-> NTT Sumcheck Prover &
//! Verifier over KoalaBear `p = 2,130,706,433` and its Rabin-certified degree-4 (`Fp4`) and
//! degree-12 (`Fp12`) extension fields, matching `ArcheLat/Bridge/NorthstarNegacyclic.lean`.
//!
//! All `Fp` arithmetic (`new`, `add`, `sub`, `neg_fp`, `mul`) uses branchless `black_box`-guarded
//! arithmetic bitmasks and division-free Barrett modular reduction, free of hardware `DIV`
//! instructions.

use core::hint::black_box;

use crate::challenges::Shake256Xof;
use crate::ring::{
    add_mod_u64, barrett_mu_u128, barrett_reduce_koalabear, barrett_reduce_u128_with_mu_const,
    mul_mod_u64, pow_mod_u64, sub_mod_u64,
};
use crate::KOALABEAR_P;

/// Element of the 31-bit KoalaBear prime field `F_p` (`p = 2^31 - 2^24 + 1 = 2,130,706,433`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Fp(pub u64);

impl Fp {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    /// Returns `true` iff `self.0 < KOALABEAR_P` (strictly canonical representative).
    #[inline]
    pub const fn is_canonical(self) -> bool {
        self.0 < KOALABEAR_P
    }

    /// Constructs an `Fp` from a raw `u64` only if `v < KOALABEAR_P`.
    #[inline]
    pub const fn from_raw_checked(v: u64) -> Option<Self> {
        if v < KOALABEAR_P {
            Some(Self(v))
        } else {
            None
        }
    }

    /// Canonically reduces `v` modulo `KOALABEAR_P` via division-free Barrett reduction for all `u64`.
    #[inline]
    pub const fn new(v: u64) -> Self {
        if v < (1u64 << 63) {
            Self(barrett_reduce_koalabear(v))
        } else {
            Self(barrett_reduce_u128_with_mu_const(
                v as u128,
                KOALABEAR_P,
                barrett_mu_u128(KOALABEAR_P),
            ))
        }
    }

    /// Branchless modular addition in `F_p` shielded by `core::hint::black_box`
    /// (enforcing canonical `< KOALABEAR_P` operands).
    #[inline]
    pub fn add(self, rhs: Self) -> Self {
        assert!(
            self.is_canonical() && rhs.is_canonical(),
            "Fp::add requires canonical operands < KOALABEAR_P"
        );
        let s = self.0.wrapping_add(rhs.0);
        let diff = s.wrapping_sub(KOALABEAR_P);
        let borrow_mask = black_box(((diff as i64) >> 63) as u64);
        Self(diff.wrapping_add(KOALABEAR_P & borrow_mask))
    }

    /// Branchless modular subtraction in `F_p` shielded by `core::hint::black_box`
    /// (enforcing canonical `< KOALABEAR_P` operands).
    #[inline]
    pub fn sub(self, rhs: Self) -> Self {
        assert!(
            self.is_canonical() && rhs.is_canonical(),
            "Fp::sub requires canonical operands < KOALABEAR_P"
        );
        let diff = self.0.wrapping_sub(rhs.0);
        let borrow_mask = black_box(((diff as i64) >> 63) as u64);
        Self(diff.wrapping_add(KOALABEAR_P & borrow_mask))
    }

    /// Branchless modular negation in `F_p` shielded by `core::hint::black_box`
    /// (enforcing canonical `< KOALABEAR_P` operand).
    #[inline]
    pub fn neg_fp(self) -> Self {
        assert!(
            self.is_canonical(),
            "Fp::neg_fp requires canonical operand < KOALABEAR_P"
        );
        let nz_bit = (self.0 | self.0.wrapping_neg()) >> 63;
        let nz_mask = black_box(0u64.wrapping_sub(nz_bit));
        Self(KOALABEAR_P.wrapping_sub(self.0) & nz_mask)
    }

    /// Division-free, branchless modular multiplication in `F_p` via 64-bit Barrett reduction
    /// (`self.0 * rhs.0 < p^2 < 2^62 < 2^63`, enforcing canonical `< KOALABEAR_P` operands).
    #[inline]
    pub const fn mul(self, rhs: Self) -> Self {
        assert!(
            self.is_canonical() && rhs.is_canonical(),
            "Fp::mul requires canonical operands < KOALABEAR_P"
        );
        Self(barrett_reduce_koalabear(self.0 * rhs.0))
    }

    #[inline]
    pub const fn pow(self, exp: u64) -> Self {
        assert!(
            self.is_canonical(),
            "Fp::pow requires canonical operand < KOALABEAR_P"
        );
        Self(pow_mod_u64(self.0, exp, KOALABEAR_P))
    }

    #[inline]
    pub const fn inv(self) -> Option<Self> {
        assert!(
            self.is_canonical(),
            "Fp::inv requires canonical operand < KOALABEAR_P"
        );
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

/// Pure-integer Rabin irreducibility test for `g(Y) = Y^3 - Y - c` over `F_p`.
pub const fn is_cubic_irreducible_over_koalabear(c: u64) -> bool {
    let p = KOALABEAR_P;
    let yp = cubic_mod_pow_fp([0, 1, 0], p, c);
    let diff = [yp[0], sub_mod_u64(yp[1], 1, p), yp[2]];
    if diff[0] == 0 && diff[1] == 0 && diff[2] == 0 {
        return false;
    }

    let neg_c = sub_mod_u64(0, Fp::new(c).0, p);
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

    let yp2 = cubic_mod_pow_fp(yp, p, c);
    let yp3 = cubic_mod_pow_fp(yp2, p, c);
    yp3[0] == 0 && yp3[1] == 1 && yp3[2] == 0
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

/// Compile-time Rabin-certified constant `c = 4` such that `Y^3 - Y - KOALABEAR_CUBIC_C` is
/// irreducible over `F_p` and `Fp4`.
pub const KOALABEAR_CUBIC_C: u64 = select_koalabear_cubic_c();

/// Quartic extension field `Fp4 = F_p[u] / (u^4 - 3)` (`|Fp4| = p^4 > 2^123`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Fp4(pub [Fp; 4]);

impl Fp4 {
    pub const ZERO: Self = Self([Fp::ZERO; 4]);
    pub const ONE: Self = Self([Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
    pub const NONRESIDUE_U4: Fp = Fp(3);

    #[inline]
    pub const fn is_canonical(self) -> bool {
        self.0[0].is_canonical()
            && self.0[1].is_canonical()
            && self.0[2].is_canonical()
            && self.0[3].is_canonical()
    }

    #[inline]
    pub const fn from_fp(x: Fp) -> Self {
        Self([x, Fp::ZERO, Fp::ZERO, Fp::ZERO])
    }

    #[inline]
    pub fn add(self, rhs: Self) -> Self {
        Self([
            self.0[0].add(rhs.0[0]),
            self.0[1].add(rhs.0[1]),
            self.0[2].add(rhs.0[2]),
            self.0[3].add(rhs.0[3]),
        ])
    }

    #[inline]
    pub fn sub(self, rhs: Self) -> Self {
        Self([
            self.0[0].sub(rhs.0[0]),
            self.0[1].sub(rhs.0[1]),
            self.0[2].sub(rhs.0[2]),
            self.0[3].sub(rhs.0[3]),
        ])
    }

    #[inline]
    pub fn neg_ext(self) -> Self {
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
    pub fn mul(self, rhs: Self) -> Self {
        let a = self.0;
        let b = rhs.0;
        let w = Self::NONRESIDUE_U4;

        let t0 = a[1].mul(b[3]).add(a[2].mul(b[2])).add(a[3].mul(b[1]));
        let c0 = a[0].mul(b[0]).add(w.mul(t0));

        let t1 = a[2].mul(b[3]).add(a[3].mul(b[2]));
        let c1 = a[0].mul(b[1]).add(a[1].mul(b[0])).add(w.mul(t1));

        let c2 = a[0]
            .mul(b[2])
            .add(a[1].mul(b[1]))
            .add(a[2].mul(b[0]))
            .add(w.mul(a[3].mul(b[3])));

        let c3 = a[0]
            .mul(b[3])
            .add(a[1].mul(b[2]))
            .add(a[2].mul(b[1]))
            .add(a[3].mul(b[0]));

        Self([c0, c1, c2, c3])
    }

    /// Multiplicative inverse in `Fp4` via quadratic-over-quadratic norm tower.
    pub fn inv(self) -> Option<Self> {
        if self.0[0].0 == 0 && self.0[1].0 == 0 && self.0[2].0 == 0 && self.0[3].0 == 0 {
            return None;
        }
        let a0 = self.0[0];
        let a1 = self.0[1];
        let a2 = self.0[2];
        let a3 = self.0[3];
        let three = Fp(3);

        let aa0 = a0.mul(a0).add(three.mul(a2.mul(a2)));
        let aa1 = a0.mul(a2).add(a2.mul(a0));

        let bb0 = a1.mul(a1).add(three.mul(a3.mul(a3)));
        let bb1 = a1.mul(a3).add(a3.mul(a1));

        let n0 = aa0.sub(three.mul(bb1));
        let n1 = aa1.sub(bb0);

        let norm_fp = n0.mul(n0).sub(three.mul(n1.mul(n1)));
        let Some(norm_inv) = norm_fp.inv() else {
            return None;
        };
        let n_inv0 = n0.mul(norm_inv);
        let n_inv1 = n1.neg_fp().mul(norm_inv);

        let r0 = a0.mul(n_inv0).add(three.mul(a2.mul(n_inv1)));
        let r2 = a0.mul(n_inv1).add(a2.mul(n_inv0));

        let neg_b0 = a1.neg_fp();
        let neg_b1 = a3.neg_fp();
        let r1 = neg_b0.mul(n_inv0).add(three.mul(neg_b1.mul(n_inv1)));
        let r3 = neg_b0.mul(n_inv1).add(neg_b1.mul(n_inv0));

        Some(Self([r0, r1, r2, r3]))
    }

    /// Binary exponentiation in `Fp4`.
    pub fn pow_u64(mut self, mut exp: u64) -> Self {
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
/// (`|Fp12| = 2,130,706,433^12 > 2^371.86`), matching `ArcheLat.Bridge.northstar_koalabear_ext12_bridge_cert`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Fp12(pub [Fp4; 3]);

impl Fp12 {
    pub const ZERO: Self = Self([Fp4::ZERO; 3]);
    pub const ONE: Self = Self([Fp4::ONE, Fp4::ZERO, Fp4::ZERO]);

    #[inline]
    pub const fn is_canonical(self) -> bool {
        self.0[0].is_canonical() && self.0[1].is_canonical() && self.0[2].is_canonical()
    }

    #[inline]
    pub const fn from_fp(x: Fp) -> Self {
        Self([Fp4::from_fp(x), Fp4::ZERO, Fp4::ZERO])
    }

    #[inline]
    pub const fn from_fp4(x: Fp4) -> Self {
        Self([x, Fp4::ZERO, Fp4::ZERO])
    }

    #[inline]
    pub fn add(self, rhs: Self) -> Self {
        Self([
            self.0[0].add(rhs.0[0]),
            self.0[1].add(rhs.0[1]),
            self.0[2].add(rhs.0[2]),
        ])
    }

    #[inline]
    pub fn sub(self, rhs: Self) -> Self {
        Self([
            self.0[0].sub(rhs.0[0]),
            self.0[1].sub(rhs.0[1]),
            self.0[2].sub(rhs.0[2]),
        ])
    }

    #[inline]
    pub fn neg_ext(self) -> Self {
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
    pub fn mul(self, rhs: Self) -> Self {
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
    pub fn inv(self) -> Option<Self> {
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
    pub fn pow_u64(mut self, mut exp: u64) -> Self {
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

/// Directly verifies Rabin irreducibility of `g(v) = v^3 - v - 4` over `Fp4[v]` AND runtime
/// Frobenius degree-12 generation of `w = u + v in Fp12`.
pub fn verify_fp12_tower_rabin_and_frobenius() -> bool {
    if is_cubic_irreducible_over_koalabear(1)
        || is_cubic_irreducible_over_koalabear(2)
        || is_cubic_irreducible_over_koalabear(3)
        || !is_cubic_irreducible_over_koalabear(KOALABEAR_CUBIC_C)
        || KOALABEAR_CUBIC_C != 4
    {
        return false;
    }

    let v_elem = Fp12([Fp4::ZERO, Fp4::ONE, Fp4::ZERO]);
    let mut v_frob = v_elem;
    let mut v_p3 = Fp12::ZERO;
    let mut v_p4 = Fp12::ZERO;
    let mut v_p6 = Fp12::ZERO;
    let mut step = 1usize;
    while step <= 12 {
        v_frob = v_frob.pow_u64(KOALABEAR_P);
        if step == 3 {
            v_p3 = v_frob;
        }
        if step == 4 {
            v_p4 = v_frob;
        }
        if step == 6 {
            v_p6 = v_frob;
        }
        step += 1;
    }
    if v_p3 != v_elem || v_p6 != v_elem || v_p4 == v_elem || v_frob != v_elem {
        return false;
    }
    if v_p4.sub(v_elem).inv().is_none() {
        return false;
    }

    let u_in_fp4 = Fp4([Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ZERO]);
    let w_gen12 = Fp12([u_in_fp4, Fp4::ONE, Fp4::ZERO]);
    let mut w_frob = w_gen12;
    let mut w_p4 = Fp12::ZERO;
    let mut w_p6 = Fp12::ZERO;
    step = 1;
    while step <= 12 {
        w_frob = w_frob.pow_u64(KOALABEAR_P);
        if step == 4 {
            w_p4 = w_frob;
        }
        if step == 6 {
            w_p6 = w_frob;
        }
        step += 1;
    }
    (w_p4 != w_gen12) && (w_p6 != w_gen12) && (w_frob == w_gen12)
}

/// Extension-field abstraction over KoalaBear `F_p` implemented by both `Fp4` (`F_{p^4}`)
/// and `Fp12` (`F_{p^{12}}`).
pub trait KoalaExtField: Copy + Clone + PartialEq + Eq + core::fmt::Debug + Default {
    const ZERO: Self;
    const ONE: Self;

    fn is_canonical_e(self) -> bool;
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
    fn is_canonical_e(self) -> bool {
        self.is_canonical()
    }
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
    fn is_canonical_e(self) -> bool {
        self.is_canonical()
    }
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
/// exact order `N`) for any power-of-two `1 <= N <= 2^23` (division-free).
pub const fn koalabear_psi(n: usize) -> Fp {
    assert!(
        n >= 1 && n.is_power_of_two() && n <= (1usize << 23),
        "N must be a power of two <= 2^23"
    );
    let two_n = (n as u64) << 1;
    assert!(((KOALABEAR_P - 1) & (two_n - 1)) == 0, "2N must divide p - 1");
    Fp(3).pow((KOALABEAR_P - 1) >> two_n.trailing_zeros())
}

/// Primitive `M`-th root of unity `omega_M in F_p` (`omega_M^M == 1`) for power-of-two `M <= 2^24`
/// (division-free).
pub const fn koalabear_omega(m: usize) -> Fp {
    assert!(
        m >= 1 && m.is_power_of_two() && m <= (1usize << 24),
        "M must be a power of two <= 2^24"
    );
    let m64 = m as u64;
    assert!(((KOALABEAR_P - 1) & (m64 - 1)) == 0, "M must divide p - 1");
    Fp(3).pow((KOALABEAR_P - 1) >> m64.trailing_zeros())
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
        let step = (n >> len.trailing_zeros()) as u64;
        let w_len = omega.pow(step);
        let half = len >> 1;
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
        let step = (n >> len.trailing_zeros()) as u64;
        let w_len = omega.pow(step);
        let half = len >> 1;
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

/// Direct reference `negacyclicEval` (`Horner` evaluation of `f` at `psi * (psi^2)^j`).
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

/// Computes `coeffSideClaim N f psi alpha` in `O(N)` operations with a single field inversion.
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

/// Computes `nttSideClaim g alpha = sum_{j < N} alpha^j * g_j` in `O(N)` time.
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

/// Evaluates `discrepancyPoly f g psi` at `alpha`.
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

/// Full algebraic Northstar univariate sumcheck witness transcript over extension field `E`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NorthstarProof<E: KoalaExtField, const N: usize> {
    pub coeff_claim: E,
    pub ntt_claim: E,
    pub r_poly: [E; N],
    pub q_poly: [E; N],
}

/// Executes the `O(N log N)` Northstar Univariate Negacyclic Coeff <-> NTT Sumcheck Prover.
pub fn northstar_prove<E: KoalaExtField, const N: usize, const TWO_N: usize>(
    f_coeffs: &[Fp; N],
    g_ntt: &[Fp; N],
    alpha: E,
) -> Option<NorthstarProof<E, N>> {
    assert!(N >= 2 && N.is_power_of_two(), "N must be a power of two >= 2");
    assert_eq!(TWO_N, 2 * N, "TWO_N must equal 2 * N");

    let psi = koalabear_psi(N);
    let omega = psi.mul(psi);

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

    let coeff_claim = coeff_side_claim_fast::<E, N>(f_coeffs, psi, alpha);
    let ntt_claim = ntt_side_claim::<E, N>(g_ntt, alpha);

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

    let n_inv = Fp::new(N as u64).inv().expect("N invertible");
    lhs_2n[0] = lhs_2n[0].sub_e(coeff_claim.scale_fp_e(n_inv));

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

/// Succinct `O(log N)` point-opening algebraic verifier check.
pub fn northstar_verify_oracle_point<E: KoalaExtField>(
    n: usize,
    coeff_claim: E,
    ntt_claim: E,
    sigma_at_beta: E,
    g_hat_at_beta: E,
    r_at_beta: E,
    q_at_beta: E,
    beta: E,
) -> bool {
    if n < 2
        || !n.is_power_of_two()
        || n > (1usize << 23)
        || ((KOALABEAR_P - 1) & (((n as u64) << 1) - 1)) != 0
        || !coeff_claim.is_canonical_e()
        || !ntt_claim.is_canonical_e()
        || !sigma_at_beta.is_canonical_e()
        || !g_hat_at_beta.is_canonical_e()
        || !r_at_beta.is_canonical_e()
        || !q_at_beta.is_canonical_e()
        || !beta.is_canonical_e()
        || coeff_claim != ntt_claim
    {
        return false;
    }
    let Some(n_inv) = Fp::new(n as u64).inv() else {
        return false;
    };
    let beta_pow_n_minus_1 = beta.pow_e(n as u64).sub_e(E::ONE);
    let lhs = sigma_at_beta
        .mul_e(g_hat_at_beta)
        .sub_e(coeff_claim.scale_fp_e(n_inv));
    let rhs = beta
        .mul_e(r_at_beta)
        .add_e(beta_pow_n_minus_1.mul_e(q_at_beta));
    lhs == rhs
}

/// Uncached `O(N)` Transparent Parity Northstar Verifier.
pub fn northstar_verify_succinct<E: KoalaExtField, const N: usize>(
    f_coeffs: &[Fp; N],
    g_ntt: &[Fp; N],
    alpha: E,
    beta: E,
    proof: &NorthstarProof<E, N>,
) -> bool {
    if N < 2
        || !N.is_power_of_two()
        || N > (1usize << 23)
        || ((KOALABEAR_P - 1) & (((N as u64) << 1) - 1)) != 0
    {
        return false;
    }
    if !alpha.is_canonical_e()
        || !beta.is_canonical_e()
        || !proof.coeff_claim.is_canonical_e()
        || !proof.ntt_claim.is_canonical_e()
    {
        return false;
    }
    let mut c_idx = 0;
    while c_idx < N {
        if !f_coeffs[c_idx].is_canonical()
            || !g_ntt[c_idx].is_canonical()
            || !proof.r_poly[c_idx].is_canonical_e()
            || !proof.q_poly[c_idx].is_canonical_e()
        {
            return false;
        }
        c_idx += 1;
    }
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

    let Some(n_inv) = Fp::new(N as u64).inv() else {
        return false;
    };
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
            let kernel_k = inv_diffs[k].scale_fp_e(omega_pows[k]);
            sum_sigma = sum_sigma.add_e(alpha_pow.mul_e(kernel_k));
            sum_g = sum_g.add_e(kernel_k.scale_fp_e(g_ntt[k]));
            alpha_pow = alpha_pow.mul_e(alpha);
            k += 1;
        }
        (scale.mul_e(sum_sigma), scale.mul_e(sum_g))
    };

    let r_at_beta = eval_ext_poly::<E, N>(&proof.r_poly, beta);
    let q_at_beta = eval_ext_poly::<E, N>(&proof.q_poly, beta);

    northstar_verify_oracle_point(
        N,
        expected_coeff_claim,
        expected_ntt_claim,
        sigma_at_beta,
        g_hat_at_beta,
        r_at_beta,
        q_at_beta,
        beta,
    )
}

/// Evaluates `X * R(X) + (X^N - 1) * Q(X)` against `sigma_alpha(X) * g_hat(X) - coeff_claim * N^{-1}`
/// across all `2N` coefficients (`TWO_N == 2 * N`).
pub fn northstar_verify_polynomial_identity<E: KoalaExtField, const N: usize, const TWO_N: usize>(
    f_coeffs: &[Fp; N],
    g_ntt: &[Fp; N],
    alpha: E,
    proof: &NorthstarProof<E, N>,
) -> bool {
    if N < 2
        || !N.is_power_of_two()
        || N > (1usize << 23)
        || TWO_N != 2 * N
        || ((KOALABEAR_P - 1) & (((N as u64) << 1) - 1)) != 0
    {
        return false;
    }
    if !alpha.is_canonical_e()
        || !proof.coeff_claim.is_canonical_e()
        || !proof.ntt_claim.is_canonical_e()
    {
        return false;
    }
    let mut c_idx = 0;
    while c_idx < N {
        if !f_coeffs[c_idx].is_canonical()
            || !g_ntt[c_idx].is_canonical()
            || !proof.r_poly[c_idx].is_canonical_e()
            || !proof.q_poly[c_idx].is_canonical_e()
        {
            return false;
        }
        c_idx += 1;
    }
    if proof.r_poly[N - 1] != E::ZERO || proof.q_poly[N - 1] != E::ZERO {
        return false;
    }

    let psi = koalabear_psi(N);
    let omega = psi.mul(psi);
    let expected_coeff_claim = coeff_side_claim_fast::<E, N>(f_coeffs, psi, alpha);
    if proof.coeff_claim != expected_coeff_claim || proof.ntt_claim != expected_coeff_claim {
        return false;
    }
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

    let mut decomp_2n = [E::ZERO; TWO_N];
    let mut m = 0;
    while m < N - 1 {
        decomp_2n[m + 1] = decomp_2n[m + 1].add_e(proof.r_poly[m]);
        m += 1;
    }
    m = 0;
    while m < N {
        decomp_2n[m] = decomp_2n[m].sub_e(proof.q_poly[m]);
        decomp_2n[N + m] = decomp_2n[N + m].add_e(proof.q_poly[m]);
        m += 1;
    }

    lhs_2n == decomp_2n
}
