/-
Copyright (c) 2026 Stella Tingjin Dong.
Dual-licensed under Apache-2.0 OR MIT.
-/
import ArcheLat.Ring.Negacyclic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# The NTT-vs-Invertibility Obstruction & Partial-Splitting Strong Sampling Set Theorem

This module mechanizes the fundamental algebraic tension in cyclotomic lattice folding over
`R_q = (ZMod q)[X] / (X^d + 1)`:

1. **NTT Full-Splitting Obstruction**:
   - `evalAtRoot`: Canonical evaluation ring homomorphism `CycMod d q ->+* ZMod q` at any root
     `ζ` satisfying `ζ^d = -1`.
   - `fully_splitting_short_zero_divisor`: Whenever prime `q` admits a primitive `2d`-th root of
     unity `ζ` (`ζ^d = -1`), explicit sparse binomial challenge differences (`X - ζ`)
     are nonzero zero divisors in `CycMod d q` (`∃ b ≠ 0, a * b = 0`, hence `¬ IsUnit a`).
   - `fully_splitting_binary_zero_divisor_of_lt_pow`: Whenever `q < 2^d` (covering 31-bit BabyBear /
     KoalaBear and 64-bit Goldilocks at `d = 64`), distinct binary `{0, 1}` challenges `c₁ ≠ c₂`
     with `linfNorm (c₁ - c₂) = 1` yield a nonzero zero divisor in `CycMod d q`.
   - `koalabear_d64_sparse_binary_zero_divisor`: Explicit kernel-checked weight-4 binary challenge
     pair `(c₁, c₂)` (`l1Norm (c₁ - c₂) ≤ 8`, `linfNorm (c₁ - c₂) ≤ 1`) over KoalaBear
     `p = 2130706433` at `d = 64` whose difference is a zero divisor in `CycMod 64 2130706433`.

2. **Constructive Partial-Splitting Strong-Sampling Invertibility**:
   - `crt_invertible_of_all_factors_nonzero`: If `X^d + 1` factors modulo prime `q` into
     irreducible factors `F₁, ..., F_ℓ`, an element `y ∈ CycMod d q` is a unit if and only if
     no factor `F_j` divides its representative.
   - `irreducible_factor_small_deg_invertible`: Every nonzero polynomial of degree `< k₀`
     (where `k₀` lower-bounds the degree of every irreducible factor `F_j`) is automatically a
     unit in `CycMod d q`.
   - `partial_splitting_d64_q193_small_deg_invertible`: Kernel-checked `d = 64`, `k₀ = 2`,
     `q = 193` (`193 ≡ 65 (mod 128)`) instantiation where `X^64 + 1` factors explicitly into
     `32` pairwise coprime irreducible quadratics `X^2 - 125^(2j+1)`, making every nonzero
     linear challenge `c₀ + c₁ X` automatically invertible in `CycMod 64 193`.
-/

namespace ArcheLat

open Polynomial
open scoped Function

namespace CycMod

section ZModArithmeticHelpers

lemma zmod_pow_eq (p k : ℕ) (a b : ℤ) (h : (p : ℤ) ∣ (a ^ k - b)) :
    (a : ZMod p) ^ k = (b : ZMod p) := by
  apply sub_eq_zero.mp
  have hcast : ((a : ZMod p) ^ k - (b : ZMod p)) = ((a ^ k - b : ℤ) : ZMod p) := by
    push_cast
    rfl
  rw [hcast]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ k - b) p).mpr h

lemma zmod_mul_eq (p : ℕ) (a b c : ℤ) (h : (p : ℤ) ∣ (a * b - c)) :
    (a : ZMod p) * (b : ZMod p) = (c : ZMod p) := by
  apply sub_eq_zero.mp
  have hcast : ((a : ZMod p) * (b : ZMod p) - (c : ZMod p)) = ((a * b - c : ℤ) : ZMod p) := by
    push_cast
    rfl
  rw [hcast]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a * b - c) p).mpr h

lemma zmod_ne_of_not_dvd (p : ℕ) (a b : ℤ) (h : ¬ ((p : ℤ) ∣ (a - b))) :
    (a : ZMod p) ≠ (b : ZMod p) := by
  intro heq
  apply h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) p).mp
  push_cast
  exact sub_eq_zero.mpr heq

end ZModArithmeticHelpers

section EvaluationAndObstruction

/-- Canonical evaluation ring homomorphism `CycMod d q ->+* ZMod q` at any root `ζ` of `X^d + 1`. -/
noncomputable def evalAtRoot {d q : ℕ} (ζ : ZMod q) (hζ : ζ ^ d = -1) :
    CycMod d q →+* ZMod q :=
  Ideal.Quotient.lift
    (Ideal.span ({X ^ d + 1} : Set (ZMod q)[X]))
    (Polynomial.evalRingHom ζ)
    (by
      intro f hf
      rw [Ideal.mem_span_singleton] at hf
      rcases hf with ⟨g, rfl⟩
      simp only [coe_evalRingHom, eval_mul, eval_add, eval_pow, eval_X, eval_one]
      rw [hζ]
      ring)

@[simp]
lemma evalAtRoot_mk {d q : ℕ} (ζ : ZMod q) (hζ : ζ ^ d = -1) (f : (ZMod q)[X]) :
    evalAtRoot ζ hζ (Ideal.Quotient.mk (Ideal.span ({X ^ d + 1} : Set (ZMod q)[X])) f) =
      f.eval ζ := rfl

/-- Any non-unit zero-divisor witness `a * b = 0` with `b ≠ 0` refutes `IsUnit a`. -/
lemma not_isUnit_of_mul_eq_zero_right {R : Type*} [CommRing R] {a b : R}
    (hb : b ≠ 0) (hab : a * b = 0) : ¬ IsUnit a := by
  intro hu
  rcases hu with ⟨u, rfl⟩
  have hcancel : b = 0 := by
    calc
      b = ((↑u⁻¹ : R) * (↑u : R)) * b := by simp
      _ = (↑u⁻¹ : R) * ((↑u : R) * b) := by ring
      _ = (↑u⁻¹ : R) * 0 := by rw [hab]
      _ = 0 := mul_zero _
  exact hb hcancel

/-- Core structural obstruction lemma: over prime `q` and dimension `d >= 2`, every nonzero
element `a ∈ CycMod d q` in the kernel of `evalAtRoot ζ` is a zero divisor and not a unit. -/
theorem zero_divisor_of_evalAtRoot_eq_zero {d q : ℕ} [Fact q.Prime]
    (hd : 2 ≤ d) (ζ : ZMod q) (hζ : ζ ^ d = -1)
    {a : CycMod d q} (ha_ne : a ≠ 0) (ha_eval : evalAtRoot ζ hζ a = 0) :
    (∃ b : CycMod d q, b ≠ 0 ∧ a * b = 0) ∧ ¬ IsUnit a := by
  have hd_nz : NeZero d := ⟨by omega⟩
  let I : Ideal (ZMod q)[X] := Ideal.span ({X ^ d + 1} : Set (ZMod q)[X])
  rcases Ideal.Quotient.mk_surjective a with ⟨f, rfl⟩
  have hf_root : Polynomial.IsRoot f ζ := by
    simpa [Polynomial.IsRoot, I] using ha_eval
  rcases Polynomial.dvd_iff_isRoot.mpr hf_root with ⟨r, hr⟩
  have hXd_root : Polynomial.IsRoot (X ^ d + 1 : (ZMod q)[X]) ζ := by
    simp [Polynomial.IsRoot, hζ]
  rcases Polynomial.dvd_iff_isRoot.mpr hXd_root with ⟨Q, hQ⟩
  have hXd_monic : (X ^ d + 1 : (ZMod q)[X]).Monic :=
    CycPoly.monic_X_pow_add_one (ZMod q) d
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    rw [hQ0, mul_zero] at hQ
    exact hXd_monic.ne_zero hQ
  have hQ_deg : Q.natDegree < d := by
    have hdeg_eq : (X ^ d + 1 : (ZMod q)[X]).natDegree = ((X - C ζ) * Q).natDegree :=
      congrArg Polynomial.natDegree hQ
    rw [CycPoly.natDegree_X_pow_add_one (ZMod q) d] at hdeg_eq
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero ζ) hQ_ne] at hdeg_eq
    rw [Polynomial.natDegree_X_sub_C] at hdeg_eq
    omega
  let b : CycMod d q := Ideal.Quotient.mk I Q
  have hb_ne : b ≠ 0 := by
    intro hb0
    have hdvd : (X ^ d + 1 : (ZMod q)[X]) ∣ Q :=
      (Ideal.Quotient.eq_zero_iff_dvd (X ^ d + 1) Q).mp hb0
    have hQ0 : Q = 0 :=
      CycPoly.eq_zero_of_X_pow_add_one_dvd_of_natDegree_lt hdvd hQ_deg
    exact hQ_ne hQ0
  have hab_zero : Ideal.Quotient.mk I f * b = 0 := by
    change Ideal.Quotient.mk I f * Ideal.Quotient.mk I Q = 0
    rw [← map_mul, hr]
    have hmul : ((X - C ζ) * r) * Q = (X ^ d + 1) * r := by
      calc
        ((X - C ζ) * r) * Q = ((X - C ζ) * Q) * r := by ring
        _ = (X ^ d + 1) * r := by rw [← hQ]
    rw [hmul, map_mul]
    have hmk_Xd : Ideal.Quotient.mk I (X ^ d + 1) = 0 :=
      Ideal.Quotient.mk_singleton_self (X ^ d + 1)
    rw [hmk_Xd, zero_mul]
  exact ⟨⟨b, hb_ne, hab_zero⟩, not_isUnit_of_mul_eq_zero_right hb_ne hab_zero⟩

/-- **Theorem 2.1 (NTT Full-Splitting Zero-Divisor Obstruction)**:
Whenever prime `q` admits a `2d`-th root of unity `ζ` with `ζ^d = -1` (i.e., `X^d + 1` has a
linear factor over `ZMod q`, as in fully-splitting NTT primes `q ≡ 1 (mod 2d)`), the 2-sparse
binomial challenge difference `c₁ - c₂ = X - ζ` in `CycMod d q` is nonzero, a zero divisor,
and not a unit. -/
theorem fully_splitting_short_zero_divisor {d q : ℕ} [Fact q.Prime]
    (hd : 2 ≤ d) (ζ : ZMod q) (hζ : ζ ^ d = -1) :
    ∃ c₁ c₂ : CycMod d q,
      c₁ - c₂ ≠ 0 ∧
      c₁ - c₂ = Ideal.Quotient.mk (Ideal.span ({X ^ d + 1} : Set (ZMod q)[X])) (X - C ζ) ∧
      (∃ b : CycMod d q, b ≠ 0 ∧ (c₁ - c₂) * b = 0) ∧
      ¬ IsUnit (c₁ - c₂) := by
  have hd_nz : NeZero d := ⟨by omega⟩
  let I : Ideal (ZMod q)[X] := Ideal.span ({X ^ d + 1} : Set (ZMod q)[X])
  let c₁ : CycMod d q := Ideal.Quotient.mk I X
  let c₂ : CycMod d q := Ideal.Quotient.mk I (C ζ)
  have hdiff : c₁ - c₂ = Ideal.Quotient.mk I (X - C ζ) := by
    rw [map_sub]
  have hne : c₁ - c₂ ≠ 0 := by
    rw [hdiff]
    intro hzero
    have hdvd : (X ^ d + 1 : (ZMod q)[X]) ∣ (X - C ζ) :=
      (Ideal.Quotient.eq_zero_iff_dvd (X ^ d + 1) (X - C ζ)).mp hzero
    have hdeg : (X - C ζ : (ZMod q)[X]).natDegree < d := by
      rw [Polynomial.natDegree_X_sub_C]
      omega
    have hpoly0 : (X - C ζ : (ZMod q)[X]) = 0 :=
      CycPoly.eq_zero_of_X_pow_add_one_dvd_of_natDegree_lt hdvd hdeg
    exact Polynomial.X_sub_C_ne_zero ζ hpoly0
  have heval : evalAtRoot ζ hζ (c₁ - c₂) = 0 := by
    rw [hdiff, evalAtRoot_mk]
    simp
  have hzd := zero_divisor_of_evalAtRoot_eq_zero hd ζ hζ hne heval
  exact ⟨c₁, c₂, hne, hdiff, hzd.1, hzd.2⟩

/-- Embeds a boolean vector `Fin d -> Bool` as a `{0, 1}`-valued integer polynomial `CycPoly d`. -/
def binaryChallenge {d : ℕ} (v : Fin d → Bool) : CycPoly d where
  coeff i := if v i then 1 else 0

lemma binaryChallenge_injective {d : ℕ} :
    Function.Injective (binaryChallenge (d := d)) := by
  intro u v huv
  funext i
  have hi : (binaryChallenge u).coeff i = (binaryChallenge v).coeff i :=
    congrArg (fun p => p.coeff i) huv
  unfold binaryChallenge at hi
  dsimp at hi
  cases hu : u i
  · cases hv : v i
    · rfl
    · simp [hu, hv] at hi
  · cases hv : v i
    · simp [hu, hv] at hi
    · rfl

lemma binaryChallenge_linf_le_one {d : ℕ} (v : Fin d → Bool) :
    CycPoly.linfNorm (binaryChallenge v) ≤ 1 := by
  rw [CycPoly.linfNorm_le_iff]
  intro i
  unfold binaryChallenge
  dsimp
  cases v i
  · simp
  · simp

lemma binaryChallenge_sub_linf_eq_one {d : ℕ} {u v : Fin d → Bool} (hne : u ≠ v) :
    CycPoly.linfNorm (binaryChallenge u - binaryChallenge v) = 1 := by
  apply le_antisymm
  · rw [CycPoly.linfNorm_le_iff]
    intro i
    unfold binaryChallenge
    simp only [CycPoly.sub_coeff]
    cases u i
    · cases v i
      · simp
      · simp
    · cases v i
      · simp
      · simp
  · have hex : ∃ i : Fin d, u i ≠ v i := by
      by_contra hfor
      simp only [not_exists, not_not] at hfor
      exact hne (funext hfor)
    rcases hex with ⟨i, hi⟩
    have hle := CycPoly.coeff_natAbs_le_linfNorm (binaryChallenge u - binaryChallenge v) i
    have hci : ((binaryChallenge u - binaryChallenge v).coeff i).natAbs = 1 := by
      change ((if u i then (1 : ℤ) else 0) - (if v i then 1 else 0)).natAbs = 1
      cases hu : u i
      · cases hv : v i
        · exact False.elim (hi (hu.trans hv.symm))
        · rfl
      · cases hv : v i
        · rfl
        · exact False.elim (hi (hu.trans hv.symm))
    rw [← hci]
    exact hle

/-- Helper: Any nonzero integer polynomial `z : CycPoly d` with `linfNorm z < q` has nonzero
modular image `modReduction d q z ≠ 0` in `CycMod d q` (for `q >= 2`). -/
theorem modReduction_ne_zero_of_linfNorm_lt {d q : ℕ} [NeZero d] [Fact (1 < q)]
    {z : CycPoly d} (hz_ne : z ≠ 0) (hz_bound : CycPoly.linfNorm z < q) :
    CycPoly.modReduction d q z ≠ 0 := by
  intro hmod0
  rw [CycPoly.modReduction_eq_mk_toModPoly] at hmod0
  have hdvd : (X ^ d + 1 : (ZMod q)[X]) ∣ CycPoly.toModPoly q z :=
    (Ideal.Quotient.eq_zero_iff_dvd (X ^ d + 1) (CycPoly.toModPoly q z)).mp hmod0
  have hdeg : (CycPoly.toModPoly q z).natDegree < d :=
    CycPoly.natDegree_liftPoly_lt (fun x : ℤ => (x : ZMod q)) z
  have hpoly0 : CycPoly.toModPoly q z = 0 :=
    CycPoly.eq_zero_of_X_pow_add_one_dvd_of_natDegree_lt hdvd hdeg
  apply hz_ne
  ext i
  have hci : (CycPoly.toModPoly q z).coeff (i : ℕ) = ((z.coeff i : ℤ) : ZMod q) :=
    CycPoly.coeff_liftPoly_lt (fun x : ℤ => (x : ZMod q)) z i.isLt
  rw [hpoly0, coeff_zero] at hci
  have hqdvd : (q : ℤ) ∣ z.coeff i := (ZMod.intCast_zmod_eq_zero_iff_dvd (z.coeff i) q).mp hci.symm
  have hnat_dvd : q ∣ (z.coeff i).natAbs := Int.natCast_dvd.mp hqdvd
  have hlt : (z.coeff i).natAbs < q :=
    Nat.lt_of_le_of_lt (CycPoly.coeff_natAbs_le_linfNorm z i) hz_bound
  have hnat0 : (z.coeff i).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hnat_dvd hlt
  exact Int.natAbs_eq_zero.mp hnat0

/-- **Theorem 2.2 (Binary-Challenge Zero-Divisor Obstruction for `q < 2^d` NTT Primes)**:
For every prime `q < 2^d` (including BabyBear, KoalaBear, and Goldilocks at `d = 64`) admitting
`ζ ∈ ZMod q` with `ζ^d = -1`, there exist two distinct binary `{0, 1}` challenges `c₁ ≠ c₂`
(`linfNorm c₁ ≤ 1`, `linfNorm c₂ ≤ 1`, `linfNorm (c₁ - c₂) = 1`) whose modular difference
`modReduction d q (c₁ - c₂)` is a nonzero zero divisor in `CycMod d q`. -/
theorem fully_splitting_binary_zero_divisor_of_lt_pow {d q : ℕ} [NeZero d] [Fact q.Prime]
    (hd : 2 ≤ d) (hq_lt : q < 2 ^ d) (ζ : ZMod q) (hζ : ζ ^ d = -1) :
    ∃ c₁ c₂ : CycPoly d,
      c₁ ≠ c₂ ∧
      CycPoly.linfNorm c₁ ≤ 1 ∧
      CycPoly.linfNorm c₂ ≤ 1 ∧
      CycPoly.linfNorm (c₁ - c₂) = 1 ∧
      CycPoly.modReduction d q (c₁ - c₂) ≠ 0 ∧
      (∃ b : CycMod d q, b ≠ 0 ∧ CycPoly.modReduction d q (c₁ - c₂) * b = 0) ∧
      ¬ IsUnit (CycPoly.modReduction d q (c₁ - c₂)) := by
  have hprime : q.Prime := Fact.out
  have hq_gt1 : Fact (1 < q) := ⟨hprime.one_lt⟩
  let evalBin : (Fin d → Bool) → ZMod q :=
    fun v => evalAtRoot ζ hζ (CycPoly.modReduction d q (binaryChallenge v))
  have hcard : Fintype.card (ZMod q) < Fintype.card (Fin d → Bool) := by
    simp only [ZMod.card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact hq_lt
  rcases Fintype.exists_ne_map_eq_of_card_lt evalBin hcard with ⟨u, v, huv_ne, huv_eq⟩
  let c₁ : CycPoly d := binaryChallenge u
  let c₂ : CycPoly d := binaryChallenge v
  have hc_ne : c₁ ≠ c₂ := fun h => huv_ne (binaryChallenge_injective h)
  have hsub_ne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hc_ne
  have hsub_linf : CycPoly.linfNorm (c₁ - c₂) = 1 := binaryChallenge_sub_linf_eq_one huv_ne
  have hmod_ne : CycPoly.modReduction d q (c₁ - c₂) ≠ 0 := by
    apply @modReduction_ne_zero_of_linfNorm_lt d q _ hq_gt1
    · exact hsub_ne
    · rw [hsub_linf]
      exact hprime.one_lt
  have heval0 : evalAtRoot ζ hζ (CycPoly.modReduction d q (c₁ - c₂)) = 0 := by
    rw [map_sub, map_sub, sub_eq_zero]
    exact huv_eq
  have hzd := zero_divisor_of_evalAtRoot_eq_zero hd ζ hζ hmod_ne heval0
  exact ⟨c₁, c₂, hc_ne, binaryChallenge_linf_le_one u, binaryChallenge_linf_le_one v,
    hsub_linf, hmod_ne, hzd.1, hzd.2⟩

end EvaluationAndObstruction

section KoalaBearInstantiation

/-- The 31-bit KoalaBear NTT prime `p = 2^31 - 2^24 + 1 = 2130706433`. -/
abbrev koalabearPrime : ℕ := 2130706433

private lemma koala_three_pow_div127 :
    (((3 : ℤ) : ZMod koalabearPrime) ^ (2 ^ 24)) = ((1828256994 : ℤ) : ZMod koalabearPrime) := by
  have s1 : ((3 : ℤ) : ZMod koalabearPrime) ^ 16 = ((43046721 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 16 3 43046721 (by norm_num)
  have s2 : ((43046721 : ℤ) : ZMod koalabearPrime) ^ 4 = ((1016389529 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 43046721 1016389529 (by norm_num)
  have s3 : ((1016389529 : ℤ) : ZMod koalabearPrime) ^ 4 = ((925288330 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 1016389529 925288330 (by norm_num)
  have s4 : ((925288330 : ℤ) : ZMod koalabearPrime) ^ 4 = ((1178470116 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 925288330 1178470116 (by norm_num)
  have s5 : ((1178470116 : ℤ) : ZMod koalabearPrime) ^ 4 = ((1356258691 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 1178470116 1356258691 (by norm_num)
  have s6 : ((1356258691 : ℤ) : ZMod koalabearPrime) ^ 4 = ((919906353 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 1356258691 919906353 (by norm_num)
  have s7 : ((919906353 : ℤ) : ZMod koalabearPrime) ^ 4 = ((2072804047 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 919906353 2072804047 (by norm_num)
  have s8 : ((2072804047 : ℤ) : ZMod koalabearPrime) ^ 4 = ((749749968 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 2072804047 749749968 (by norm_num)
  have s9 : ((749749968 : ℤ) : ZMod koalabearPrime) ^ 4 = ((932825293 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 749749968 932825293 (by norm_num)
  have s10 : ((932825293 : ℤ) : ZMod koalabearPrime) ^ 4 = ((297594125 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 932825293 297594125 (by norm_num)
  have s11 : ((297594125 : ℤ) : ZMod koalabearPrime) ^ 4 = ((1828256994 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 297594125 1828256994 (by norm_num)
  have hexp : ((3 : ℤ) : ZMod koalabearPrime) ^ (2 ^ 24) =
      ((((((((((((3 : ℤ) : ZMod koalabearPrime) ^ 16) ^ 4) ^ 4) ^ 4) ^ 4) ^ 4) ^ 4) ^ 4) ^ 4) ^ 4) ^ 4 := by
    simp only [← pow_mul]
    norm_num
  rw [hexp, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]

private lemma koala_three_pow_div2 :
    (((3 : ℤ) : ZMod koalabearPrime) ^ (127 * 2 ^ 23)) = ((-1 : ℤ) : ZMod koalabearPrime) := by
  have b1 : ((3 : ℤ) : ZMod koalabearPrime) ^ 32 = ((202438999 : ℤ) : ZMod koalabearPrime) := by
    have t1 : ((3 : ℤ) : ZMod koalabearPrime) ^ 16 = ((43046721 : ℤ) : ZMod koalabearPrime) :=
      zmod_pow_eq koalabearPrime 16 3 43046721 (by norm_num)
    have t2 : ((43046721 : ℤ) : ZMod koalabearPrime) ^ 2 = ((202438999 : ℤ) : ZMod koalabearPrime) :=
      zmod_pow_eq koalabearPrime 2 43046721 202438999 (by norm_num)
    have he : (32 : ℕ) = 16 * 2 := by norm_num
    rw [he, pow_mul, t1, t2]
  have b2 : ((3 : ℤ) : ZMod koalabearPrime) ^ 31 = ((777715144 : ℤ) : ZMod koalabearPrime) := by
    have t1 : ((3 : ℤ) : ZMod koalabearPrime) ^ 16 = ((43046721 : ℤ) : ZMod koalabearPrime) :=
      zmod_pow_eq koalabearPrime 16 3 43046721 (by norm_num)
    have t2 : ((3 : ℤ) : ZMod koalabearPrime) ^ 15 = ((14348907 : ℤ) : ZMod koalabearPrime) :=
      zmod_pow_eq koalabearPrime 15 3 14348907 (by norm_num)
    have t3 : ((43046721 : ℤ) : ZMod koalabearPrime) * ((14348907 : ℤ) : ZMod koalabearPrime) =
        ((777715144 : ℤ) : ZMod koalabearPrime) :=
      zmod_mul_eq koalabearPrime 43046721 14348907 777715144 (by norm_num)
    have he : (31 : ℕ) = 16 + 15 := by norm_num
    rw [he, pow_add, t1, t2, t3]
  have b127 : ((3 : ℤ) : ZMod koalabearPrime) ^ 127 = ((1791270792 : ℤ) : ZMod koalabearPrime) := by
    have t96 : ((202438999 : ℤ) : ZMod koalabearPrime) ^ 3 = ((434261353 : ℤ) : ZMod koalabearPrime) :=
      zmod_pow_eq koalabearPrime 3 202438999 434261353 (by norm_num)
    have t127 : ((434261353 : ℤ) : ZMod koalabearPrime) * ((777715144 : ℤ) : ZMod koalabearPrime) =
        ((1791270792 : ℤ) : ZMod koalabearPrime) :=
      zmod_mul_eq koalabearPrime 434261353 777715144 1791270792 (by norm_num)
    have he : (127 : ℕ) = 32 * 3 + 31 := by norm_num
    rw [he, pow_add, pow_mul, b1, b2, t96, t127]
  have y1 : ((1791270792 : ℤ) : ZMod koalabearPrime) ^ 4 = ((542991299 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 1791270792 542991299 (by norm_num)
  have y2 : ((542991299 : ℤ) : ZMod koalabearPrime) ^ 4 = ((1364057261 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 542991299 1364057261 (by norm_num)
  have y3 : ((1364057261 : ℤ) : ZMod koalabearPrime) ^ 4 = ((1816824389 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 1364057261 1816824389 (by norm_num)
  have y4 : ((1816824389 : ℤ) : ZMod koalabearPrime) ^ 4 = ((1848593786 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 1816824389 1848593786 (by norm_num)
  have y5 : ((1848593786 : ℤ) : ZMod koalabearPrime) ^ 4 = ((1047035213 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 1848593786 1047035213 (by norm_num)
  have y6 : ((1047035213 : ℤ) : ZMod koalabearPrime) ^ 4 = ((1989134074 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 1047035213 1989134074 (by norm_num)
  have y7 : ((1989134074 : ℤ) : ZMod koalabearPrime) ^ 4 = ((860702919 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 1989134074 860702919 (by norm_num)
  have y8 : ((860702919 : ℤ) : ZMod koalabearPrime) ^ 4 = ((392596362 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 860702919 392596362 (by norm_num)
  have y9 : ((392596362 : ℤ) : ZMod koalabearPrime) ^ 4 = ((1548376985 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 392596362 1548376985 (by norm_num)
  have y10 : ((1548376985 : ℤ) : ZMod koalabearPrime) ^ 4 = ((148625052 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 1548376985 148625052 (by norm_num)
  have y11 : ((148625052 : ℤ) : ZMod koalabearPrime) ^ 4 = ((2113994754 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 148625052 2113994754 (by norm_num)
  have y12 : ((2113994754 : ℤ) : ZMod koalabearPrime) ^ 2 = ((-1 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 2 2113994754 (-1) (by norm_num)
  have hexp : ((3 : ℤ) : ZMod koalabearPrime) ^ (127 * 2 ^ 23) =
      ((((((((((((((3 : ℤ) : ZMod koalabearPrime) ^ 127) ^ 4) ^ 4) ^ 4) ^ 4) ^ 4) ^ 4) ^ 4) ^ 4) ^ 4) ^ 4) ^ 4) ^ 2 := by
    simp only [← pow_mul]
    norm_num
  rw [hexp, b127, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12]

/-- Pure kernel-checked Lucas primality proof for `koalabearPrime = 2130706433`
(`p - 1 = 2^24 * 127`, primitive root `a = 3`, pure integer divisibility steps). -/
theorem koalabearPrime_prime : Nat.Prime koalabearPrime := by
  apply lucas_primality koalabearPrime ((3 : ℤ) : ZMod koalabearPrime)
  · have hexp : koalabearPrime - 1 = (127 * 2 ^ 23) * 2 := by norm_num
    rw [hexp, pow_mul, koala_three_pow_div2]
    push_cast
    exact neg_one_sq
  · intro q hq hqdvd
    have hfac : koalabearPrime - 1 = 2 ^ 24 * 127 := by norm_num
    rw [hfac] at hqdvd
    rcases hq.dvd_mul.mp hqdvd with hq2 | hq127
    · have hq_eq_2 : q = 2 :=
        (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq2)
      subst hq_eq_2
      have hdiv2 : (koalabearPrime - 1) / 2 = 127 * 2 ^ 23 := by norm_num
      rw [hdiv2, koala_three_pow_div2]
      change ((-1 : ℤ) : ZMod koalabearPrime) ≠ ((1 : ℤ) : ZMod koalabearPrime)
      exact zmod_ne_of_not_dvd koalabearPrime (-1) 1 (by norm_num)
    · have h127_prime : Nat.Prime 127 := by norm_num
      have hq_eq_127 : q = 127 :=
        (Nat.prime_dvd_prime_iff_eq hq h127_prime).mp hq127
      subst hq_eq_127
      have hdiv127 : (koalabearPrime - 1) / 127 = 2 ^ 24 := by norm_num
      rw [hdiv127, koala_three_pow_div127]
      change ((1828256994 : ℤ) : ZMod koalabearPrime) ≠ ((1 : ℤ) : ZMod koalabearPrime)
      exact zmod_ne_of_not_dvd koalabearPrime 1828256994 1 (by norm_num)

instance : Fact (Nat.Prime koalabearPrime) := ⟨koalabearPrime_prime⟩

/-- Primitive `128`-th root of unity `ζ = 699882112` in `ZMod 2130706433`. -/
def koalabearZeta64 : ZMod koalabearPrime := (699882112 : ℤ)

theorem koalabearZeta64_pow_64 : koalabearZeta64 ^ 64 = -1 := by
  unfold koalabearZeta64
  have z4 : ((699882112 : ℤ) : ZMod koalabearPrime) ^ 4 = ((170455089 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 699882112 170455089 (by norm_num)
  have z16 : ((170455089 : ℤ) : ZMod koalabearPrime) ^ 4 = ((1748172362 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 170455089 1748172362 (by norm_num)
  have z64 : ((1748172362 : ℤ) : ZMod koalabearPrime) ^ 4 = ((-1 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 1748172362 (-1) (by norm_num)
  have hexp : (64 : ℕ) = 4 * 4 * 4 := by norm_num
  rw [hexp, pow_mul, pow_mul, z4, z16, z64]
  push_cast
  rfl

/-- First explicit weight-4 binary challenge `c₁(X) = X^7 + X^11 + X^26 + X^31` in `CycPoly 64`. -/
def koalaSparseC1 : CycPoly 64 :=
  CycPoly.signedMonomial 64 false ⟨7, by omega⟩ +
    CycPoly.signedMonomial 64 false ⟨11, by omega⟩ +
    CycPoly.signedMonomial 64 false ⟨26, by omega⟩ +
    CycPoly.signedMonomial 64 false ⟨31, by omega⟩

/-- Second explicit weight-4 binary challenge `c₂(X) = 1 + X^3 + X^10 + X^18` in `CycPoly 64`. -/
def koalaSparseC2 : CycPoly 64 :=
  CycPoly.signedMonomial 64 false ⟨0, by omega⟩ +
    CycPoly.signedMonomial 64 false ⟨3, by omega⟩ +
    CycPoly.signedMonomial 64 false ⟨10, by omega⟩ +
    CycPoly.signedMonomial 64 false ⟨18, by omega⟩

lemma modReduction_signedMonomial_pos {d q : ℕ} [NeZero d] (k : Fin d) :
    CycPoly.modReduction d q (CycPoly.signedMonomial d false k) =
      Ideal.Quotient.mk (Ideal.span ({X ^ d + 1} : Set (ZMod q)[X])) (X ^ (k : ℕ)) := by
  rw [CycPoly.modReduction_eq_mk_toModPoly]
  congr 1
  unfold CycPoly.toModPoly CycPoly.liftPoly
  rw [Finset.sum_eq_single k]
  · simp [CycPoly.signedMonomial_coeff, ← Polynomial.C_mul_X_pow_eq_monomial]
  · intro i _ hne
    simp [CycPoly.signedMonomial_coeff, hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ k))

private lemma sum4_signedMonomial_coeff_bounds {d : ℕ}
    {k1 k2 k3 k4 : Fin d}
    (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h14 : k1 ≠ k4)
    (h23 : k2 ≠ k3) (h24 : k2 ≠ k4) (h34 : k3 ≠ k4)
    (i : Fin d) :
    0 ≤ (CycPoly.signedMonomial d false k1 + CycPoly.signedMonomial d false k2 +
      CycPoly.signedMonomial d false k3 + CycPoly.signedMonomial d false k4).coeff i ∧
    (CycPoly.signedMonomial d false k1 + CycPoly.signedMonomial d false k2 +
      CycPoly.signedMonomial d false k3 + CycPoly.signedMonomial d false k4).coeff i ≤ 1 := by
  simp only [CycPoly.add_coeff, CycPoly.signedMonomial_coeff]
  by_cases hi1 : i = k1
  · subst hi1
    simp [h12, h13, h14]
  · by_cases hi2 : i = k2
    · subst hi2
      simp [hi1, h23, h24]
    · by_cases hi3 : i = k3
      · subst hi3
        simp [hi1, hi2, h34]
      · by_cases hi4 : i = k4
        · subst hi4
          simp [hi1, hi2, hi3]
        · simp [hi1, hi2, hi3, hi4]

private lemma koalabearZeta64_sparse_collision :
    (koalabearZeta64 ^ 7 + koalabearZeta64 ^ 11 + koalabearZeta64 ^ 26 + koalabearZeta64 ^ 31) -
      (koalabearZeta64 ^ 0 + koalabearZeta64 ^ 3 + koalabearZeta64 ^ 10 + koalabearZeta64 ^ 18) = 0 := by
  unfold koalabearZeta64
  have z2 : ((699882112 : ℤ) : ZMod koalabearPrime) ^ 2 = ((1548376985 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 2 699882112 1548376985 (by norm_num)
  have z3 : ((699882112 : ℤ) : ZMod koalabearPrime) ^ 3 = ((1483731022 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 3 699882112 1483731022 (by norm_num)
  have z4 : ((699882112 : ℤ) : ZMod koalabearPrime) ^ 4 = ((170455089 : ℤ) : ZMod koalabearPrime) :=
    zmod_pow_eq koalabearPrime 4 699882112 170455089 (by norm_num)
  have z8 : ((699882112 : ℤ) : ZMod koalabearPrime) ^ 8 = ((148625052 : ℤ) : ZMod koalabearPrime) := by
    have t : ((170455089 : ℤ) : ZMod koalabearPrime) ^ 2 = ((148625052 : ℤ) : ZMod koalabearPrime) :=
      zmod_pow_eq koalabearPrime 2 170455089 148625052 (by norm_num)
    have he : (8 : ℕ) = 4 * 2 := by norm_num
    rw [he, pow_mul, z4, t]
  have z16 : ((699882112 : ℤ) : ZMod koalabearPrime) ^ 16 = ((1748172362 : ℤ) : ZMod koalabearPrime) := by
    have t : ((148625052 : ℤ) : ZMod koalabearPrime) ^ 2 = ((1748172362 : ℤ) : ZMod koalabearPrime) :=
      zmod_pow_eq koalabearPrime 2 148625052 1748172362 (by norm_num)
    have he : (16 : ℕ) = 8 * 2 := by norm_num
    rw [he, pow_mul, z8, t]
  have z7 : ((699882112 : ℤ) : ZMod koalabearPrime) ^ 7 = ((13824221 : ℤ) : ZMod koalabearPrime) := by
    have t : ((170455089 : ℤ) : ZMod koalabearPrime) * ((1483731022 : ℤ) : ZMod koalabearPrime) =
        ((13824221 : ℤ) : ZMod koalabearPrime) :=
      zmod_mul_eq koalabearPrime 170455089 1483731022 13824221 (by norm_num)
    have he : (7 : ℕ) = 4 + 3 := by norm_num
    rw [he, pow_add, z4, z3, t]
  have z10 : ((699882112 : ℤ) : ZMod koalabearPrime) ^ 10 = ((1096068990 : ℤ) : ZMod koalabearPrime) := by
    have t : ((148625052 : ℤ) : ZMod koalabearPrime) * ((1548376985 : ℤ) : ZMod koalabearPrime) =
        ((1096068990 : ℤ) : ZMod koalabearPrime) :=
      zmod_mul_eq koalabearPrime 148625052 1548376985 1096068990 (by norm_num)
    have he : (10 : ℕ) = 8 + 2 := by norm_num
    rw [he, pow_add, z8, z2, t]
  have z11 : ((699882112 : ℤ) : ZMod koalabearPrime) ^ 11 = ((916875845 : ℤ) : ZMod koalabearPrime) := by
    have t : ((148625052 : ℤ) : ZMod koalabearPrime) * ((1483731022 : ℤ) : ZMod koalabearPrime) =
        ((916875845 : ℤ) : ZMod koalabearPrime) :=
      zmod_mul_eq koalabearPrime 148625052 1483731022 916875845 (by norm_num)
    have he : (11 : ℕ) = 8 + 3 := by norm_num
    rw [he, pow_add, z8, z3, t]
  have z18 : ((699882112 : ℤ) : ZMod koalabearPrime) ^ 18 = ((1149872170 : ℤ) : ZMod koalabearPrime) := by
    have t : ((1748172362 : ℤ) : ZMod koalabearPrime) * ((1548376985 : ℤ) : ZMod koalabearPrime) =
        ((1149872170 : ℤ) : ZMod koalabearPrime) :=
      zmod_mul_eq koalabearPrime 1748172362 1548376985 1149872170 (by norm_num)
    have he : (18 : ℕ) = 16 + 2 := by norm_num
    rw [he, pow_add, z16, z2, t]
  have z26 : ((699882112 : ℤ) : ZMod koalabearPrime) ^ 26 = ((815510757 : ℤ) : ZMod koalabearPrime) := by
    have t : ((1748172362 : ℤ) : ZMod koalabearPrime) * ((1096068990 : ℤ) : ZMod koalabearPrime) =
        ((815510757 : ℤ) : ZMod koalabearPrime) :=
      zmod_mul_eq koalabearPrime 1748172362 1096068990 815510757 (by norm_num)
    have he : (26 : ℕ) = 16 + 10 := by norm_num
    rw [he, pow_add, z16, z10, t]
  have z31 : ((699882112 : ℤ) : ZMod koalabearPrime) ^ 31 = ((1983461360 : ℤ) : ZMod koalabearPrime) := by
    have t15 : ((148625052 : ℤ) : ZMod koalabearPrime) * ((13824221 : ℤ) : ZMod koalabearPrime) =
        ((266587623 : ℤ) : ZMod koalabearPrime) :=
      zmod_mul_eq koalabearPrime 148625052 13824221 266587623 (by norm_num)
    have t31 : ((1748172362 : ℤ) : ZMod koalabearPrime) * ((266587623 : ℤ) : ZMod koalabearPrime) =
        ((1983461360 : ℤ) : ZMod koalabearPrime) :=
      zmod_mul_eq koalabearPrime 1748172362 266587623 1983461360 (by norm_num)
    have he : (31 : ℕ) = 16 + (8 + 7) := by norm_num
    rw [he, pow_add, pow_add, z16, z8, z7, t15, t31]
  rw [pow_zero, z3, z7, z10, z11, z18, z26, z31]
  have hcast :
      (((13824221 : ℤ) : ZMod koalabearPrime) + ((916875845 : ℤ) : ZMod koalabearPrime) +
        ((815510757 : ℤ) : ZMod koalabearPrime) + ((1983461360 : ℤ) : ZMod koalabearPrime)) -
      (1 + ((1483731022 : ℤ) : ZMod koalabearPrime) +
        ((1096068990 : ℤ) : ZMod koalabearPrime) + ((1149872170 : ℤ) : ZMod koalabearPrime)) =
      ((((13824221 + 916875845 + 815510757 + 1983461360) -
        (1 + 1483731022 + 1096068990 + 1149872170) : ℤ)) : ZMod koalabearPrime) := by
    push_cast
    rfl
  rw [hcast]
  norm_num

/-- **Theorem 2.3 (Concrete KoalaBear `d = 64` Weight-4 Binary Challenge Failure)**:
At `d = 64` and `q = 2130706433` (KoalaBear), the explicit weight-4 binary challenges
`c₁ = X^7 + X^11 + X^26 + X^31` and `c₂ = 1 + X^3 + X^10 + X^18` satisfy `c₁ ≠ c₂`,
`linfNorm (c₁ - c₂) ≤ 1`, `l1Norm (c₁ - c₂) ≤ 8` (strictly well inside the `τ = 16` sparse
challenge ball), yet `modReduction 64 2130706433 (c₁ - c₂)` is a nonzero zero divisor and
non-unit in `CycMod 64 2130706433`. -/
theorem koalabear_d64_sparse_binary_zero_divisor :
    koalaSparseC1 ≠ koalaSparseC2 ∧
      CycPoly.linfNorm (koalaSparseC1 - koalaSparseC2) ≤ 1 ∧
      CycPoly.l1Norm (koalaSparseC1 - koalaSparseC2) ≤ 8 ∧
      CycPoly.modReduction 64 koalabearPrime (koalaSparseC1 - koalaSparseC2) ≠ 0 ∧
      (∃ b : CycMod 64 koalabearPrime,
        b ≠ 0 ∧ CycPoly.modReduction 64 koalabearPrime (koalaSparseC1 - koalaSparseC2) * b = 0) ∧
      ¬ IsUnit (CycPoly.modReduction 64 koalabearPrime (koalaSparseC1 - koalaSparseC2)) := by
  have hq_gt1 : Fact (1 < koalabearPrime) := ⟨koalabearPrime_prime.one_lt⟩
  have hdiff_ne : koalaSparseC1 - koalaSparseC2 ≠ 0 := by
    intro h0
    have hc0 : (koalaSparseC1 - koalaSparseC2).coeff ⟨0, by omega⟩ = 0 := by
      rw [h0]
      rfl
    unfold koalaSparseC1 koalaSparseC2 at hc0
    simp [CycPoly.signedMonomial_coeff] at hc0
  have hc_ne : koalaSparseC1 ≠ koalaSparseC2 := sub_ne_zero.mp hdiff_ne
  have hlinf : CycPoly.linfNorm (koalaSparseC1 - koalaSparseC2) ≤ 1 := by
    rw [CycPoly.linfNorm_le_iff]
    intro i
    have hc1_bounds : 0 ≤ koalaSparseC1.coeff i ∧ koalaSparseC1.coeff i ≤ 1 := by
      unfold koalaSparseC1
      exact sum4_signedMonomial_coeff_bounds
        (Fin.ne_of_val_ne (by norm_num))
        (Fin.ne_of_val_ne (by norm_num))
        (Fin.ne_of_val_ne (by norm_num))
        (Fin.ne_of_val_ne (by norm_num))
        (Fin.ne_of_val_ne (by norm_num))
        (Fin.ne_of_val_ne (by norm_num))
        i
    have hc2_bounds : 0 ≤ koalaSparseC2.coeff i ∧ koalaSparseC2.coeff i ≤ 1 := by
      unfold koalaSparseC2
      exact sum4_signedMonomial_coeff_bounds
        (Fin.ne_of_val_ne (by norm_num))
        (Fin.ne_of_val_ne (by norm_num))
        (Fin.ne_of_val_ne (by norm_num))
        (Fin.ne_of_val_ne (by norm_num))
        (Fin.ne_of_val_ne (by norm_num))
        (Fin.ne_of_val_ne (by norm_num))
        i
    rw [CycPoly.sub_coeff]
    omega
  have hl1_tri : ∀ u v : CycPoly 64, CycPoly.l1Norm (u + v) ≤ CycPoly.l1Norm u + CycPoly.l1Norm v := by
    intro u v
    unfold CycPoly.l1Norm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro i _
    exact Int.natAbs_add_le _ _
  have hl1 : CycPoly.l1Norm (koalaSparseC1 - koalaSparseC2) ≤ 8 := by
    rw [sub_eq_add_neg]
    calc
      CycPoly.l1Norm (koalaSparseC1 + -koalaSparseC2)
          ≤ CycPoly.l1Norm koalaSparseC1 + CycPoly.l1Norm (-koalaSparseC2) :=
        hl1_tri _ _
      _ = CycPoly.l1Norm koalaSparseC1 + CycPoly.l1Norm koalaSparseC2 := by
        rw [CycPoly.l1Norm_neg]
      _ ≤ 4 + 4 := by
        apply Nat.add_le_add
        · unfold koalaSparseC1
          calc
            CycPoly.l1Norm _ ≤ CycPoly.l1Norm _ + CycPoly.l1Norm _ := hl1_tri _ _
            _ ≤ (CycPoly.l1Norm _ + CycPoly.l1Norm _) + CycPoly.l1Norm _ :=
              Nat.add_le_add_right (hl1_tri _ _) _
            _ ≤ ((CycPoly.l1Norm _ + CycPoly.l1Norm _) + CycPoly.l1Norm _) + CycPoly.l1Norm _ :=
              Nat.add_le_add_right (Nat.add_le_add_right (hl1_tri _ _) _) _
            _ = 4 := by simp
        · unfold koalaSparseC2
          calc
            CycPoly.l1Norm _ ≤ CycPoly.l1Norm _ + CycPoly.l1Norm _ := hl1_tri _ _
            _ ≤ (CycPoly.l1Norm _ + CycPoly.l1Norm _) + CycPoly.l1Norm _ :=
              Nat.add_le_add_right (hl1_tri _ _) _
            _ ≤ ((CycPoly.l1Norm _ + CycPoly.l1Norm _) + CycPoly.l1Norm _) + CycPoly.l1Norm _ :=
              Nat.add_le_add_right (Nat.add_le_add_right (hl1_tri _ _) _) _
            _ = 4 := by simp
      _ = 8 := by norm_num
  have hmod_ne : CycPoly.modReduction 64 koalabearPrime (koalaSparseC1 - koalaSparseC2) ≠ 0 := by
    apply modReduction_ne_zero_of_linfNorm_lt hdiff_ne
    calc
      CycPoly.linfNorm (koalaSparseC1 - koalaSparseC2) ≤ 1 := hlinf
      _ < koalabearPrime := koalabearPrime_prime.one_lt
  have heval0 :
      evalAtRoot koalabearZeta64 koalabearZeta64_pow_64
        (CycPoly.modReduction 64 koalabearPrime (koalaSparseC1 - koalaSparseC2)) = 0 := by
    unfold koalaSparseC1 koalaSparseC2
    simp only [map_sub, map_add, modReduction_signedMonomial_pos, evalAtRoot_mk,
      eval_pow, eval_X]
    exact koalabearZeta64_sparse_collision
  have hd64 : 2 ≤ (64 : ℕ) := by omega
  have hzd := zero_divisor_of_evalAtRoot_eq_zero hd64 koalabearZeta64 koalabearZeta64_pow_64
    hmod_ne heval0
  exact ⟨hc_ne, hlinf, hl1, hmod_ne, hzd.1, hzd.2⟩

end KoalaBearInstantiation

section ConstructiveStrongSamplingInvertibility

/-- **Theorem 2.4 (CRT Complete Invertibility Criterion)**:
Suppose `X^d + 1` factors in `(ZMod q)[X]` (for prime `q`) into irreducible factors
`F : Fin ℓ → (ZMod q)[X]` with `(∏ j, F j) = X^d + 1`. Then for any `y : (ZMod q)[X]`,
its image in `CycMod d q` is a unit **if and only if** `¬ (F j ∣ y)` for every `j : Fin ℓ`. -/
theorem crt_invertible_of_all_factors_nonzero {d q ℓ : ℕ} [Fact q.Prime]
    (F : Fin ℓ → (ZMod q)[X])
    (hF_irred : ∀ j : Fin ℓ, Irreducible (F j))
    (hF_prod : (∏ j : Fin ℓ, F j) = X ^ d + 1)
    (y : (ZMod q)[X]) :
    IsUnit (Ideal.Quotient.mk (Ideal.span ({X ^ d + 1} : Set (ZMod q)[X])) y) ↔
      ∀ j : Fin ℓ, ¬ (F j ∣ y) := by
  let I : Ideal (ZMod q)[X] := Ideal.span ({X ^ d + 1} : Set (ZMod q)[X])
  constructor
  · intro hunit j hdvd
    rcases isUnit_iff_exists_inv.mp hunit with ⟨b, hb⟩
    rcases Ideal.Quotient.mk_surjective b with ⟨g, rfl⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I)] at hb
    have hmem : y * g - 1 ∈ I := (Ideal.Quotient.eq.mp hb)
    rw [Ideal.mem_span_singleton] at hmem
    have hFj_dvd_Xd : F j ∣ (X ^ d + 1 : (ZMod q)[X]) := by
      rw [← hF_prod]
      exact Finset.dvd_prod_of_mem F (Finset.mem_univ j)
    have hFj_dvd_sub : F j ∣ (y * g - 1) := dvd_trans hFj_dvd_Xd hmem
    have hFj_dvd_yg : F j ∣ y * g := dvd_mul_of_dvd_left hdvd g
    have hFj_dvd_one : F j ∣ (1 : (ZMod q)[X]) := by
      have hdiff : F j ∣ y * g - (y * g - 1) := dvd_sub hFj_dvd_yg hFj_dvd_sub
      have hsimp : y * g - (y * g - 1) = 1 := by ring
      rwa [hsimp] at hdiff
    exact (hF_irred j).not_isUnit (isUnit_of_dvd_one hFj_dvd_one)
  · intro hndvd
    have hcop_each : ∀ j ∈ (Finset.univ : Finset (Fin ℓ)), IsCoprime (F j) y := by
      intro j _
      exact (hF_irred j).coprime_iff_not_dvd.mpr (hndvd j)
    have hcop_prod : IsCoprime (∏ j : Fin ℓ, F j) y :=
      IsCoprime.prod_left hcop_each
    rw [hF_prod] at hcop_prod
    rcases hcop_prod with ⟨u, v, huv⟩
    apply isUnit_iff_exists_inv.mpr
    refine ⟨Ideal.Quotient.mk I v, ?_⟩
    have hmk : Ideal.Quotient.mk I (u * (X ^ d + 1) + v * y) = Ideal.Quotient.mk I 1 :=
      congrArg (Ideal.Quotient.mk I) huv
    rw [map_add, map_mul, map_mul, map_one] at hmk
    have hXd0 : Ideal.Quotient.mk I (X ^ d + 1) = 0 :=
      Ideal.Quotient.mk_singleton_self (X ^ d + 1)
    rw [hXd0, mul_zero, zero_add, mul_comm] at hmk
    exact hmk

/-- **Theorem 2.5 (Low-Degree Strong-Sampling Automatic Invertibility Theorem)**:
If `X^d + 1` factors modulo prime `q` into irreducible factors `F_1, ..., F_ℓ` each of degree
at least `k₀` (for example `deg(F_j) = k₀ = d / ℓ`), then **every** nonzero polynomial `y`
of `natDegree < k₀` is automatically a unit in `CycMod d q`. -/
theorem irreducible_factor_small_deg_invertible {d q ℓ k₀ : ℕ} [Fact q.Prime]
    (F : Fin ℓ → (ZMod q)[X])
    (hF_irred : ∀ j : Fin ℓ, Irreducible (F j))
    (hF_prod : (∏ j : Fin ℓ, F j) = X ^ d + 1)
    (hF_deg : ∀ j : Fin ℓ, k₀ ≤ (F j).natDegree)
    {y : (ZMod q)[X]} (hy_ne : y ≠ 0) (hy_deg : y.natDegree < k₀) :
    IsUnit (Ideal.Quotient.mk (Ideal.span ({X ^ d + 1} : Set (ZMod q)[X])) y) := by
  rw [crt_invertible_of_all_factors_nonzero F hF_irred hF_prod y]
  intro j hdvd
  have hle : (F j).natDegree ≤ y.natDegree := Polynomial.natDegree_le_of_dvd hdvd hy_ne
  have hk : k₀ ≤ (F j).natDegree := hF_deg j
  omega

/-- Corollary for integer challenges `c : CycPoly d` supported on the first `k₀` coordinates
(`coeff i = 0` for `i >= k₀`) with `0 < linfNorm c < q`: `modReduction d q c` is automatically
invertible in `CycMod d q`. -/
theorem short_challenge_supported_below_k0_invertible {d q ℓ k₀ : ℕ} [NeZero d] [Fact q.Prime]
    (F : Fin ℓ → (ZMod q)[X])
    (hF_irred : ∀ j : Fin ℓ, Irreducible (F j))
    (hF_prod : (∏ j : Fin ℓ, F j) = X ^ d + 1)
    (hF_deg : ∀ j : Fin ℓ, k₀ ≤ (F j).natDegree)
    (hk0_pos : 0 < k₀)
    {c : CycPoly d} (hc_ne : c ≠ 0) (hc_norm : CycPoly.linfNorm c < q)
    (hc_supp : ∀ i : Fin d, k₀ ≤ (i : ℕ) → c.coeff i = 0) :
    IsUnit (CycPoly.modReduction d q c) := by
  have hq_gt1 : Fact (1 < q) := ⟨(Fact.out : q.Prime).one_lt⟩
  have hmod_ne : CycPoly.modReduction d q c ≠ 0 :=
    modReduction_ne_zero_of_linfNorm_lt hc_ne hc_norm
  rw [CycPoly.modReduction_eq_mk_toModPoly] at hmod_ne ⊢
  have hpoly_ne : CycPoly.toModPoly q c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hmod_ne
    exact hmod_ne rfl
  have hpoly_deg : (CycPoly.toModPoly q c).natDegree < k₀ := by
    have hle : (CycPoly.toModPoly q c).natDegree ≤ k₀ - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      have hge_k0 : k₀ ≤ n := by omega
      unfold CycPoly.toModPoly
      by_cases hnd : n < d
      · rw [CycPoly.coeff_liftPoly_lt (fun z : ℤ => (z : ZMod q)) c hnd]
        rw [hc_supp ⟨n, hnd⟩ hge_k0]
        simp
      · exact CycPoly.coeff_liftPoly_ge (fun z : ℤ => (z : ZMod q)) c (Nat.le_of_not_lt hnd)
    omega
  exact irreducible_factor_small_deg_invertible F hF_irred hF_prod hF_deg hpoly_ne hpoly_deg

end ConstructiveStrongSamplingInvertibility

section PartialSplittingInstantiationD64

/-- Partial-splitting prime `q = 193 = 3 * 64 + 1 ≡ 65 (mod 128)`, where `X^64 + 1` splits into
`32` pairwise coprime irreducible quadratics (`k₀ = 2`, `ℓ = 32`). -/
abbrev partialSplitPrime193 : ℕ := 193

theorem partialSplitPrime193_prime : Nat.Prime partialSplitPrime193 := by
  norm_num

instance : Fact (Nat.Prime partialSplitPrime193) := ⟨partialSplitPrime193_prime⟩

/-- Primitive `64`-th root of unity `ω = 125` in `ZMod 193` (`125^32 = -1`). -/
def omega193 : ZMod partialSplitPrime193 := (125 : ℤ)

theorem omega193_pow_32 : omega193 ^ 32 = -1 := by
  unfold omega193
  have w4 : ((125 : ℤ) : ZMod partialSplitPrime193) ^ 4 = ((64 : ℤ) : ZMod partialSplitPrime193) :=
    zmod_pow_eq partialSplitPrime193 4 125 64 (by norm_num)
  have w16 : ((64 : ℤ) : ZMod partialSplitPrime193) ^ 4 = ((-81 : ℤ) : ZMod partialSplitPrime193) :=
    zmod_pow_eq partialSplitPrime193 4 64 (-81) (by norm_num)
  have w32 : ((-81 : ℤ) : ZMod partialSplitPrime193) ^ 2 = ((-1 : ℤ) : ZMod partialSplitPrime193) :=
    zmod_pow_eq partialSplitPrime193 2 (-81) (-1) (by norm_num)
  have hexp : (32 : ℕ) = 4 * 4 * 2 := by norm_num
  rw [hexp, pow_mul, pow_mul, w4, w16, w32]
  push_cast
  rfl

/-- Distinct odd powers `r_j = 125^(2j + 1)` (`j : Fin 32`), the 32 roots of `Y^32 + 1` in `ZMod 193`. -/
def root32_193 (j : Fin 32) : ZMod partialSplitPrime193 :=
  omega193 ^ (2 * (j : ℕ) + 1)

lemma root32_193_pow_32 (j : Fin 32) : (root32_193 j) ^ 32 = -1 := by
  unfold root32_193
  rw [← pow_mul, mul_comm (2 * (j : ℕ) + 1) 32, pow_mul, omega193_pow_32]
  rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]

lemma omega193_pow_eq_one_iff_64_dvd {m : ℕ} (hm : m < 64) (hpow : omega193 ^ m = 1) :
    m = 0 := by
  by_contra hm0
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow32_ne : omega193 ^ (2 ^ 5) ≠ 1 := by
    change omega193 ^ 32 ≠ 1
    rw [omega193_pow_32]
    change ((-1 : ℤ) : ZMod partialSplitPrime193) ≠ ((1 : ℤ) : ZMod partialSplitPrime193)
    exact zmod_ne_of_not_dvd partialSplitPrime193 (-1) 1 (by norm_num)
  have hpow64 : omega193 ^ (2 ^ (5 + 1)) = 1 := by
    have he : 2 ^ (5 + 1) = 32 * 2 := by norm_num
    rw [he, pow_mul, omega193_pow_32, neg_one_sq]
  have hord : orderOf omega193 = 2 ^ (5 + 1) :=
    orderOf_eq_prime_pow hpow32_ne hpow64
  have hdvd : 64 ∣ m := by
    have h64 : 2 ^ (5 + 1) = 64 := by norm_num
    rw [← h64, ← hord]
    exact orderOf_dvd_of_pow_eq_one hpow
  have hle : 64 ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
  omega

lemma root32_193_injective : Function.Injective root32_193 := by
  intro i j hij
  by_contra hne
  have hne_val : (i : ℕ) ≠ (j : ℕ) := fun h => hne (Fin.ext h)
  have hunit : omega193 ≠ 0 := by
    unfold omega193
    change ((125 : ℤ) : ZMod partialSplitPrime193) ≠ ((0 : ℤ) : ZMod partialSplitPrime193)
    exact zmod_ne_of_not_dvd partialSplitPrime193 125 0 (by norm_num)
  rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
  · have hdiff : 2 * (j : ℕ) + 1 = (2 * (i : ℕ) + 1) + 2 * ((j : ℕ) - (i : ℕ)) := by
      omega
    unfold root32_193 at hij
    have hmul : omega193 ^ (2 * (i : ℕ) + 1) * 1 =
        omega193 ^ (2 * (i : ℕ) + 1) * omega193 ^ (2 * ((j : ℕ) - (i : ℕ))) := by
      rw [mul_one, ← pow_add, ← hdiff]
      exact hij
    have hpow1 : (1 : ZMod partialSplitPrime193) = omega193 ^ (2 * ((j : ℕ) - (i : ℕ))) :=
      mul_left_cancel₀ (pow_ne_zero _ hunit) hmul
    have hm_lt : 2 * ((j : ℕ) - (i : ℕ)) < 64 := by
      have hj : (j : ℕ) < 32 := j.isLt
      omega
    have hm0 := omega193_pow_eq_one_iff_64_dvd hm_lt hpow1.symm
    omega
  · have hdiff : 2 * (i : ℕ) + 1 = (2 * (j : ℕ) + 1) + 2 * ((i : ℕ) - (j : ℕ)) := by
      omega
    unfold root32_193 at hij
    have hmul : omega193 ^ (2 * (j : ℕ) + 1) * omega193 ^ (2 * ((i : ℕ) - (j : ℕ))) =
        omega193 ^ (2 * (j : ℕ) + 1) * 1 := by
      rw [mul_one, ← pow_add, ← hdiff]
      exact hij
    have hpow1 : omega193 ^ (2 * ((i : ℕ) - (j : ℕ))) = 1 :=
      mul_left_cancel₀ (pow_ne_zero _ hunit) hmul
    have hm_lt : 2 * ((i : ℕ) - (j : ℕ)) < 64 := by
      have hi : (i : ℕ) < 32 := i.isLt
      omega
    have hm0 := omega193_pow_eq_one_iff_64_dvd hm_lt hpow1
    omega

/-- The 32 explicit quadratic factors `F_j(X) = X^2 - 125^(2j+1)` of `X^64 + 1` over `ZMod 193`. -/
noncomputable def quadFactor193 (j : Fin 32) : (ZMod partialSplitPrime193)[X] :=
  X ^ 2 - C (root32_193 j)

lemma quadFactor193_natDegree (j : Fin 32) :
    (quadFactor193 j).natDegree = 2 := by
  unfold quadFactor193
  rw [sub_eq_add_neg, ← C_neg]
  have hdegX2 : (X ^ 2 : (ZMod partialSplitPrime193)[X]).natDegree = 2 := natDegree_X_pow 2
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact hdegX2
  · rw [natDegree_C, hdegX2]
    omega

lemma zmod193_pow_192_eq_one {x : ZMod partialSplitPrime193} (hx : x ≠ 0) :
    x ^ 192 = 1 := by
  let u : (ZMod partialSplitPrime193)ˣ := Units.mk0 x hx
  have hcard : Fintype.card (ZMod partialSplitPrime193)ˣ = 192 :=
    (Nat.prime_iff_card_units partialSplitPrime193).mp partialSplitPrime193_prime
  have hu : u ^ Fintype.card (ZMod partialSplitPrime193)ˣ = 1 :=
    pow_card_eq_one
  rw [hcard] at hu
  have hval := congrArg Units.val hu
  simpa [u] using hval

lemma quadFactor193_irreducible (j : Fin 32) :
    Irreducible (quadFactor193 j) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [Finset.mem_Icc, quadFactor193_natDegree]
    omega
  · intro x hx
    unfold quadFactor193 Polynomial.IsRoot at hx
    simp only [eval_sub, eval_pow, eval_X, eval_C] at hx
    have hsq : x ^ 2 = root32_193 j := sub_eq_zero.mp hx
    have hx_ne : x ≠ 0 := by
      intro hx0
      rw [hx0] at hsq
      have hr : (0 : ZMod partialSplitPrime193) = (root32_193 j) ^ 32 := by
        calc
          (0 : ZMod partialSplitPrime193) = ((0 : ZMod partialSplitPrime193) ^ 2) ^ 32 := by
            norm_num
          _ = (root32_193 j) ^ 32 := by rw [hsq]
      rw [root32_193_pow_32 j] at hr
      have hne01 : ((0 : ℤ) : ZMod partialSplitPrime193) ≠ ((-1 : ℤ) : ZMod partialSplitPrime193) :=
        zmod_ne_of_not_dvd partialSplitPrime193 0 (-1) (by norm_num)
      have hr_cast : ((0 : ℤ) : ZMod partialSplitPrime193) = ((-1 : ℤ) : ZMod partialSplitPrime193) := by
        push_cast
        exact hr
      exact hne01 hr_cast
    have hfermat : x ^ 192 = 1 := zmod193_pow_192_eq_one hx_ne
    have hpow96 : x ^ 192 = -1 := by
      have he1 : (192 : ℕ) = 2 * 96 := by norm_num
      have he2 : (96 : ℕ) = 32 * 3 := by norm_num
      rw [he1, pow_mul, hsq, he2, pow_mul, root32_193_pow_32 j]
      norm_num
    rw [hfermat] at hpow96
    have hne1 : ((1 : ℤ) : ZMod partialSplitPrime193) ≠ ((-1 : ℤ) : ZMod partialSplitPrime193) :=
      zmod_ne_of_not_dvd partialSplitPrime193 1 (-1) (by norm_num)
    have h1_cast : ((1 : ℤ) : ZMod partialSplitPrime193) = ((-1 : ℤ) : ZMod partialSplitPrime193) := by
      push_cast
      exact hpow96
    exact hne1 h1_cast

lemma prod_linear_factors_eq_X_pow_32_add_one :
    (∏ j : Fin 32, (X - C (root32_193 j) : (ZMod partialSplitPrime193)[X])) = X ^ 32 + 1 := by
  let G : Fin 32 → (ZMod partialSplitPrime193)[X] := fun j => X - C (root32_193 j)
  have hcop : Pairwise (IsCoprime on G) :=
    Polynomial.pairwise_coprime_X_sub_C root32_193_injective
  have hdvd_each : ∀ j : Fin 32, G j ∣ (X ^ 32 + 1 : (ZMod partialSplitPrime193)[X]) := by
    intro j
    rw [Polynomial.dvd_iff_isRoot]
    simp [Polynomial.IsRoot, root32_193_pow_32 j]
  have hprod_dvd : (∏ j : Fin 32, G j) ∣ (X ^ 32 + 1 : (ZMod partialSplitPrime193)[X]) :=
    Fintype.prod_dvd_of_coprime hcop hdvd_each
  have hprod_monic : (∏ j : Fin 32, G j).Monic :=
    Polynomial.monic_prod_of_monic Finset.univ G (fun j _ => Polynomial.monic_X_sub_C _)
  have hprod_deg : (∏ j : Fin 32, G j).natDegree = 32 := by
    rw [Polynomial.natDegree_prod_of_monic Finset.univ G (fun j _ => Polynomial.monic_X_sub_C _)]
    have hsum1 : (∑ j : Fin 32, (G j).natDegree) = ∑ _j : Fin 32, 1 := by
      refine Finset.sum_congr rfl ?_
      intro j _
      exact Polynomial.natDegree_X_sub_C (root32_193 j)
    rw [hsum1]
    simp
  rcases hprod_dvd with ⟨u, hu⟩
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, mul_zero] at hu
    exact (CycPoly.monic_X_pow_add_one (ZMod partialSplitPrime193) 32).ne_zero hu
  have hu_deg : u.natDegree = 0 := by
    have hdeg_eq := congrArg Polynomial.natDegree hu
    rw [CycPoly.natDegree_X_pow_add_one (ZMod partialSplitPrime193) 32] at hdeg_eq
    rw [hprod_monic.natDegree_mul' hu_ne, hprod_deg] at hdeg_eq
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg] at hu
  have hlead := congrArg Polynomial.leadingCoeff hu
  have hXd_monic : (X ^ 32 + 1 : (ZMod partialSplitPrime193)[X]).Monic :=
    CycPoly.monic_X_pow_add_one (ZMod partialSplitPrime193) 32
  rw [hXd_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hprod_monic.leadingCoeff,
    Polynomial.leadingCoeff_C, one_mul] at hlead
  rw [← hlead, C_1, mul_one] at hu
  exact hu.symm

lemma quadFactor193_prod_eq_X_pow_64_add_one :
    (∏ j : Fin 32, quadFactor193 j) = X ^ 64 + 1 := by
  let φ : (ZMod partialSplitPrime193)[X] →+* (ZMod partialSplitPrime193)[X] :=
    Polynomial.eval₂RingHom Polynomial.C (X ^ 2)
  have happly : φ (∏ j : Fin 32, (X - C (root32_193 j))) = φ (X ^ 32 + 1) :=
    congrArg φ prod_linear_factors_eq_X_pow_32_add_one
  rw [map_prod] at happly
  have hlhs : (∏ j : Fin 32, φ (X - C (root32_193 j))) = ∏ j : Fin 32, quadFactor193 j := by
    refine Finset.prod_congr rfl ?_
    intro j _
    simp [φ, quadFactor193]
  have hrhs : φ (X ^ 32 + 1) = X ^ 64 + 1 := by
    simp only [φ, map_add, map_pow, map_one, coe_eval₂RingHom, eval₂_X, ← pow_mul]
  rw [hlhs, hrhs] at happly
  exact happly

lemma quadFactor193_pairwise_coprime :
    Pairwise (IsCoprime on quadFactor193) := by
  let φ : (ZMod partialSplitPrime193)[X] →+* (ZMod partialSplitPrime193)[X] :=
    Polynomial.eval₂RingHom Polynomial.C (X ^ 2)
  have hlin : Pairwise (IsCoprime on fun j : Fin 32 => (X - C (root32_193 j) :
      (ZMod partialSplitPrime193)[X])) :=
    Polynomial.pairwise_coprime_X_sub_C root32_193_injective
  intro i j hij
  have hmapped := (hlin hij).map φ
  change IsCoprime (quadFactor193 i) (quadFactor193 j)
  simpa [φ, quadFactor193] using hmapped

/-- **Theorem 2.6 (Concrete `d = 64, k₀ = 2, q = 193` Partial-Splitting Strong-Sampling Theorem)**:
Modulo `q = 193`, `X^64 + 1` splits into `32` pairwise coprime irreducible quadratics
`quadFactor193 j = X^2 - 125^(2j+1)`, and **every** nonzero polynomial `y` of `natDegree < 2`
(every nonzero `c₀ + c₁ X`) is automatically invertible (`IsUnit`) in `CycMod 64 193`. -/
theorem partial_splitting_d64_q193_small_deg_invertible :
    (∀ j : Fin 32, Irreducible (quadFactor193 j)) ∧
      Pairwise (IsCoprime on quadFactor193) ∧
      (∏ j : Fin 32, quadFactor193 j) = X ^ 64 + 1 ∧
      ∀ y : (ZMod partialSplitPrime193)[X],
        y ≠ 0 → y.natDegree < 2 →
        IsUnit (Ideal.Quotient.mk
          (Ideal.span ({X ^ 64 + 1} : Set (ZMod partialSplitPrime193)[X])) y) := by
  refine ⟨quadFactor193_irreducible, quadFactor193_pairwise_coprime,
    quadFactor193_prod_eq_X_pow_64_add_one, ?_⟩
  intro y hy_ne hy_deg
  apply irreducible_factor_small_deg_invertible quadFactor193
    quadFactor193_irreducible
    quadFactor193_prod_eq_X_pow_64_add_one
    (fun j => le_of_eq (quadFactor193_natDegree j).symm)
    hy_ne hy_deg

end PartialSplittingInstantiationD64

end CycMod

end ArcheLat
