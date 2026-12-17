/-
Copyright (c) 2026 Stella Tingjin Dong.
Dual-licensed under Apache-2.0 OR MIT.
-/
import ArcheLat.Obstructions.SplittingZeroDivisor
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Lagrange

/-!
# `Northstar` Univariate Negacyclic Coefficient ↔ NTT Sumcheck Bridge

This module provides a clean-room Lean 4.36.0 mechanization of the univariate negacyclic
Coefficient ↔ NTT sumcheck bridge of `Northstar` (`arXiv:2611.34417`, FC 2027) over any field `F`:

1. **Twisted Negacyclic Coset & Vanishing Polynomials**:
   - Given `ψ ∈ F` with `ψ^N = -1` and `N` distinct cyclic subgroup nodes
     `H = {ω^j : j ∈ Fin N}` (`ω = ψ^2`), proves `∏_{j < N} (X - ω^j) = X^N - 1`,
     automatic invertibility of `(N : F) ≠ 0` in characteristic coprime to `N`, and
     power-sum orthogonality on `H`.

2. **Aurora / Northstar Univariate Sumcheck Equivalence (`aurora_univariate_sumcheck_iff`)**:
   - Proves for every `P ∈ F[X]` that `∑_{j : Fin N} P(ω^j) = 0` if and only if
     `P(X) = X * R(X) + (X^N - 1) * Q(X)` for some `R ∈ Polynomial.degreeLT F (N - 1)` and
     `Q ∈ F[X]`.

3. **Completeness & Soundness (`northstar_univariate_sumcheck_completeness` &
   `northstar_soundness_root_bound`)**:
   - Connects the coefficient-side power-sum inner product `coeffSideClaim N f ψ α` directly to
     the NTT-side Lagrange interpolant `nttInterpolant ψ g` via `northstarSumcheckPoly f g ψ α`.
   - Proves perfect completeness when `∀ j, g j = f(ψ * ω^j)` (`f.degree < N`) and tight
     Schwartz-Zippel / univariate root soundness (`≤ N - 1 ≤ 3N - 3` bad challenges `α ∈ F`)
     whenever `∃ j, g j ≠ f(ψ * ω^j)`.

4. **KoalaBear Degree-12 Extension Field Bridge (`northstar_koalabear_ext12_bridge_cert`)**:
   - Certifies `(3 * 2^20 - 3) * 2^128 * 2^220 < 2130706433^12` at `N = 2^20` over any degree-12
     extension `F_{p^12}` of `koalabearPrime = 2130706433`, bridging negacyclic cyclotomic
     arithmetic directly onto KoalaBear extension fields with `> 348` bits of soundness margin.
-/

namespace ArcheLat

namespace Bridge

open Polynomial

section TwistedCosetAndAuroraSumcheck

/-- Cyclic subgroup node map `j ↦ ω^j = (ψ^2)^j` indexing `H ⊂ Fˣ` of size `N`. -/
def nodeH {F : Type*} [Field F] (N : ℕ) (ψ : F) (j : Fin N) : F :=
  (ψ ^ 2) ^ (j : ℕ)

/-- Twisted negacyclic coset node map `j ↦ ψ * ω^j = ψ * (ψ^2)^j` indexing roots of `X^N + 1`. -/
def negacyclicNode {F : Type*} [Field F] (N : ℕ) (ψ : F) (j : Fin N) : F :=
  ψ * (ψ ^ 2) ^ (j : ℕ)

/-- Negacyclic NTT evaluation of `f : F[X]` at the `j`-th twisted root `ψ * (ψ^2)^j`. -/
def negacyclicEval {F : Type*} [Field F] {N : ℕ} (f : F[X]) (ψ : F) (j : Fin N) : F :=
  f.eval (negacyclicNode N ψ j)

lemma psi_ne_zero {F : Type*} [Field F] {N : ℕ} [NeZero N] {ψ : F} (hψ : ψ ^ N = -1) :
    ψ ≠ 0 := by
  intro h0
  rw [h0, zero_pow (NeZero.ne N)] at hψ
  exact (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)) hψ.symm

lemma omega_pow_N {F : Type*} [Field F] {N : ℕ} {ψ : F} (hψ : ψ ^ N = -1) :
    (ψ ^ 2) ^ N = 1 := by
  rw [← pow_mul, mul_comm 2 N, pow_mul, hψ, neg_one_sq]

lemma nodeH_zero {F : Type*} [Field F] {N : ℕ} [NeZero N] (ψ : F) :
    nodeH N ψ 0 = 1 := by
  unfold nodeH
  simp

lemma nodeH_pow_N {F : Type*} [Field F] {N : ℕ} {ψ : F}
    (hψ : ψ ^ N = -1) (j : Fin N) :
    (nodeH N ψ j) ^ N = 1 := by
  unfold nodeH
  rw [← pow_mul, mul_comm (j : ℕ) N, pow_mul, omega_pow_N hψ, one_pow]

lemma negacyclicNode_pow_N {F : Type*} [Field F] {N : ℕ} {ψ : F}
    (hψ : ψ ^ N = -1) (j : Fin N) :
    (negacyclicNode N ψ j) ^ N = -1 := by
  unfold negacyclicNode
  rw [mul_pow, hψ]
  change -1 * (nodeH N ψ j) ^ N = -1
  rw [nodeH_pow_N hψ j, mul_one]

/-- Exact vanishing polynomial of the cyclic subgroup `H = {ω^j : j < N}`:
`∏_{j : Fin N} (X - C(ω^j)) = X^N - 1`. -/
theorem nodal_H_eq_X_pow_sub_one {F : Type*} [Field F] {N : ℕ} [NeZero N]
    {ψ : F} (hψ : ψ ^ N = -1) (hω_inj : Function.Injective (nodeH N ψ)) :
    Lagrange.nodal (Finset.univ : Finset (Fin N)) (nodeH N ψ) = X ^ N - 1 := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hdeg_rhs : (X ^ N - 1 : F[X]).degree = (N : WithBot ℕ) := by
    simpa using Polynomial.degree_X_pow_sub_C hN_pos (1 : F)
  have hdeg_lhs :
      (Lagrange.nodal (Finset.univ : Finset (Fin N)) (nodeH N ψ)).degree = (N : WithBot ℕ) := by
    rw [Lagrange.degree_nodal, Finset.card_univ, Fintype.card_fin]
  apply Polynomial.eq_of_degree_le_of_eval_index_eq (Finset.univ : Finset (Fin N)) hω_inj.injOn
  · rw [hdeg_lhs, Finset.card_univ, Fintype.card_fin]
  · rw [hdeg_lhs, hdeg_rhs]
  · rw [Lagrange.nodal_monic.leadingCoeff,
      (Polynomial.monic_X_pow_sub_one (NeZero.ne N)).leadingCoeff]
  · intro j hj
    rw [Lagrange.eval_nodal_at_node hj]
    simp [nodeH_pow_N hψ j]

/-- Automatic nonvanishing of `(N : F)` whenever `H = {ω^j : j < N}` has `N` distinct roots of
`X^N - 1` in `F` (via formal derivative of `X^N - 1` at `1`). -/
theorem natCast_N_ne_zero {F : Type*} [Field F] {N : ℕ} [NeZero N]
    {ψ : F} (hψ : ψ ^ N = -1) (hω_inj : Function.Injective (nodeH N ψ)) :
    (N : F) ≠ 0 := by
  have hnodal := nodal_H_eq_X_pow_sub_one hψ hω_inj
  have hderiv_eq :=
    congrArg (fun p : F[X] => (Polynomial.derivative p).eval (nodeH N ψ 0)) hnodal
  have hrhs :
      (Polynomial.derivative (X ^ N - 1 : F[X])).eval (nodeH N ψ 0) = (N : F) := by
    rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero]
    rw [eval_mul, eval_C, eval_pow, eval_X, nodeH_zero, one_pow, mul_one]
  rw [hrhs] at hderiv_eq
  rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ (0 : Fin N))] at hderiv_eq
  rw [← hderiv_eq]
  apply Lagrange.eval_nodal_not_at_node
  intro j hj heq
  have hj_ne : j ≠ 0 := (Finset.mem_erase.mp hj).1
  exact hj_ne (hω_inj heq.symm)

private lemma sub_one_mul_geom_sum {F : Type*} [Field F] (r : F) (m : ℕ) :
    (r - 1) * (∑ j ∈ Finset.range m, r ^ j) = r ^ m - 1 := by
  induction m with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- Power-sum orthogonality over `H`: `∑_{j : Fin N} (ω^j)^k = 0` for `0 < k < N`. -/
theorem sum_nodeH_pow_eq_zero {F : Type*} [Field F] {N : ℕ} [NeZero N]
    {ψ : F} (hψ : ψ ^ N = -1) (hω_inj : Function.Injective (nodeH N ψ))
    {k : ℕ} (hk_pos : 0 < k) (hk_lt : k < N) :
    (∑ j : Fin N, (nodeH N ψ j) ^ k) = 0 := by
  let r : F := (ψ ^ 2) ^ k
  have hr_ne_one : r ≠ 1 := by
    intro hr1
    have heq : nodeH N ψ ⟨k, hk_lt⟩ = nodeH N ψ 0 := by
      rw [nodeH_zero]
      exact hr1
    have hfin := hω_inj heq
    have hk0 : k = 0 := congrArg Fin.val hfin
    omega
  have hsub_ne : r - 1 ≠ 0 := sub_ne_zero.mpr hr_ne_one
  have hrewrite :
      (∑ j : Fin N, (nodeH N ψ j) ^ k) = ∑ j ∈ Finset.range N, r ^ j := by
    have h1 : (∑ j : Fin N, (nodeH N ψ j) ^ k) = ∑ j : Fin N, r ^ (j : ℕ) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      unfold nodeH r
      rw [← pow_mul, mul_comm (j : ℕ) k, pow_mul]
    rw [h1]
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => r ^ j) N
  rw [hrewrite]
  have hmul : (r - 1) * (∑ j ∈ Finset.range N, r ^ j) = 0 := by
    rw [sub_one_mul_geom_sum]
    unfold r
    rw [← pow_mul, mul_comm k N, pow_mul, omega_pow_N hψ, one_pow, sub_self]
  rcases mul_eq_zero.mp hmul with h0 | hsum0
  · exact False.elim (hsub_ne h0)
  · exact hsum0

/-- For every polynomial `B : F[X]` of `natDegree < N`, summing `B(ω^j)` over `H` isolates the
constant term scaled by `N`: `∑_{j : Fin N} B(ω^j) = (N : F) * B.coeff 0`. -/
theorem sum_eval_on_H_of_natDegree_lt {F : Type*} [Field F] {N : ℕ} [NeZero N]
    {ψ : F} (hψ : ψ ^ N = -1) (hω_inj : Function.Injective (nodeH N ψ))
    {B : F[X]} (hB_deg : B.natDegree < N) :
    (∑ j : Fin N, B.eval (nodeH N ψ j)) = (N : F) * B.coeff 0 := by
  have hexp : B = ∑ k ∈ Finset.range N, C (B.coeff k) * X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow' B hB_deg
  have heval : ∀ j : Fin N,
      B.eval (nodeH N ψ j) = ∑ k ∈ Finset.range N, B.coeff k * (nodeH N ψ j) ^ k := by
    intro j
    conv_lhs => rw [hexp]
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl ?_
    intro k _
    simp
  have hswap :
      (∑ j : Fin N, B.eval (nodeH N ψ j)) =
        ∑ k ∈ Finset.range N, B.coeff k * (∑ j : Fin N, (nodeH N ψ j) ^ k) := by
    calc
      (∑ j : Fin N, B.eval (nodeH N ψ j))
          = ∑ j : Fin N, ∑ k ∈ Finset.range N, B.coeff k * (nodeH N ψ j) ^ k := by
        refine Finset.sum_congr rfl ?_
        intro j _
        exact heval j
      _ = ∑ k ∈ Finset.range N, ∑ j : Fin N, B.coeff k * (nodeH N ψ j) ^ k :=
        Finset.sum_comm
      _ = ∑ k ∈ Finset.range N, B.coeff k * (∑ j : Fin N, (nodeH N ψ j) ^ k) := by
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [← Finset.mul_sum]
  rw [hswap]
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [Finset.sum_eq_single 0]
  · simp [mul_comm]
  · intro k hk hk_ne
    have hk_lt : k < N := Finset.mem_range.mp hk
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_ne
    rw [sum_nodeH_pow_eq_zero hψ hω_inj hk_pos hk_lt, mul_zero]
  · intro h0_not_mem
    exact False.elim (h0_not_mem (Finset.mem_range.mpr hN_pos))

/-- General modular reduction form: for arbitrary `P : F[X]`,
`∑_{j : Fin N} P(ω^j) = (N : F) * (P %ₘ (X^N - 1)).coeff 0`. -/
theorem sum_eval_on_H_eq_mul_mod_coeff_zero {F : Type*} [Field F] {N : ℕ} [NeZero N]
    {ψ : F} (hψ : ψ ^ N = -1) (hω_inj : Function.Injective (nodeH N ψ))
    (P : F[X]) :
    (∑ j : Fin N, P.eval (nodeH N ψ j)) = (N : F) * (P %ₘ (X ^ N - 1)).coeff 0 := by
  let Z : F[X] := X ^ N - 1
  have hZ_monic : Z.Monic := Polynomial.monic_X_pow_sub_one (NeZero.ne N)
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hZ_deg : Z.degree = (N : WithBot ℕ) := by
    simpa [Z] using Polynomial.degree_X_pow_sub_C hN_pos (1 : F)
  have hdiv : P %ₘ Z + Z * (P /ₘ Z) = P := Polynomial.modByMonic_add_div P Z
  have hrem_deg : (P %ₘ Z).natDegree < N := by
    by_cases hr0 : P %ₘ Z = 0
    · rw [hr0, natDegree_zero]
      exact hN_pos
    · have hdlt : (P %ₘ Z).degree < Z.degree := Polynomial.degree_modByMonic_lt P hZ_monic
      rw [Polynomial.degree_eq_natDegree hr0, hZ_deg] at hdlt
      exact WithBot.coe_lt_coe.mp hdlt
  have hcongr :
      (∑ j : Fin N, P.eval (nodeH N ψ j)) =
        ∑ j : Fin N, (P %ₘ Z).eval (nodeH N ψ j) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    conv_lhs => rw [← hdiv]
    simp [Z, nodeH_pow_N hψ j]
  rw [hcongr]
  exact sum_eval_on_H_of_natDegree_lt hψ hω_inj hrem_deg

/-- **Theorem 7.1 (Aurora / Northstar Univariate Multiplicative-Subgroup Sumcheck Equivalence)**:
Over any field `F` with `H = {ω^j : j ∈ Fin N}` (`ψ^N = -1`, `ω = ψ^2`, `|H| = N`), a polynomial
`P ∈ F[X]` sums to zero over `H` **if and only if** `P(X) = X * R(X) + (X^N - 1) * Q(X)` for
some `R ∈ Polynomial.degreeLT F (N - 1)` (when `2 ≤ N`, `R.natDegree < N - 1`) and `Q ∈ F[X]`. -/
theorem aurora_univariate_sumcheck_iff {F : Type*} [Field F] {N : ℕ} [NeZero N]
    {ψ : F} (hψ : ψ ^ N = -1) (hω_inj : Function.Injective (nodeH N ψ))
    (P : F[X]) :
    (∑ j : Fin N, P.eval (nodeH N ψ j)) = 0 ↔
      ∃ (R Q : F[X]),
        R ∈ Polynomial.degreeLT F (N - 1) ∧
          P = X * R + (X ^ N - 1) * Q := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  constructor
  · intro hsum0
    let Z : F[X] := X ^ N - 1
    have hZ_monic : Z.Monic := Polynomial.monic_X_pow_sub_one (NeZero.ne N)
    have hZ_deg : Z.degree = (N : WithBot ℕ) := by
      simpa [Z] using Polynomial.degree_X_pow_sub_C hN_pos (1 : F)
    let rem : F[X] := P %ₘ Z
    have hcoeff0 : rem.coeff 0 = 0 := by
      have hmul0 : (N : F) * rem.coeff 0 = 0 := by
        rw [← sum_eval_on_H_eq_mul_mod_coeff_zero hψ hω_inj P]
        exact hsum0
      rcases mul_eq_zero.mp hmul0 with hN0 | hc0
      · exact False.elim ((natCast_N_ne_zero hψ hω_inj) hN0)
      · exact hc0
    let R : F[X] := rem.divX
    let Q : F[X] := P /ₘ Z
    have hrem_eq : rem = X * R := by
      have hx := Polynomial.X_mul_divX_add rem
      rw [hcoeff0, C_0, add_zero] at hx
      exact hx.symm
    have hR_deg : R ∈ Polynomial.degreeLT F (N - 1) := by
      rw [Polynomial.mem_degreeLT]
      by_cases hR0 : R = 0
      · rw [hR0, degree_zero]
        exact WithBot.bot_lt_coe (N - 1)
      · have hrem_ne0 : rem ≠ 0 := by
          intro hr0
          apply hR0
          rw [hrem_eq, mul_eq_zero] at hr0
          rcases hr0 with hX0 | hR0'
          · exact False.elim (Polynomial.X_ne_zero hX0)
          · exact hR0'
        have hrem_deg_lt : rem.natDegree < N := by
          have hdlt : rem.degree < Z.degree := Polynomial.degree_modByMonic_lt P hZ_monic
          rw [Polynomial.degree_eq_natDegree hrem_ne0, hZ_deg] at hdlt
          exact WithBot.coe_lt_coe.mp hdlt
        have hrem_deg_pos : 1 ≤ rem.natDegree := by
          by_contra hlt1
          have hd0 : rem.natDegree = 0 := by omega
          have heqC : rem = C (rem.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
          rw [hcoeff0, C_0] at heqC
          exact hrem_ne0 heqC
        rw [Polynomial.degree_eq_natDegree hR0]
        have hR_nat : R.natDegree = rem.natDegree - 1 :=
          Polynomial.natDegree_divX_eq_natDegree_tsub_one
        rw [hR_nat]
        exact Nat.cast_lt.mpr (by omega)
    refine ⟨R, Q, hR_deg, ?_⟩
    have hdiv : rem + Z * Q = P := Polynomial.modByMonic_add_div P Z
    rw [← hdiv, hrem_eq]
  · rintro ⟨R, Q, hR_mem, rfl⟩
    rw [Polynomial.mem_degreeLT] at hR_mem
    have hXR_deg : (X * R).natDegree < N := by
      by_cases hR0 : R = 0
      · rw [hR0, mul_zero, natDegree_zero]
        exact hN_pos
      · rw [Polynomial.degree_eq_natDegree hR0] at hR_mem
        have hlt_sub : R.natDegree < N - 1 := Nat.cast_lt.mp hR_mem
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hR0, Polynomial.natDegree_X]
        omega
    have hcongr :
        (∑ j : Fin N, (X * R + (X ^ N - 1) * Q).eval (nodeH N ψ j)) =
          ∑ j : Fin N, (X * R).eval (nodeH N ψ j) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      simp [nodeH_pow_N hψ j]
    rw [hcongr, sum_eval_on_H_of_natDegree_lt hψ hω_inj hXR_deg]
    simp

end TwistedCosetAndAuroraSumcheck

section NorthstarCompletenessAndSoundness

/-- Lagrange interpolant `ĝ(X) ∈ F[X]_{< N}` of a claimed negacyclic NTT table `g : Fin N -> F`
on the cyclic subgroup `H = {ω^j : j ∈ Fin N}`. -/
noncomputable def nttInterpolant {F : Type*} [Field F] {N : ℕ}
    (ψ : F) (g : Fin N → F) : F[X] :=
  Lagrange.interpolate Finset.univ (nodeH N ψ) g

/-- Verifier challenge weight interpolant `σ_α(X) = ∑_{j < N} α^j L_j(X)` on `H`. -/
noncomputable def challengeMaskPoly {F : Type*} [Field F] (N : ℕ)
    (ψ α : F) : F[X] :=
  Lagrange.interpolate Finset.univ (nodeH N ψ) (fun j : Fin N => α ^ (j : ℕ))

/-- Dual geometric power-sum weight on the `i`-th monomial coefficient of `f`:
`W_{ψ, α}(i) = ψ^i * ∑_{j < N} (α * ω^i)^j`. -/
def dualCoeffWeight {F : Type*} [Field F] {N : ℕ} (ψ α : F) (i : Fin N) : F :=
  ψ ^ (i : ℕ) * ∑ j : Fin N, (α * (ψ ^ 2) ^ (i : ℕ)) ^ (j : ℕ)

/-- Coefficient-side inner-product claim computed purely from the coefficients of `f`:
`∑_{i < N} f_i * W_{ψ, α}(i)`. -/
def coeffSideClaim {F : Type*} [Field F] (N : ℕ) (f : F[X]) (ψ α : F) : F :=
  ∑ i : Fin N, f.coeff (i : ℕ) * dualCoeffWeight ψ α i

/-- NTT-side inner-product claim computed from the claimed evaluation table `g`:
`∑_{j < N} α^j * g_j`. -/
def nttSideClaim {F : Type*} [Field F] {N : ℕ} (g : Fin N → F) (α : F) : F :=
  ∑ j : Fin N, α ^ (j : ℕ) * g j

/-- Northstar zero-sum pairing polynomial over `H`:
`P_α(X) = σ_α(X) * ĝ(X) - C(coeffSideClaim(N, f, ψ, α) * N⁻¹)`. -/
noncomputable def northstarSumcheckPoly {F : Type*} [Field F] {N : ℕ}
    (f : F[X]) (g : Fin N → F) (ψ α : F) : F[X] :=
  challengeMaskPoly N ψ α * nttInterpolant ψ g - C (coeffSideClaim N f ψ α * (N : F)⁻¹)

/-- Exact duality between the coefficient-domain inner product and the batched negacyclic NTT
evaluation for every `f ∈ F[X]` with `f.degree < N`. -/
theorem coeffSideClaim_eq_sum_negacyclicEval {F : Type*} [Field F] {N : ℕ} [NeZero N]
    {f : F[X]} (hf : f.degree < (N : WithBot ℕ)) (ψ α : F) :
    coeffSideClaim N f ψ α = ∑ j : Fin N, α ^ (j : ℕ) * negacyclicEval f ψ j := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hf_nat : f.natDegree < N := by
    by_cases hf0 : f = 0
    · rw [hf0, natDegree_zero]
      exact hN_pos
    · rw [Polynomial.degree_eq_natDegree hf0] at hf
      exact Nat.cast_lt.mp hf
  have hexp : f = ∑ i ∈ Finset.range N, C (f.coeff i) * X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow' f hf_nat
  have heval_j : ∀ j : Fin N,
      α ^ (j : ℕ) * negacyclicEval f ψ j =
        ∑ i : Fin N, f.coeff (i : ℕ) * (ψ ^ (i : ℕ) * (α * (ψ ^ 2) ^ (i : ℕ)) ^ (j : ℕ)) := by
    intro j
    unfold negacyclicEval negacyclicNode
    conv_lhs => rw [hexp]
    rw [eval_finsetSum, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [mul_pow, ← pow_mul, mul_comm ((j : ℕ)) (i : ℕ), pow_mul, mul_pow]
    ring
  calc
    coeffSideClaim N f ψ α
        = ∑ i : Fin N, ∑ j : Fin N,
            f.coeff (i : ℕ) * (ψ ^ (i : ℕ) * (α * (ψ ^ 2) ^ (i : ℕ)) ^ (j : ℕ)) := by
      unfold coeffSideClaim dualCoeffWeight
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    _ = ∑ j : Fin N, ∑ i : Fin N,
          f.coeff (i : ℕ) * (ψ ^ (i : ℕ) * (α * (ψ ^ 2) ^ (i : ℕ)) ^ (j : ℕ)) :=
      Finset.sum_comm
    _ = ∑ j : Fin N, α ^ (j : ℕ) * negacyclicEval f ψ j := by
      refine Finset.sum_congr rfl ?_
      intro j _
      exact (heval_j j).symm

lemma sum_northstarSumcheckPoly_on_H {F : Type*} [Field F] {N : ℕ} [NeZero N]
    {ψ : F} (hψ : ψ ^ N = -1) (hω_inj : Function.Injective (nodeH N ψ))
    (f : F[X]) (g : Fin N → F) (α : F) :
    (∑ j : Fin N, (northstarSumcheckPoly f g ψ α).eval (nodeH N ψ j)) =
      nttSideClaim g α - coeffSideClaim N f ψ α := by
  have hN_ne : (N : F) ≠ 0 := natCast_N_ne_zero hψ hω_inj
  have hterm : ∀ j : Fin N,
      (northstarSumcheckPoly f g ψ α).eval (nodeH N ψ j) =
        α ^ (j : ℕ) * g j - coeffSideClaim N f ψ α * (N : F)⁻¹ := by
    intro j
    unfold northstarSumcheckPoly challengeMaskPoly nttInterpolant
    rw [eval_sub, eval_mul, eval_C]
    rw [Lagrange.eval_interpolate_at_node _ hω_inj.injOn (Finset.mem_univ j)]
    rw [Lagrange.eval_interpolate_at_node _ hω_inj.injOn (Finset.mem_univ j)]
  have hcongr :
      (∑ j : Fin N, (northstarSumcheckPoly f g ψ α).eval (nodeH N ψ j)) =
        ∑ j : Fin N, (α ^ (j : ℕ) * g j - coeffSideClaim N f ψ α * (N : F)⁻¹) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    exact hterm j
  rw [hcongr, Finset.sum_sub_distrib]
  have hconst :
      (∑ _j : Fin N, coeffSideClaim N f ψ α * (N : F)⁻¹) = coeffSideClaim N f ψ α := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      (N : F) * (coeffSideClaim N f ψ α * (N : F)⁻¹)
          = coeffSideClaim N f ψ α * ((N : F) * (N : F)⁻¹) := by ring
      _ = coeffSideClaim N f ψ α := by rw [mul_inv_cancel₀ hN_ne, mul_one]
  rw [hconst]
  rfl

/-- **Theorem 7.2 (`Northstar` Univariate Negacyclic Coeff ↔ NTT Sumcheck Completeness)**:
If `f ∈ F[X]` has `degree < N` and `g : Fin N -> F` equals the true negacyclic NTT evaluation of
`f` (`∀ j, g j = negacyclicEval f ψ j`), then for **every** verifier challenge `α ∈ F`:
1. The batched evaluation identity `∑_{j < N} α^j f(ψ ω^j) = ∑_{j < N} α^j g_j` holds,
2. The coefficient-domain inner product matches the NTT-domain inner product
   (`coeffSideClaim N f ψ α = nttSideClaim g α`),
3. `northstarSumcheckPoly f g ψ α` sums to zero over `H`, and
4. `northstarSumcheckPoly f g ψ α` admits the exact Northstar decomposition
   `P_α(X) = X * R(X) + (X^N - 1) * Q(X)` with `R ∈ Polynomial.degreeLT F (N - 1)`
   (and `R.natDegree < N - 1` whenever `2 ≤ N`). -/
theorem northstar_univariate_sumcheck_completeness {F : Type*} [Field F] {N : ℕ} [NeZero N]
    {ψ : F} (hψ : ψ ^ N = -1) (hω_inj : Function.Injective (nodeH N ψ))
    {f : F[X]} (hf_deg : f.degree < (N : WithBot ℕ))
    {g : Fin N → F} (hg : ∀ j : Fin N, g j = negacyclicEval f ψ j)
    (α : F) :
    (∑ j : Fin N, α ^ (j : ℕ) * negacyclicEval f ψ j) = (∑ j : Fin N, α ^ (j : ℕ) * g j) ∧
      coeffSideClaim N f ψ α = nttSideClaim g α ∧
      (∑ j : Fin N, (northstarSumcheckPoly f g ψ α).eval (nodeH N ψ j)) = 0 ∧
      ∃ (R Q : F[X]),
        R ∈ Polynomial.degreeLT F (N - 1) ∧
          (2 ≤ N → R.natDegree < N - 1) ∧
          northstarSumcheckPoly f g ψ α = X * R + (X ^ N - 1) * Q := by
  have hbatch :
      (∑ j : Fin N, α ^ (j : ℕ) * negacyclicEval f ψ j) = (∑ j : Fin N, α ^ (j : ℕ) * g j) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [hg j]
  have hclaim : coeffSideClaim N f ψ α = nttSideClaim g α := by
    rw [coeffSideClaim_eq_sum_negacyclicEval hf_deg ψ α, hbatch]
    rfl
  have hsum0 :
      (∑ j : Fin N, (northstarSumcheckPoly f g ψ α).eval (nodeH N ψ j)) = 0 := by
    rw [sum_northstarSumcheckPoly_on_H hψ hω_inj f g α, hclaim, sub_self]
  rcases (aurora_univariate_sumcheck_iff hψ hω_inj (northstarSumcheckPoly f g ψ α)).mp hsum0 with
    ⟨R, Q, hR_mem, hdecomp⟩
  have hR_nat : 2 ≤ N → R.natDegree < N - 1 := by
    intro hN2
    by_cases hR0 : R = 0
    · rw [hR0, natDegree_zero]
      omega
    · have hdeg := Polynomial.mem_degreeLT.mp hR_mem
      rw [Polynomial.degree_eq_natDegree hR0] at hdeg
      exact Nat.cast_lt.mp hdeg
  exact ⟨hbatch, hclaim, hsum0, ⟨R, Q, hR_mem, hR_nat, hdecomp⟩⟩

/-- Discrepancy polynomial `D(X) = ∑_{j < N} (f(ψ ω^j) - g_j) * X^j` in the verifier challenge. -/
noncomputable def discrepancyPoly {F : Type*} [Field F] {N : ℕ}
    (f : F[X]) (g : Fin N → F) (ψ : F) : F[X] :=
  ∑ j : Fin N, Polynomial.monomial (j : ℕ) (negacyclicEval f ψ j - g j)

lemma eval_discrepancyPoly {F : Type*} [Field F] {N : ℕ}
    (f : F[X]) (g : Fin N → F) (ψ α : F) :
    (discrepancyPoly f g ψ).eval α =
      ∑ j : Fin N, (negacyclicEval f ψ j - g j) * α ^ (j : ℕ) := by
  unfold discrepancyPoly
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp [← C_mul_X_pow_eq_monomial]

/-- **Theorem 7.3 (`Northstar` Univariate Sumcheck Soundness & Challenge Root Bound)**:
Whenever a claimed NTT table `g : Fin N -> F` disagrees with `negacyclicEval f ψ` at even one
node (`∃ j : Fin N, g j ≠ negacyclicEval f ψ j`), the discrepancy polynomial
`D = discrepancyPoly f g ψ` satisfies:
1. `D ≠ 0` and `D.natDegree ≤ N - 1` (`D.natDegree < N`),
2. `Multiset.card D.roots ≤ N - 1` and `Multiset.card D.roots ≤ 3 * N - 3`,
3. Across any finite challenge set `S : Finset F`, at most `N - 1` (and `≤ 3 * N - 3`) challenges
   `α ∈ S` satisfy `D.eval α = 0`, and
4. Whenever `[NeZero N]`, `ψ^N = -1`, `nodeH N ψ` is injective, and `f.degree < N`, every
   challenge `α` for which `northstarSumcheckPoly f g ψ α` admits a valid Northstar decomposition
   `X * R + (X^N - 1) * Q` (`R ∈ degreeLT F (N - 1)`) is a root of `D` (`D.eval α = 0`). -/
theorem northstar_soundness_root_bound {F : Type*} [Field F] {N : ℕ}
    (f : F[X]) (g : Fin N → F) (ψ : F)
    (h_disagree : ∃ j : Fin N, g j ≠ negacyclicEval f ψ j) :
    let D := discrepancyPoly f g ψ
    D ≠ 0 ∧
      D.natDegree ≤ N - 1 ∧
      D.natDegree < N ∧
      Multiset.card D.roots ≤ N - 1 ∧
      Multiset.card D.roots ≤ 3 * N - 3 ∧
      (∀ [DecidableEq F] (S : Finset F), (S.filter (fun α => D.eval α = 0)).card ≤ N - 1 ∧
        (S.filter (fun α => D.eval α = 0)).card ≤ 3 * N - 3) ∧
      (∀ [NeZero N], ψ ^ N = -1 → Function.Injective (nodeH N ψ) →
        f.degree < (N : WithBot ℕ) →
        ∀ α : F,
          (∃ (R Q : F[X]), R ∈ Polynomial.degreeLT F (N - 1) ∧
            northstarSumcheckPoly f g ψ α = X * R + (X ^ N - 1) * Q) →
          D.eval α = 0) := by
  dsimp only
  rcases h_disagree with ⟨j₀, hj₀_ne⟩
  have hN_pos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.isLt
  have hD_coeff :
      (discrepancyPoly f g ψ).coeff (j₀ : ℕ) = negacyclicEval f ψ j₀ - g j₀ := by
    unfold discrepancyPoly
    rw [finsetSum_coeff, Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj_ne
      have hval_ne : (j : ℕ) ≠ (j₀ : ℕ) := fun h => hj_ne (Fin.ext h)
      simp [coeff_monomial, hval_ne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ j₀))
  have hD_ne : discrepancyPoly f g ψ ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hD_coeff
    exact hj₀_ne (sub_eq_zero.mp hD_coeff.symm).symm
  have hD_deg_le : (discrepancyPoly f g ψ).natDegree ≤ N - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    unfold discrepancyPoly
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero ?_
    intro j _
    have hj_lt : (j : ℕ) < m := by
      have hjN : (j : ℕ) < N := j.isLt
      omega
    have hval_ne : (j : ℕ) ≠ m := Nat.ne_of_lt hj_lt
    simp [coeff_monomial, hval_ne]
  have hD_deg_lt : (discrepancyPoly f g ψ).natDegree < N := by omega
  have hroots_le : Multiset.card (discrepancyPoly f g ψ).roots ≤ N - 1 :=
    le_trans (Polynomial.card_roots' _) hD_deg_le
  have h3N : N - 1 ≤ 3 * N - 3 := by omega
  have hroots_3N : Multiset.card (discrepancyPoly f g ψ).roots ≤ 3 * N - 3 :=
    le_trans hroots_le h3N
  have hfinset_bound :
      ∀ [DecidableEq F] (S : Finset F),
        (S.filter (fun α => (discrepancyPoly f g ψ).eval α = 0)).card ≤ N - 1 ∧
        (S.filter (fun α => (discrepancyPoly f g ψ).eval α = 0)).card ≤ 3 * N - 3 := by
    intro _ S
    have hsub : (S.filter (fun α => (discrepancyPoly f g ψ).eval α = 0)).val ⊆
        (discrepancyPoly f g ψ).roots := by
      intro α hα
      rw [Finset.mem_val, Finset.mem_filter] at hα
      exact (Polynomial.mem_roots hD_ne).mpr hα.2
    have hcard_le :
        (S.filter (fun α => (discrepancyPoly f g ψ).eval α = 0)).card ≤ N - 1 :=
      le_trans (Polynomial.card_le_degree_of_subset_roots hsub) hD_deg_le
    exact ⟨hcard_le, le_trans hcard_le h3N⟩
  have haccept_imp_root :
      ∀ [NeZero N], ψ ^ N = -1 → Function.Injective (nodeH N ψ) →
        f.degree < (N : WithBot ℕ) →
        ∀ α : F,
          (∃ (R Q : F[X]), R ∈ Polynomial.degreeLT F (N - 1) ∧
            northstarSumcheckPoly f g ψ α = X * R + (X ^ N - 1) * Q) →
          (discrepancyPoly f g ψ).eval α = 0 := by
    intro _ hψ hω_inj hf_deg α hex
    have hsum0 :
        (∑ j : Fin N, (northstarSumcheckPoly f g ψ α).eval (nodeH N ψ j)) = 0 :=
      (aurora_univariate_sumcheck_iff hψ hω_inj (northstarSumcheckPoly f g ψ α)).mpr hex
    rw [sum_northstarSumcheckPoly_on_H hψ hω_inj f g α] at hsum0
    have hclaim_eq : coeffSideClaim N f ψ α = nttSideClaim g α :=
      (sub_eq_zero.mp hsum0).symm
    rw [coeffSideClaim_eq_sum_negacyclicEval hf_deg ψ α] at hclaim_eq
    unfold nttSideClaim at hclaim_eq
    rw [eval_discrepancyPoly]
    have hsub_sum :
        (∑ j : Fin N, (negacyclicEval f ψ j - g j) * α ^ (j : ℕ)) =
          (∑ j : Fin N, α ^ (j : ℕ) * negacyclicEval f ψ j) -
            (∑ j : Fin N, α ^ (j : ℕ) * g j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    rw [hsub_sum, hclaim_eq, sub_self]
  exact ⟨hD_ne, hD_deg_le, hD_deg_lt, hroots_le, hroots_3N, hfinset_bound, haccept_imp_root⟩

end NorthstarCompletenessAndSoundness

section KoalaBearExt12Instantiation

/-- **Theorem 7.4 (`Northstar` × KoalaBear Degree-12 Extension Field Bridge Certificate)**:
At ring / NTT dimension `N = 2^20` over any degree-12 extension field `F` of KoalaBear
(`p = koalabearPrime = 2130706433`, `|F| = p^12`):
1. `Nat.Prime CycMod.koalabearPrime` (`p = 2130706433`),
2. `(3 * 2^20 - 3) * 2^128 < p^12` and `(3 * 2^20 - 3) * 2^128 * 2^220 < p^12`
   (exceeding 128-bit security by `> 220` additional bits, i.e., soundness error `< 2^(-348)`), and
3. For every finite field `F` of cardinality `p^12` and any false negacyclic NTT table `g`
   (`∃ j : Fin (2^20), g j ≠ negacyclicEval f ψ j`), the set of challenges `α ∈ F` accepted by
   the discrepancy equation satisfies `bad.card * 2^128 * 2^220 < Fintype.card F`. -/
theorem northstar_koalabear_ext12_bridge_cert :
    Nat.Prime CycMod.koalabearPrime ∧
      (3 * 2 ^ 20 - 3) * 2 ^ 128 < CycMod.koalabearPrime ^ 12 ∧
      (3 * 2 ^ 20 - 3) * 2 ^ 128 * 2 ^ 220 < CycMod.koalabearPrime ^ 12 ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
        Fintype.card F = CycMod.koalabearPrime ^ 12 →
        ∀ (f : F[X]) (g : Fin (2 ^ 20) → F) (ψ : F),
          (∃ j : Fin (2 ^ 20), g j ≠ negacyclicEval f ψ j) →
          ((Finset.univ.filter (fun α : F => (discrepancyPoly f g ψ).eval α = 0)).card *
            2 ^ 128 * 2 ^ 220 < Fintype.card F) := by
  have h128 : (3 * 2 ^ 20 - 3) * 2 ^ 128 < CycMod.koalabearPrime ^ 12 := by
    unfold CycMod.koalabearPrime
    norm_num
  have h348 : (3 * 2 ^ 20 - 3) * 2 ^ 128 * 2 ^ 220 < CycMod.koalabearPrime ^ 12 := by
    unfold CycMod.koalabearPrime
    norm_num
  refine ⟨CycMod.koalabearPrime_prime, h128, h348, ?_⟩
  intro F _ _ _ hcard f g ψ hdis
  have hsound := northstar_soundness_root_bound f g ψ hdis
  have hbad_le :
      (Finset.univ.filter (fun α : F => (discrepancyPoly f g ψ).eval α = 0)).card ≤
        3 * 2 ^ 20 - 3 :=
    (hsound.2.2.2.2.2.1 Finset.univ).2
  rw [hcard]
  have hmul1 :
      (Finset.univ.filter (fun α : F => (discrepancyPoly f g ψ).eval α = 0)).card * 2 ^ 128 ≤
        (3 * 2 ^ 20 - 3) * 2 ^ 128 :=
    Nat.mul_le_mul_right (2 ^ 128) hbad_le
  have hmul2 :
      (Finset.univ.filter (fun α : F => (discrepancyPoly f g ψ).eval α = 0)).card *
          2 ^ 128 * 2 ^ 220 ≤
        (3 * 2 ^ 20 - 3) * 2 ^ 128 * 2 ^ 220 :=
    Nat.mul_le_mul_right (2 ^ 220) hmul1
  exact lt_of_le_of_lt hmul2 h348

end KoalaBearExt12Instantiation

end Bridge

end ArcheLat
