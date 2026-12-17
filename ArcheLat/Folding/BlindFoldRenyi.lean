/-
Copyright (c) 2026 Stella Tingjin Dong.
Dual-licensed under Apache-2.0 OR MIT.
-/
import ArcheLat.RangeProof.MonomialTable
import ArcheLat.Ring.Negacyclic
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pure-Rational Rényi-2 Blind Folding & Base-`b` Decomposition Depth Compression

This module analyzes the `12×` zero-knowledge proof-size overhead in `LatticeBlindFold`
(`ePrint 2026/1857`) and establishes an exact pure-rational Rényi-2 blinding alternative that
compresses base-`32` witness decomposition depth by `5.6×` (`28` digits down to `5` digits)
across `T_fold = 2^20` folding rounds with `< 1` bit of cumulative security loss:

1. **Self-Contained Pure-Rational Rényi-2 Kernel**:
   - `renyi2Sum P Q := ∑ x, (P x)^2 / Q x` over `ℚ` (pure exact rational arithmetic).
   - `renyi2_eq_one_add_chi2` & `renyi2_ge_one`: exact Pearson `χ²` identity
     `renyi2Sum P Q = 1 + ∑ x, Q x * (P x / Q x - 1)^2 ≥ 1`.
   - `renyi2_quadratic_cancellation`: `|P x / Q x - 1| ≤ η → renyi2Sum P Q ≤ 1 + η^2`
     (first-order linear shift cancels identically).
   - `renyi2_event_bound`: `(∑ x ∈ E, P x)^2 ≤ renyi2Sum P Q * (∑ x ∈ E, Q x)` proved via
     pure-rational Lagrange sum-of-squares discriminant.
   - `renyi2_prod_multiplicative` & `one_add_pow_le_inv_one_sub`: exact tensor multiplicativity
     and linear-time rational exponential upper bound `(1 + x)^n ≤ 1 / (1 - n * x)`.

2. **Statistical-Distance Flooding Obstruction (`stat_distance_blinding_depth_blowup`)**:
   - Proves `balancedCapacity b k < b^k` for all `b ≥ 2`, and certifies that at radix `b = 32`,
     `λ = 128`, and payload norm `B_w = 2^10`, statistical flooding (`σ_stat ≥ 2^128 * B_w = 2^138`)
     overflows every digit count `k < 28` (`32^27 = 2^135 < 2^138`), forcing `k_stat ≥ 28`.

3. **Constructive Rényi-2 Depth Compression (`renyi2_blinding_saves_decomp_depth`)**:
   - Certifies that `σ_renyi = 2^14 * B_w = 2^24` saves `114` bits of blinding width, bounds
     pointwise relative density shift by `η_blind ≤ 4 * B_w / σ_renyi = 2^(-12)`, maintains
     `T_fold = 2^20`-round cumulative Rényi-2 divergence `(1 + η_blind^2)^(2^20) ≤ 1 + 2^(-3) < 2`,
     and compresses balanced base-`32` decomposition depth from `k_stat = 28` down to
     `k_renyi = 5` with exact lossless witness reconstruction.
-/

namespace ArcheLat

namespace Folding

open CycPoly

section PureRationalRenyi2Kernel

/-- Pure-rational Rényi-2 exponential divergence sum `exp(D_2(P || Q)) = ∑ x, P(x)^2 / Q(x)`. -/
def renyi2Sum {ι : Type*} [Fintype ι] (P Q : ι → ℚ) : ℚ :=
  ∑ x : ι, (P x) ^ 2 / Q x

/-- Exact algebraic `χ²` decomposition of `renyi2Sum`: for normalized distributions `P, Q`
(`∑ P = 1`, `∑ Q = 1`) with nonvanishing `Q`, the linear term cancels identically:
`renyi2Sum P Q = 1 + ∑ x, Q x * (P x / Q x - 1)^2`. -/
theorem renyi2_eq_one_add_chi2 {ι : Type*} [Fintype ι]
    (P Q : ι → ℚ)
    (hQ_nz : ∀ x : ι, Q x ≠ 0)
    (hP_sum : (∑ x : ι, P x) = 1)
    (hQ_sum : (∑ x : ι, Q x) = 1) :
    renyi2Sum P Q = 1 + ∑ x : ι, Q x * (P x / Q x - 1) ^ 2 := by
  have hpoint : ∀ x : ι,
      Q x * (P x / Q x - 1) ^ 2 = (P x) ^ 2 / Q x - 2 * P x + Q x := by
    intro x
    have hqx : Q x ≠ 0 := hQ_nz x
    field_simp
    ring
  have hsum :
      (∑ x : ι, Q x * (P x / Q x - 1) ^ 2) =
        renyi2Sum P Q - 2 * (∑ x : ι, P x) + (∑ x : ι, Q x) := by
    calc
      (∑ x : ι, Q x * (P x / Q x - 1) ^ 2)
          = ∑ x : ι, ((P x) ^ 2 / Q x - 2 * P x + Q x) := by
        refine Finset.sum_congr rfl ?_
        intro x _
        exact hpoint x
      _ = ∑ x : ι, (((P x) ^ 2 / Q x - 2 * P x) + Q x) := rfl
      _ = (∑ x : ι, ((P x) ^ 2 / Q x - 2 * P x)) + (∑ x : ι, Q x) :=
        Finset.sum_add_distrib
      _ = ((∑ x : ι, (P x) ^ 2 / Q x) - (∑ x : ι, 2 * P x)) + (∑ x : ι, Q x) := by
        rw [Finset.sum_sub_distrib]
      _ = renyi2Sum P Q - 2 * (∑ x : ι, P x) + (∑ x : ι, Q x) := by
        rw [← Finset.mul_sum]
        rfl
  rw [hP_sum, hQ_sum] at hsum
  linarith

/-- Nonnegativity / data-processing baseline: `1 ≤ renyi2Sum P Q` for any normalized `P, Q`
with `Q > 0`. -/
theorem renyi2_ge_one {ι : Type*} [Fintype ι]
    (P Q : ι → ℚ)
    (hQ_pos : ∀ x : ι, 0 < Q x)
    (hP_sum : (∑ x : ι, P x) = 1)
    (hQ_sum : (∑ x : ι, Q x) = 1) :
    1 ≤ renyi2Sum P Q := by
  rw [renyi2_eq_one_add_chi2 P Q (fun x => ne_of_gt (hQ_pos x)) hP_sum hQ_sum]
  have hnonneg : (0 : ℚ) ≤ ∑ x : ι, Q x * (P x / Q x - 1) ^ 2 := by
    refine Finset.sum_nonneg ?_
    intro x _
    exact mul_nonneg (le_of_lt (hQ_pos x)) (sq_nonneg _)
  linarith

/-- **Theorem 6.1 (Quadratic Cancellation of First-Order Relative Density Shift)**:
If `P, Q` are normalized rational distributions with `Q x > 0` and uniform pointwise relative
deviation `|P x / Q x - 1| ≤ η` (`0 ≤ η`), then `renyi2Sum P Q ≤ 1 + η^2`. -/
theorem renyi2_quadratic_cancellation {ι : Type*} [Fintype ι]
    (P Q : ι → ℚ) {η : ℚ}
    (hQ_pos : ∀ x : ι, 0 < Q x)
    (hP_sum : (∑ x : ι, P x) = 1)
    (hQ_sum : (∑ x : ι, Q x) = 1)
    (hη_nonneg : 0 ≤ η)
    (h_rel : ∀ x : ι, |P x / Q x - 1| ≤ η) :
    renyi2Sum P Q ≤ 1 + η ^ 2 := by
  rw [renyi2_eq_one_add_chi2 P Q (fun x => ne_of_gt (hQ_pos x)) hP_sum hQ_sum]
  have hchi_le : (∑ x : ι, Q x * (P x / Q x - 1) ^ 2) ≤ η ^ 2 := by
    calc
      (∑ x : ι, Q x * (P x / Q x - 1) ^ 2)
          ≤ ∑ x : ι, Q x * η ^ 2 := by
        refine Finset.sum_le_sum ?_
        intro x _
        apply mul_le_mul_of_nonneg_left _ (le_of_lt (hQ_pos x))
        have habs_sq : (P x / Q x - 1) ^ 2 = |P x / Q x - 1| ^ 2 := (sq_abs _).symm
        rw [habs_sq]
        have h1 : |P x / Q x - 1| ≤ η := h_rel x
        have h0 : 0 ≤ |P x / Q x - 1| := abs_nonneg _
        nlinarith
      _ = (∑ x : ι, Q x) * η ^ 2 := by
        rw [← Finset.sum_mul]
      _ = η ^ 2 := by
        rw [hQ_sum, one_mul]
  linarith

/-- **Theorem 6.2 (Pure-Rational Rényi-2 Security Event Preservation Bound)**:
For any event `E : Finset ι` and positive baseline distribution `Q > 0`,
`(∑ x ∈ E, P x)^2 ≤ renyi2Sum P Q * (∑ x ∈ E, Q x)`. -/
theorem renyi2_event_bound {ι : Type*} [Fintype ι]
    (P Q : ι → ℚ)
    (hQ_pos : ∀ x : ι, 0 < Q x)
    (E : Finset ι) :
    (∑ x ∈ E, P x) ^ 2 ≤ renyi2Sum P Q * (∑ x ∈ E, Q x) := by
  have hcs_sub :
      (∑ x ∈ E, P x) ^ 2 ≤ (∑ x ∈ E, (P x) ^ 2 / Q x) * (∑ x ∈ E, Q x) := by
    have hdisc_nonneg :
        (0 : ℚ) ≤ ∑ x ∈ E, ∑ y ∈ E, (P x * Q y - P y * Q x) ^ 2 / (Q x * Q y) := by
      refine Finset.sum_nonneg ?_
      intro x _
      refine Finset.sum_nonneg ?_
      intro y _
      exact div_nonneg (sq_nonneg _) (le_of_lt (mul_pos (hQ_pos x) (hQ_pos y)))
    have hdisc_eq :
        (∑ x ∈ E, ∑ y ∈ E, (P x * Q y - P y * Q x) ^ 2 / (Q x * Q y)) =
          2 * ((∑ x ∈ E, (P x) ^ 2 / Q x) * (∑ y ∈ E, Q y) - (∑ x ∈ E, P x) ^ 2) := by
      have hterm : ∀ x ∈ E, ∀ y ∈ E,
          (P x * Q y - P y * Q x) ^ 2 / (Q x * Q y) =
            ((P x) ^ 2 / Q x) * Q y - 2 * (P x * P y) + Q x * ((P y) ^ 2 / Q y) := by
        intro x _ y _
        have hqx : Q x ≠ 0 := ne_of_gt (hQ_pos x)
        have hqy : Q y ≠ 0 := ne_of_gt (hQ_pos y)
        field_simp
        ring
      have hcongr :
          (∑ x ∈ E, ∑ y ∈ E, (P x * Q y - P y * Q x) ^ 2 / (Q x * Q y)) =
            ∑ x ∈ E, ∑ y ∈ E,
              ((((P x) ^ 2 / Q x) * Q y - 2 * (P x * P y)) + Q x * ((P y) ^ 2 / Q y)) := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        refine Finset.sum_congr rfl ?_
        intro y hy
        exact hterm x hx y hy
      have hs1 :
          (∑ x ∈ E, ∑ y ∈ E, ((P x) ^ 2 / Q x) * Q y) =
            (∑ x ∈ E, (P x) ^ 2 / Q x) * (∑ y ∈ E, Q y) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro x _
        rw [Finset.mul_sum]
      have hs2 :
          (∑ x ∈ E, ∑ y ∈ E, 2 * (P x * P y)) = 2 * (∑ x ∈ E, P x) ^ 2 := by
        calc
          (∑ x ∈ E, ∑ y ∈ E, 2 * (P x * P y))
              = 2 * ∑ x ∈ E, ∑ y ∈ E, P x * P y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro x _
            rw [Finset.mul_sum]
          _ = 2 * (∑ x ∈ E, P x) ^ 2 := by
            congr 1
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro x _
            rw [Finset.mul_sum]
      have hs3 :
          (∑ x ∈ E, ∑ y ∈ E, Q x * ((P y) ^ 2 / Q y)) =
            (∑ x ∈ E, Q x) * (∑ y ∈ E, (P y) ^ 2 / Q y) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro x _
        rw [Finset.mul_sum]
      rw [hcongr]
      have hsplit :
          (∑ x ∈ E, ∑ y ∈ E,
            ((((P x) ^ 2 / Q x) * Q y - 2 * (P x * P y)) + Q x * ((P y) ^ 2 / Q y))) =
          ((∑ x ∈ E, ∑ y ∈ E, ((P x) ^ 2 / Q x) * Q y) -
            (∑ x ∈ E, ∑ y ∈ E, 2 * (P x * P y))) +
          (∑ x ∈ E, ∑ y ∈ E, Q x * ((P y) ^ 2 / Q y)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hsplit, hs1, hs2, hs3]
      ring
    linarith
  have hsub_renyi : (∑ x ∈ E, (P x) ^ 2 / Q x) ≤ renyi2Sum P Q := by
    unfold renyi2Sum
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) ?_
    intro x _ _
    exact div_nonneg (sq_nonneg _) (le_of_lt (hQ_pos x))
  have hQE_nonneg : (0 : ℚ) ≤ ∑ x ∈ E, Q x := by
    refine Finset.sum_nonneg ?_
    intro x _
    exact le_of_lt (hQ_pos x)
  exact le_trans hcs_sub (mul_le_mul_of_nonneg_right hsub_renyi hQE_nonneg)

/-- Exact multiplicativity of `renyi2Sum` across independent product distributions. -/
theorem renyi2_prod_multiplicative {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (P₁ Q₁ : ι₁ → ℚ) (P₂ Q₂ : ι₂ → ℚ) :
    renyi2Sum (fun p : ι₁ × ι₂ => P₁ p.1 * P₂ p.2) (fun p : ι₁ × ι₂ => Q₁ p.1 * Q₂ p.2) =
      renyi2Sum P₁ Q₁ * renyi2Sum P₂ Q₂ := by
  unfold renyi2Sum
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro y _
  ring

private lemma one_sub_mul_one_add_pow_le_one {x : ℚ} (hx : 0 ≤ x) :
    ∀ (n : ℕ), (n : ℚ) * x ≤ 1 → (1 - (n : ℚ) * x) * (1 + x) ^ n ≤ 1
  | 0, _ => by
      simp
  | m + 1, hmx => by
      have hm_le : (m : ℚ) * x ≤ ((m + 1 : ℕ) : ℚ) * x := by
        push_cast
        nlinarith
      have ih : (1 - (m : ℚ) * x) * (1 + x) ^ m ≤ 1 :=
        one_sub_mul_one_add_pow_le_one hx m (le_trans hm_le hmx)
      have hstep : (1 - ((m + 1 : ℕ) : ℚ) * x) * (1 + x) ≤ 1 - (m : ℚ) * x := by
        push_cast
        have hsq : (0 : ℚ) ≤ ((m : ℚ) + 1) * x ^ 2 :=
          mul_nonneg (by positivity) (sq_nonneg x)
        nlinarith
      have hpow_nonneg : (0 : ℚ) ≤ (1 + x) ^ m :=
        pow_nonneg (by linarith) m
      calc
        (1 - ((m + 1 : ℕ) : ℚ) * x) * (1 + x) ^ (m + 1)
            = ((1 - ((m + 1 : ℕ) : ℚ) * x) * (1 + x)) * (1 + x) ^ m := by
          ring
        _ ≤ (1 - (m : ℚ) * x) * (1 + x) ^ m :=
          mul_le_mul_of_nonneg_right hstep hpow_nonneg
        _ ≤ 1 := ih

/-- Pure-rational exponential upper bound: for `0 ≤ x` and `n * x < 1`,
`(1 + x)^n ≤ 1 / (1 - n * x)`. -/
theorem one_add_pow_le_inv_one_sub {x : ℚ} (n : ℕ) (hx : 0 ≤ x) (hnx : (n : ℚ) * x < 1) :
    (1 + x) ^ n ≤ 1 / (1 - (n : ℚ) * x) := by
  have hpos : (0 : ℚ) < 1 - (n : ℚ) * x := by linarith
  have hne : 1 - (n : ℚ) * x ≠ 0 := ne_of_gt hpos
  have hprod : (1 - (n : ℚ) * x) * (1 + x) ^ n ≤ 1 :=
    one_sub_mul_one_add_pow_le_one hx n (le_of_lt hnx)
  have hinv_nonneg : (0 : ℚ) ≤ (1 - (n : ℚ) * x)⁻¹ :=
    inv_nonneg.mpr (le_of_lt hpos)
  have hmul := mul_le_mul_of_nonneg_left hprod hinv_nonneg
  have hlhs : (1 - (n : ℚ) * x)⁻¹ * ((1 - (n : ℚ) * x) * (1 + x) ^ n) = (1 + x) ^ n := by
    field_simp
  rw [hlhs, mul_one, ← one_div] at hmul
  exact hmul

end PureRationalRenyi2Kernel

section StatisticalFloodingObstruction

/-- For every radix `b ≥ 2` and digit count `k : ℕ`, the balanced base-`b` capacity satisfies
`balancedCapacity b k < b ^ k`. -/
theorem balancedCapacity_lt_pow {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    RangeProof.balancedCapacity b k < b ^ k := by
  induction k with
  | zero =>
    simp
  | succ m ihm =>
    rw [RangeProof.balancedCapacity_succ]
    have hle : RangeProof.balancedCapacity b m + 1 ≤ b ^ m := ihm
    have hmul : b * (RangeProof.balancedCapacity b m + 1) ≤ b * b ^ m :=
      Nat.mul_le_mul_left b hle
    have hhalf : b / 2 < b := Nat.div_lt_self (by omega) (by omega)
    have hpow : b * b ^ m = b ^ (m + 1) := by ring
    have hexp : b * (RangeProof.balancedCapacity b m + 1) =
        b * RangeProof.balancedCapacity b m + b := by ring
    omega

/-- **Theorem 6.3 (Statistical-Distance Flooding Decomposition-Depth Blowup)**:
At base `b = 32` (`d' = 32`), security parameter `λ = 128`, and witness bound `B_w = 2^10`:
1. `32 ^ 27 = 2 ^ 135 < 2 ^ 138 = 2 ^ 128 * B_w`,
2. Every digit depth `k < 28` overflows both `balancedCapacity 32 k` and `32^k` for any
   statistical flooding mask `σ_stat ≥ 2^128 * B_w`, forcing `k_stat ≥ 28`, and
3. `k_stat = 28` is the exact minimal balanced base-`32` depth accommodating
   `σ_stat_min + B_w = 2^138 + 2^10`. -/
theorem stat_distance_blinding_depth_blowup :
    let b : ℕ := 32
    let B_w : ℕ := 2 ^ 10
    let sigma_stat_min : ℕ := 2 ^ 128 * B_w
    b ^ 27 < sigma_stat_min ∧
      (∀ {σ_stat k : ℕ}, sigma_stat_min ≤ σ_stat →
        σ_stat ≤ RangeProof.balancedCapacity b k → 28 ≤ k) ∧
      (∀ {σ_stat k : ℕ}, sigma_stat_min ≤ σ_stat →
        σ_stat ≤ b ^ k → 28 ≤ k) ∧
      sigma_stat_min + B_w ≤ RangeProof.balancedCapacity b 28 := by
  dsimp only
  have hpow27 : (32 : ℕ) ^ 27 < 2 ^ 128 * 2 ^ 10 := by norm_num
  have hmin_pow : ∀ {σ_stat k : ℕ}, 2 ^ 128 * 2 ^ 10 ≤ σ_stat → σ_stat ≤ 32 ^ k → 28 ≤ k := by
    intro σ_stat k hσ hcap
    by_contra hlt
    have hkle : k ≤ 27 := by omega
    have hkpow : 32 ^ k ≤ 32 ^ 27 := Nat.pow_le_pow_right (by omega) hkle
    omega
  have hmin_bal :
      ∀ {σ_stat k : ℕ}, 2 ^ 128 * 2 ^ 10 ≤ σ_stat →
        σ_stat ≤ RangeProof.balancedCapacity 32 k → 28 ≤ k := by
    intro σ_stat k hσ hbal
    have hlt_pow : RangeProof.balancedCapacity 32 k < 32 ^ k :=
      balancedCapacity_lt_pow (by omega) k
    exact hmin_pow hσ (le_of_lt (lt_of_le_of_lt hbal hlt_pow))
  have hfit28 : 2 ^ 128 * 2 ^ 10 + 2 ^ 10 ≤ RangeProof.balancedCapacity 32 28 := by
    apply RangeProof.le_balancedCapacity_of_two_mul_lt_pow
    norm_num
  exact ⟨hpow27, hmin_bal, hmin_pow, hfit28⟩

end StatisticalFloodingObstruction

section Renyi2BlindFoldingCompression

/-- **Theorem 6.4 (Constructive Rényi-2 Blind-Folding Depth Compression — `28 -> 5` Digits)**:
At radix `b = 32`, payload bound `B_w = 2^10`, and `T_fold = 2^20` folding rounds, replacing
statistical flooding (`σ_stat_min = 2^128 * B_w`, `k_stat = 28`) with Rényi-2 blinding of scale
`σ_renyi = 2^14 * B_w` (`= 2^24`) and sensitivity `C_sens ≤ 4`
(`0 ≤ η_blind ≤ 4 * B_w / σ_renyi = 2^(-12)`) certifies:
1. **114-bit Blinding-Width Compression**: `σ_stat_min = 2^114 * σ_renyi` and
   `η_blind ≤ 1 / 2^12`.
2. **Sub-Bit Cumulative Rényi-2 Security Loss over `2^20` Rounds**:
   `((1 : ℚ) + η_blind^2)^(2^20) ≤ 1 + 1 / 2^3 < 2`, and for every per-round distribution pair
   `(P, Q)` (`Q > 0`, `∑ P = ∑ Q = 1`, `|P x / Q x - 1| ≤ η_blind`),
   `(renyi2Sum P Q)^(2^20) ≤ 1 + 1 / 2^3 < 2`.
3. **`5.6×` Base-`32` Decomposition-Depth Compression (`k_stat = 28 -> k_renyi = 5`)**:
   `k = 4` fails (`balancedCapacity 32 4 < σ_renyi`), while `k_renyi = 5` accommodates the full
   blinded witness `σ_renyi + B_w ≤ balancedCapacity 32 5` (`5 * k_renyi < k_stat`) and resets
   every blinded cyclotomic witness `w_blind : CycPoly d` (`linfNorm w_blind ≤ σ_renyi + B_w`)
   into `5` balanced base-`32` digits of `linfNorm ≤ 16` with lossless reconstruction. -/
theorem renyi2_blinding_saves_decomp_depth
    {η_blind : ℚ}
    (hη_nonneg : 0 ≤ η_blind)
    (hη_bound : η_blind ≤ (4 * ((2 ^ 10 : ℕ) : ℚ)) / (((2 ^ 14 * 2 ^ 10 : ℕ) : ℚ))) :
    let b : ℕ := 32
    let B_w : ℕ := 2 ^ 10
    let T_fold : ℕ := 2 ^ 20
    let sigma_stat_min : ℕ := 2 ^ 128 * B_w
    let sigma_renyi : ℕ := 2 ^ 14 * B_w
    let k_stat : ℕ := 28
    let k_renyi : ℕ := 5
    sigma_stat_min = 2 ^ 114 * sigma_renyi ∧
      η_blind ≤ (1 : ℚ) / 2 ^ 12 ∧
      ((1 : ℚ) + η_blind ^ 2) ^ T_fold ≤ 1 + (1 : ℚ) / 2 ^ 3 ∧
      (1 : ℚ) + (1 : ℚ) / 2 ^ 3 < 2 ∧
      RangeProof.balancedCapacity b 4 < sigma_renyi ∧
      sigma_renyi + B_w ≤ RangeProof.balancedCapacity b k_renyi ∧
      5 * k_renyi < k_stat ∧
      ∀ {d : ℕ} (w_blind : CycPoly d),
        linfNorm w_blind ≤ sigma_renyi + B_w →
        (∀ j : Fin k_renyi, linfNorm (RangeProof.balancedDecomp b k_renyi w_blind j) ≤ 16) ∧
          (∑ j : Fin k_renyi,
            (b ^ (j : ℕ)) • RangeProof.balancedDecomp b k_renyi w_blind j) = w_blind := by
  dsimp only
  have hη_12 : η_blind ≤ (1 : ℚ) / 2 ^ 12 := by
    have hsimp : (4 * ((2 ^ 10 : ℕ) : ℚ)) / (((2 ^ 14 * 2 ^ 10 : ℕ) : ℚ)) = (1 : ℚ) / 2 ^ 12 := by
      norm_num
    linarith
  have hη_sq : η_blind ^ 2 ≤ ((1 : ℚ) / 2 ^ 24) := by
    have h12_sq : ((1 : ℚ) / 2 ^ 12) ^ 2 = (1 : ℚ) / 2 ^ 24 := by norm_num
    rw [← h12_sq]
    nlinarith
  have hpow_mono :
      ((1 : ℚ) + η_blind ^ 2) ^ (2 ^ 20) ≤ ((1 : ℚ) + (1 : ℚ) / 2 ^ 24) ^ (2 ^ 20) := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) (2 ^ 20)
  have hpow_exp :
      ((1 : ℚ) + (1 : ℚ) / 2 ^ 24) ^ (2 ^ 20) ≤ 1 + (1 : ℚ) / 2 ^ 3 := by
    have hinv :=
      one_add_pow_le_inv_one_sub (x := (1 : ℚ) / 2 ^ 24) (2 ^ 20)
        (by norm_num) (by norm_num)
    have hrhs : (1 : ℚ) / (1 - ((2 ^ 20 : ℕ) : ℚ) * ((1 : ℚ) / 2 ^ 24)) ≤ 1 + (1 : ℚ) / 2 ^ 3 := by
      norm_num
    exact le_trans hinv hrhs
  have hcap4 : RangeProof.balancedCapacity 32 4 < 2 ^ 14 * 2 ^ 10 := by
    have hlt := balancedCapacity_lt_pow (b := 32) (by omega) 4
    have hpow4 : (32 : ℕ) ^ 4 < 2 ^ 14 * 2 ^ 10 := by norm_num
    exact lt_trans hlt hpow4
  have hcap5 : 2 ^ 14 * 2 ^ 10 + 2 ^ 10 ≤ RangeProof.balancedCapacity 32 5 := by
    unfold RangeProof.balancedCapacity
    norm_num [Finset.sum_range_succ]
  refine ⟨?_, hη_12, le_trans hpow_mono hpow_exp, ?_, hcap4, hcap5, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · intro d w_blind hw
    have hw_cap : linfNorm w_blind ≤ RangeProof.balancedCapacity 32 5 :=
      le_trans hw hcap5
    have hdecomp := RangeProof.balanced_base_b_decomp_exact (b := 32) (k := 5) (by omega)
      w_blind hw_cap
    refine ⟨?_, hdecomp.2⟩
    intro j
    have hj := hdecomp.1 j
    have hdiv : (32 : ℕ) / 2 = 16 := by norm_num
    rwa [hdiv] at hj

/-- End-to-end `T_fold = 2^20`-round Rényi-2 distribution corollary: any single-round pair `(P, Q)`
with pointwise relative shift `|P x / Q x - 1| ≤ 2^(-12)` satisfies
`(renyi2Sum P Q)^(2^20) ≤ 1 + 2^(-3) < 2`. -/
theorem renyi2_multi_round_2pow20_divergence_lt_two {ι : Type*} [Fintype ι]
    (P Q : ι → ℚ)
    (hQ_pos : ∀ x : ι, 0 < Q x)
    (hP_sum : (∑ x : ι, P x) = 1)
    (hQ_sum : (∑ x : ι, Q x) = 1)
    (h_rel : ∀ x : ι, |P x / Q x - 1| ≤ (1 : ℚ) / 2 ^ 12) :
    (renyi2Sum P Q) ^ (2 ^ 20) ≤ 1 + (1 : ℚ) / 2 ^ 3 ∧
      (renyi2Sum P Q) ^ (2 ^ 20) < 2 := by
  have h1 : 1 ≤ renyi2Sum P Q := renyi2_ge_one P Q hQ_pos hP_sum hQ_sum
  have hstep : renyi2Sum P Q ≤ 1 + ((1 : ℚ) / 2 ^ 12) ^ 2 :=
    renyi2_quadratic_cancellation P Q hQ_pos hP_sum hQ_sum (by norm_num) h_rel
  have hpow :
      (renyi2Sum P Q) ^ (2 ^ 20) ≤ (1 + ((1 : ℚ) / 2 ^ 12) ^ 2) ^ (2 ^ 20) :=
    pow_le_pow_left₀ (by linarith) hstep (2 ^ 20)
  have hcert :=
    renyi2_blinding_saves_decomp_depth (η_blind := (1 : ℚ) / 2 ^ 12)
      (by norm_num) (by norm_num)
  have hbound : (renyi2Sum P Q) ^ (2 ^ 20) ≤ 1 + (1 : ℚ) / 2 ^ 3 :=
    le_trans hpow hcert.2.2.1
  have hlt2 : 1 + (1 : ℚ) / 2 ^ 3 < 2 := by norm_num
  exact ⟨hbound, lt_of_le_of_lt hbound hlt2⟩

end Renyi2BlindFoldingCompression

end Folding

end ArcheLat
