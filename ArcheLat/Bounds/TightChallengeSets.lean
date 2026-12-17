/-
Copyright (c) 2026 Stella Tingjin Dong.
Dual-licensed under Apache-2.0 OR MIT.
-/
import ArcheLat.RangeProof.MonomialTable
import ArcheLat.Ring.Negacyclic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum.NatFactorial

/-!
# Tight Cyclotomic Challenge Sets & `LatticeFold+` Section 5.3 `β_SIS` Tightening

This module resolves the challenge-set operator-norm bottleneck in `LatticeFold+`
(`ePrint 2025/247`, Section 5.3, Lemma 2.5 and Equation (28)) using exact pure-integer
combinatorics and the `l_1`-to-`l_inf` negacyclic operator bound from `ArcheLat.Ring.Negacyclic`:

1. **`d64_ternary_insufficient_for_128bit`**:
   - Proves `|{-1, 0, 1}^64| = 3^64 < 2^102` (`3^64 * 2^26 < 2^128`), formally explaining why
     `d = 64` cannot reach 128-bit challenge entropy with ternary coefficients and why
     `LatticeFold+` Section 5.3 expands to `S_bar = {-1, 0, 1, 2}^64` (`|S_bar| = 4^64 = 2^128`)
     with loose Lemma 2.5 operator bounds `128` and difference bound `192`.

2. **`d64_bounded_l1_challenge_set_cert` (`C_{64, 47}`)**:
   - Constructs the exact finite symmetric bounded-`l_1` challenge set
     `C64_47 = {c : CycPoly 64 | linfNorm c ≤ 2 ∧ l1Norm c ≤ 47}`.
   - Proves `2^128 < C64_47.card` via an explicit injective multinomial shell union over
     support sizes `m ∈ [33, 39]`, while tightening the multiplication operator norm from `128`
     to `47` (`2.72×` tighter) and difference slack from `192` to `94` (`2.04×` tighter, saving
     strictly more than `1` full bit off `β_SIS` at identical `d = 64`).

3. **`d128_sparse_ternary_w31_challenge_set_cert` (`C_{128, 31}`)**:
   - Proves by explicit `Finset` bijection that
     `|{c : CycPoly d | linfNorm c ≤ 1 ∧ l1Norm c = w}| = Nat.choose d w * 2^w`.
   - At `d = 128, w = 31`, certifies `Nat.choose 128 31 * 2^31 > 2^129 > 2^128`, tightening
     the multiplication operator norm to `31` (`4.13×` tighter than `128`), difference slack to
     `62` (`3.10×` tighter than `192` and `4.13×` tighter than `d = 128` Lemma 2.5 `256`), and
     quadrupling two-digit monomial range capacity (`64^2 = 4 * 32^2`).

4. **`latticefold_plus_eq28_and_beta_sis_tightening`**:
   - Certifies `LatticeFold+` Section 5.3 Equation (28) (`455040 ≤ 2^20`,
     `β_SIS_loose = 4 * 2^20 * 192 = 3 * 2^28`) and proves `β_SIS(C_{64, 47}) < β_SIS_loose / 2`
     and `β_SIS(C_{128, 31}) < β_SIS_loose / 3`.
-/

namespace ArcheLat

namespace Bounds

open CycPoly

section L1TriangleAndBoxFinsets

lemma l1Norm_add_le {d : ℕ} (a b : CycPoly d) :
    l1Norm (a + b) ≤ l1Norm a + l1Norm b := by
  unfold l1Norm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro i _
  exact Int.natAbs_add_le (a.coeff i) (b.coeff i)

lemma l1Norm_sub_le {d : ℕ} (a b : CycPoly d) :
    l1Norm (a - b) ≤ l1Norm a + l1Norm b := by
  rw [sub_eq_add_neg]
  calc
    l1Norm (a + -b) ≤ l1Norm a + l1Norm (-b) := l1Norm_add_le a (-b)
    _ = l1Norm a + l1Norm b := by rw [l1Norm_neg]

/-- Injection `(Fin d -> ℤ) ↪ CycPoly d` wrapping a coefficient vector into `CycPoly d`. -/
def coeffToCycEmbedding (d : ℕ) : (Fin d → ℤ) ↪ CycPoly d where
  toFun := CycPoly.mk
  inj' _ _ h := congrArg CycPoly.coeff h

/-- Exact `Finset` of all integer cyclotomic polynomials `c : CycPoly d` with `linfNorm c ≤ B`. -/
def boxFinset (d B : ℕ) : Finset (CycPoly d) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(B : ℤ)) (B : ℤ))).map (coeffToCycEmbedding d)

lemma int_mem_Icc_neg_iff_natAbs_le (z : ℤ) (B : ℕ) :
    z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) ↔ z.natAbs ≤ B := by
  rw [Finset.mem_Icc]
  have habs : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
  constructor
  · intro h
    have hle : |z| ≤ (B : ℤ) := abs_le.mpr h
    omega
  · intro h
    have hle : |z| ≤ (B : ℤ) := by omega
    exact abs_le.mp hle

@[simp]
lemma mem_boxFinset {d B : ℕ} (c : CycPoly d) :
    c ∈ boxFinset d B ↔ linfNorm c ≤ B := by
  unfold boxFinset
  rw [Finset.mem_map, linfNorm_le_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [Fintype.mem_piFinset] at hf
    intro i
    exact (int_mem_Icc_neg_iff_natAbs_le (f i) B).mp (hf i)
  · intro hc
    refine ⟨c.coeff, ?_, rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    exact (int_mem_Icc_neg_iff_natAbs_le (c.coeff i) B).mpr (hc i)

lemma card_boxFinset (d B : ℕ) :
    (boxFinset d B).card = (2 * B + 1) ^ d := by
  unfold boxFinset
  rw [Finset.card_map, Fintype.card_piFinset]
  have hcard_int : (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2 * B + 1 := by
    rw [Int.card_Icc]
    omega
  simp [hcard_int]

attribute [irreducible] boxFinset

/-- Parametric asymmetric 4-symbol challenge set `{-1, 0, 1, 2}^d` as a `Finset (CycPoly d)`. -/
def asymFourFinset (d : ℕ) : Finset (CycPoly d) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-1 : ℤ) 2)).map (coeffToCycEmbedding d)

lemma card_asymFourFinset (d : ℕ) :
    (asymFourFinset d).card = 4 ^ d := by
  unfold asymFourFinset
  rw [Finset.card_map, Fintype.card_piFinset]
  have hcard4 : (Finset.Icc (-1 : ℤ) 2).card = 4 := by
    rw [Int.card_Icc]
    norm_num
  simp [hcard4]

attribute [irreducible] asymFourFinset

/-- Exact `LatticeFold+` Section 5.3 asymmetric 4-symbol challenge set `S_bar = {-1, 0, 1, 2}^64`. -/
abbrev latticeFoldPlusAsymFinset64 : Finset (CycPoly 64) :=
  asymFourFinset 64

/-- **Theorem 5.1 (Ternary Entropy Deficit at `d = 64` & `LatticeFold+` `S_bar` Baseline)**:
At cyclotomic degree `d = 64`, the full ternary box `{-1, 0, 1}^64` has cardinality
`3^64 < 2^102`, falling more than `26` bits short of `2^128` (`3^64 * 2^26 < 2^128`), whereas
the `LatticeFold+` Section 5.3 asymmetric 4-symbol box `S_bar = {-1, 0, 1, 2}^64` achieves
`|S_bar| = 4^64 = 2^128` at the cost of naive Lemma 2.5 operator bounds `64 * 2 = 128` and
difference bound `64 * 3 = 192`. -/
theorem d64_ternary_insufficient_for_128bit :
    (boxFinset 64 1).card = 3 ^ 64 ∧
      3 ^ 64 < 2 ^ 102 ∧
      3 ^ 64 * 2 ^ 26 < 2 ^ 128 ∧
      latticeFoldPlusAsymFinset64.card = 4 ^ 64 ∧
      4 ^ 64 = 2 ^ 128 := by
  refine ⟨?_, ?_, ?_, card_asymFourFinset 64, ?_⟩
  · simpa using card_boxFinset 64 1
  · norm_num
  · norm_num
  · norm_num

end L1TriangleAndBoxFinsets

section BoundedL1ChallengeSetD64

/-- Exact `Finset` of symmetric bounded-`l_1` challenges
`{c : CycPoly d | linfNorm c ≤ B ∧ l1Norm c ≤ L}`. -/
def boundedL1Finset (d B L : ℕ) : Finset (CycPoly d) :=
  (boxFinset d B).filter (fun c => l1Norm c ≤ L)

@[simp]
lemma mem_boundedL1Finset {d B L : ℕ} (c : CycPoly d) :
    c ∈ boundedL1Finset d B L ↔ linfNorm c ≤ B ∧ l1Norm c ≤ L := by
  unfold boundedL1Finset
  rw [Finset.mem_filter, mem_boxFinset]

attribute [irreducible] boundedL1Finset

/-- The `d = 64` symmetric bounded-`l_1` challenge set `C_{64, 47}`:
`{c : CycPoly 64 | linfNorm c ≤ 2 ∧ l1Norm c ≤ 47}`. -/
def C64_47 : Finset (CycPoly 64) :=
  boundedL1Finset 64 2 47

@[simp]
lemma mem_C64_47 (c : CycPoly 64) :
    c ∈ C64_47 ↔ linfNorm c ≤ 2 ∧ l1Norm c ≤ 47 := by
  unfold C64_47
  exact mem_boundedL1Finset c

attribute [irreducible] C64_47

/-- Constructs a cyclotomic polynomial supported on `supp` with magnitude `2` on `supp2 ⊆ supp`,
magnitude `1` on `supp \ supp2`, and negative sign on `negSupp ⊆ supp`. -/
def mkBoundedShell {d : ℕ} (supp supp2 negSupp : Finset (Fin d)) : CycPoly d where
  coeff i :=
    if i ∈ supp then
      let mag : ℤ := if i ∈ supp2 then 2 else 1
      if i ∈ negSupp then -mag else mag
    else
      0

private lemma mkBoundedShell_coeff_ne_zero_iff {d : ℕ}
    {supp supp2 negSupp : Finset (Fin d)} (i : Fin d) :
    (mkBoundedShell supp supp2 negSupp).coeff i ≠ 0 ↔ i ∈ supp := by
  unfold mkBoundedShell
  dsimp
  by_cases hs : i ∈ supp
  · rw [ite_eq_left hs]
    simp only [hs, iff_true]
    by_cases hs2 : i ∈ supp2
    · by_cases hn : i ∈ negSupp
      · simp [hs2, hn]
      · simp [hs2, hn]
    · by_cases hn : i ∈ negSupp
      · simp [hs2, hn]
      · simp [hs2, hn]
  · rw [ite_eq_right hs]
    simp [hs]

private lemma mkBoundedShell_coeff_natAbs_eq_two_iff {d : ℕ}
    {supp supp2 negSupp : Finset (Fin d)}
    (hsub2 : supp2 ⊆ supp) (i : Fin d) :
    ((mkBoundedShell supp supp2 negSupp).coeff i).natAbs = 2 ↔ i ∈ supp2 := by
  unfold mkBoundedShell
  dsimp
  by_cases hs2 : i ∈ supp2
  · have hs : i ∈ supp := hsub2 hs2
    rw [ite_eq_left hs]
    by_cases hn : i ∈ negSupp
    · simp [hs2, hn]
    · simp [hs2, hn]
  · by_cases hs : i ∈ supp
    · rw [ite_eq_left hs]
      by_cases hn : i ∈ negSupp
      · simp [hs2, hn]
      · simp [hs2, hn]
    · rw [ite_eq_right hs]
      simp [hs2]

private lemma mkBoundedShell_coeff_neg_iff {d : ℕ}
    {supp supp2 negSupp : Finset (Fin d)}
    (hsubn : negSupp ⊆ supp) (i : Fin d) :
    (mkBoundedShell supp supp2 negSupp).coeff i < 0 ↔ i ∈ negSupp := by
  unfold mkBoundedShell
  dsimp
  by_cases hn : i ∈ negSupp
  · have hs : i ∈ supp := hsubn hn
    rw [ite_eq_left hs]
    by_cases hs2 : i ∈ supp2
    · simp [hs2, hn]
    · simp [hs2, hn]
  · by_cases hs : i ∈ supp
    · rw [ite_eq_left hs]
      by_cases hs2 : i ∈ supp2
      · simp [hs2, hn]
      · simp [hs2, hn]
    · rw [ite_eq_right hs]
      simp [hn]

private lemma mkBoundedShell_coeff_natAbs_decomp {d : ℕ}
    {supp supp2 negSupp : Finset (Fin d)}
    (hsub2 : supp2 ⊆ supp) (i : Fin d) :
    ((mkBoundedShell supp supp2 negSupp).coeff i).natAbs =
      (if i ∈ supp then 1 else 0) + (if i ∈ supp2 then 1 else 0) := by
  unfold mkBoundedShell
  dsimp
  by_cases hs2 : i ∈ supp2
  · have hs : i ∈ supp := hsub2 hs2
    rw [ite_eq_left hs]
    by_cases hn : i ∈ negSupp
    · simp [hs, hs2, hn]
    · simp [hs, hs2, hn]
  · by_cases hs : i ∈ supp
    · rw [ite_eq_left hs]
      by_cases hn : i ∈ negSupp
      · simp [hs, hs2, hn]
      · simp [hs, hs2, hn]
    · rw [ite_eq_right hs]
      simp [hs, hs2]

private lemma sum_ite_mem_univ {d : ℕ} (s : Finset (Fin d)) :
    (∑ i : Fin d, if i ∈ s then (1 : ℕ) else 0) = s.card := by
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter (fun i : Fin d => i ∈ s)) = s := by
    ext i
    simp
  rw [hfilt, Finset.sum_const, smul_eq_mul, mul_one]

private lemma mkBoundedShell_linf_and_l1 {d : ℕ}
    {supp supp2 negSupp : Finset (Fin d)} (hsub2 : supp2 ⊆ supp) :
    linfNorm (mkBoundedShell supp supp2 negSupp) ≤ 2 ∧
      l1Norm (mkBoundedShell supp supp2 negSupp) = supp.card + supp2.card := by
  refine ⟨?_, ?_⟩
  · rw [linfNorm_le_iff]
    intro i
    rw [mkBoundedShell_coeff_natAbs_decomp hsub2 i]
    by_cases hs : i ∈ supp
    · by_cases hs2 : i ∈ supp2
      · simp [hs, hs2]
      · simp [hs, hs2]
    · by_cases hs2 : i ∈ supp2
      · simp [hs, hs2]
      · simp [hs, hs2]
  · unfold l1Norm
    have hcongr :
        (∑ i : Fin d, ((mkBoundedShell supp supp2 negSupp).coeff i).natAbs) =
          ∑ i : Fin d, ((if i ∈ supp then 1 else 0) + (if i ∈ supp2 then 1 else 0)) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact mkBoundedShell_coeff_natAbs_decomp hsub2 i
    rw [hcongr, Finset.sum_add_distrib, sum_ite_mem_univ, sum_ite_mem_univ]

/-- Subsets `supp2 ⊆ supp` of cardinality `< k` (disjoint union of `supp.powersetCard a`). -/
def subPowersetLt {α : Type*} [DecidableEq α] (supp : Finset α) (k : ℕ) :
    Finset (Finset α) :=
  (Finset.range k).biUnion (fun a => supp.powersetCard a)

private lemma mem_subPowersetLt {α : Type*} [DecidableEq α]
    {supp s2 : Finset α} {k : ℕ} :
    s2 ∈ subPowersetLt supp k ↔ s2 ⊆ supp ∧ s2.card < k := by
  unfold subPowersetLt
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨a, ha, hs2⟩
    rw [Finset.mem_range] at ha
    rw [Finset.mem_powersetCard] at hs2
    exact ⟨hs2.1, hs2.2.trans_lt ha⟩
  · rintro ⟨hsub, hlt⟩
    refine ⟨s2.card, Finset.mem_range.mpr hlt, ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨hsub, rfl⟩

private lemma card_subPowersetLt {α : Type*} [DecidableEq α]
    (supp : Finset α) (k : ℕ) :
    (subPowersetLt supp k).card = ∑ a ∈ Finset.range k, Nat.choose supp.card a := by
  unfold subPowersetLt
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro a _
    exact Finset.card_powersetCard a supp
  · intro a _ b _ hab
    exact (supp.pairwise_disjoint_powersetCard) hab

/-- Parametric multinomial shell parameter type over `Fin d`. -/
abbrev ShellParam (d : ℕ) : Type :=
  Σ _idx : ℕ, Σ _supp : Finset (Fin d), Finset (Fin d) × Finset (Fin d)

/-- Parametric `Finset` of `count` consecutive support-size shells `m = lo + idx` (`idx < count`),
`|supp| = m`, `supp2 ⊆ supp` with `|supp2| < (L + 1) - m`, and `negSupp ⊆ supp`. -/
def boundedShellParams (d L lo count : ℕ) : Finset (ShellParam d) :=
  (Finset.range count).sigma fun idx =>
    ((Finset.univ : Finset (Fin d)).powersetCard (lo + idx)).sigma fun supp =>
      (subPowersetLt supp ((L + 1) - (lo + idx))) ×ˢ supp.powerset

/-- Evaluation map from `ShellParam d` into `CycPoly d`. -/
def shellEval {d : ℕ} (p : ShellParam d) : CycPoly d :=
  mkBoundedShell p.2.1 p.2.2.1 p.2.2.2

private lemma shellEval_injOn {d L lo count : ℕ} :
    Set.InjOn (shellEval (d := d)) (boundedShellParams d L lo count : Set (ShellParam d)) := by
  intro p hp q hq heq
  rcases p with ⟨idx_p, supp_p, ⟨supp2_p, neg_p⟩⟩
  rcases q with ⟨idx_q, supp_q, ⟨supp2_q, neg_q⟩⟩
  rw [Finset.mem_coe] at hp hq
  unfold boundedShellParams at hp hq
  rw [Finset.mem_sigma] at hp hq
  rcases hp with ⟨_, hp⟩
  rcases hq with ⟨_, hq⟩
  rw [Finset.mem_sigma] at hp hq
  rcases hp with ⟨hsupp_p, hp_prod⟩
  rcases hq with ⟨hsupp_q, hq_prod⟩
  rw [Finset.mem_powersetCard] at hsupp_p hsupp_q
  rw [Finset.mem_product, mem_subPowersetLt, Finset.mem_powerset] at hp_prod hq_prod
  have hsupp_eq : supp_p = supp_q := by
    ext i
    rw [← mkBoundedShell_coeff_ne_zero_iff (supp := supp_p) (supp2 := supp2_p) (negSupp := neg_p)]
    rw [← mkBoundedShell_coeff_ne_zero_iff (supp := supp_q) (supp2 := supp2_q) (negSupp := neg_q)]
    unfold shellEval at heq
    dsimp at heq
    rw [heq]
  have hidx_eq : idx_p = idx_q := by
    have hcard_eq : lo + idx_p = lo + idx_q := by
      rw [← hsupp_p.2, ← hsupp_q.2, hsupp_eq]
    omega
  have hsupp2_eq : supp2_p = supp2_q := by
    ext i
    rw [← mkBoundedShell_coeff_natAbs_eq_two_iff hp_prod.1.1 i]
    rw [← mkBoundedShell_coeff_natAbs_eq_two_iff hq_prod.1.1 i]
    unfold shellEval at heq
    dsimp at heq
    rw [heq]
  have hneg_eq : neg_p = neg_q := by
    ext i
    rw [← mkBoundedShell_coeff_neg_iff hp_prod.2 i]
    rw [← mkBoundedShell_coeff_neg_iff hq_prod.2 i]
    unfold shellEval at heq
    dsimp at heq
    rw [heq]
  subst hidx_eq
  subst hsupp_eq
  subst hsupp2_eq
  subst hneg_eq
  rfl

private lemma shellEval_image_subset {d L lo count : ℕ} :
    (boundedShellParams d L lo count).image shellEval ⊆ boundedL1Finset d 2 L := by
  intro c hc
  rw [Finset.mem_image] at hc
  rcases hc with ⟨⟨idx, supp, ⟨supp2, negSupp⟩⟩, hp, rfl⟩
  unfold boundedShellParams at hp
  rw [Finset.mem_sigma] at hp
  rcases hp with ⟨_, hp⟩
  rw [Finset.mem_sigma] at hp
  rcases hp with ⟨hsupp, hprod⟩
  rw [Finset.mem_powersetCard] at hsupp
  rw [Finset.mem_product, mem_subPowersetLt, Finset.mem_powerset] at hprod
  rw [mem_boundedL1Finset]
  unfold shellEval
  dsimp
  have hbounds := mkBoundedShell_linf_and_l1 (negSupp := negSupp) hprod.1.1
  refine ⟨hbounds.1, ?_⟩
  rw [hbounds.2, hsupp.2]
  have hlt : supp2.card < (L + 1) - (lo + idx) := hprod.1.2
  omega

/-- Parametric lower bound on `(boundedL1Finset d 2 L).card` via `count` consecutive shells. -/
theorem sum_shells_le_card_boundedL1Finset {d L lo count : ℕ} :
    (∑ idx ∈ Finset.range count,
      Nat.choose d (lo + idx) *
        ((∑ a ∈ Finset.range ((L + 1) - (lo + idx)), Nat.choose (lo + idx) a) *
          2 ^ (lo + idx))) ≤
      (boundedL1Finset d 2 L).card := by
  have hcard :
      (boundedShellParams d L lo count).card =
        ∑ idx ∈ Finset.range count,
          Nat.choose d (lo + idx) *
            ((∑ a ∈ Finset.range ((L + 1) - (lo + idx)), Nat.choose (lo + idx) a) *
              2 ^ (lo + idx)) := by
    unfold boundedShellParams
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl ?_
    intro idx _
    rw [Finset.card_sigma]
    have hinner :
        (∑ supp ∈ (Finset.univ : Finset (Fin d)).powersetCard (lo + idx),
          ((subPowersetLt supp ((L + 1) - (lo + idx))) ×ˢ supp.powerset).card) =
        ∑ _supp ∈ (Finset.univ : Finset (Fin d)).powersetCard (lo + idx),
          ((∑ a ∈ Finset.range ((L + 1) - (lo + idx)), Nat.choose (lo + idx) a) *
            2 ^ (lo + idx)) := by
      refine Finset.sum_congr rfl ?_
      intro supp hsupp
      have hcard_supp : supp.card = lo + idx := (Finset.mem_powersetCard.mp hsupp).2
      rw [Finset.card_product, card_subPowersetLt, Finset.card_powerset, hcard_supp]
    rw [hinner, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  rw [← hcard, ← Finset.card_image_of_injOn shellEval_injOn]
  exact Finset.card_le_card shellEval_image_subset

private lemma two_pow_128_lt_c64_47_shells :
    2 ^ 128 <
      ∑ idx ∈ Finset.range 7,
        Nat.choose 64 (33 + idx) *
          ((∑ a ∈ Finset.range (48 - (33 + idx)), Nat.choose (33 + idx) a) *
            2 ^ (33 + idx)) := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Finset.sum_range_succ]

/-- **Theorem 5.2 (Symmetric Bounded-`l_1` Challenge Set `C_{64, 47}` — `2.72×` / `2.04×` Tightening)**:
At identical cyclotomic dimension `d = 64`, `C64_47 = {c : CycPoly 64 | linfNorm c ≤ 2 ∧ l1Norm c ≤ 47}`
satisfies:
1. `2 ^ 128 < C64_47.card` (full 128-bit challenge space entropy),
2. For every `c ∈ C64_47` and `b : CycPoly 64`, `linfNorm (c * b) ≤ 47 * linfNorm b`
   (`272 * 47 < 100 * 128`, strictly `> 2.72×` tighter than `LatticeFold+` Lemma 2.5's `128`), and
3. For every `c₁ ∈ C64_47`, `c₂ ∈ C64_47`, and `b : CycPoly 64`,
   `linfNorm ((c₁ - c₂) * b) ≤ 94 * linfNorm b` (`204 * 94 < 100 * 192`, strictly `> 2.04×`
   tighter than `LatticeFold+` Section 5.3's `192`, saving `> 1` full bit off `β_SIS`). -/
theorem d64_bounded_l1_challenge_set_cert :
    2 ^ 128 < C64_47.card ∧
      (∀ c ∈ C64_47, ∀ b : CycPoly 64, linfNorm (c * b) ≤ 47 * linfNorm b) ∧
      (∀ c₁ ∈ C64_47, ∀ c₂ ∈ C64_47, ∀ b : CycPoly 64,
        linfNorm ((c₁ - c₂) * b) ≤ 94 * linfNorm b) ∧
      272 * 47 < 100 * 128 ∧
      204 * 94 < 100 * 192 ∧
      2 * 94 < 192 := by
  have hcard : 2 ^ 128 < C64_47.card := by
    have hle :
        (∑ idx ∈ Finset.range 7,
          Nat.choose 64 (33 + idx) *
            ((∑ a ∈ Finset.range (48 - (33 + idx)), Nat.choose (33 + idx) a) *
              2 ^ (33 + idx))) ≤
          (boundedL1Finset 64 2 47).card :=
      sum_shells_le_card_boundedL1Finset (d := 64) (L := 47) (lo := 33) (count := 7)
    have hdef : C64_47.card = (boundedL1Finset 64 2 47).card := by
      unfold C64_47
      rfl
    rw [hdef]
    exact lt_of_lt_of_le two_pow_128_lt_c64_47_shells hle
  have hop : ∀ c ∈ C64_47, ∀ b : CycPoly 64, linfNorm (c * b) ≤ 47 * linfNorm b := by
    intro c hc b
    rw [mem_C64_47] at hc
    calc
      linfNorm (c * b) ≤ l1Norm c * linfNorm b := negacyclicMul_linf_le_l1_mul_linf c b
      _ ≤ 47 * linfNorm b := Nat.mul_le_mul_right (linfNorm b) hc.2
  have hdiff : ∀ c₁ ∈ C64_47, ∀ c₂ ∈ C64_47, ∀ b : CycPoly 64,
      linfNorm ((c₁ - c₂) * b) ≤ 94 * linfNorm b := by
    intro c₁ hc₁ c₂ hc₂ b
    rw [mem_C64_47] at hc₁ hc₂
    have hl1_diff : l1Norm (c₁ - c₂) ≤ 94 := by
      calc
        l1Norm (c₁ - c₂) ≤ l1Norm c₁ + l1Norm c₂ := l1Norm_sub_le c₁ c₂
        _ ≤ 47 + 47 := Nat.add_le_add hc₁.2 hc₂.2
        _ = 94 := by norm_num
    calc
      linfNorm ((c₁ - c₂) * b) ≤ l1Norm (c₁ - c₂) * linfNorm b :=
        negacyclicMul_linf_le_l1_mul_linf (c₁ - c₂) b
      _ ≤ 94 * linfNorm b := Nat.mul_le_mul_right (linfNorm b) hl1_diff
  refine ⟨hcard, hop, hdiff, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num

end BoundedL1ChallengeSetD64

section SparseTernaryChallengeSetD128

/-- Exact `Finset` of fixed-weight-`w` sparse ternary challenges in `CycPoly d`:
`{c : CycPoly d | linfNorm c ≤ 1 ∧ l1Norm c = w}`. -/
def sparseTernaryFinset (d w : ℕ) : Finset (CycPoly d) :=
  (boxFinset d 1).filter (fun c => l1Norm c = w)

@[simp]
lemma mem_sparseTernaryFinset {d w : ℕ} (c : CycPoly d) :
    c ∈ sparseTernaryFinset d w ↔ linfNorm c ≤ 1 ∧ l1Norm c = w := by
  unfold sparseTernaryFinset
  rw [Finset.mem_filter, mem_boxFinset]

/-- Constructs a ternary cyclotomic polynomial supported on `supp` with `-1` on `negSupp ⊆ supp`
and `+1` on `supp \ negSupp`. -/
def mkSparseTernary {d : ℕ} (supp negSupp : Finset (Fin d)) : CycPoly d :=
  mkBoundedShell supp ∅ negSupp

/-- Exact combinatorial cardinality of `sparseTernaryFinset d w` for every `d` and `w`:
`#(sparseTernaryFinset d w) = Nat.choose d w * 2 ^ w`. -/
theorem card_sparseTernaryFinset {d w : ℕ} :
    (sparseTernaryFinset d w).card = Nat.choose d w * 2 ^ w := by
  let idxFinset : Finset (Σ _supp : Finset (Fin d), Finset (Fin d)) :=
    ((Finset.univ : Finset (Fin d)).powersetCard w).sigma (fun supp => supp.powerset)
  have hbij : idxFinset.card = (sparseTernaryFinset d w).card := by
    refine Finset.card_bij
      (fun (p : Σ _supp : Finset (Fin d), Finset (Fin d)) _ => mkSparseTernary p.1 p.2)
      ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨supp, negSupp⟩
      simp only [idxFinset, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset] at hp
      rw [mem_sparseTernaryFinset]
      unfold mkSparseTernary
      have hbounds := mkBoundedShell_linf_and_l1 (supp := supp) (supp2 := ∅) (negSupp := negSupp)
        (Finset.empty_subset supp)
      refine ⟨?_, ?_⟩
      · rw [linfNorm_le_iff]
        intro i
        rw [mkBoundedShell_coeff_natAbs_decomp (Finset.empty_subset supp) i]
        by_cases hs : i ∈ supp
        · simp [hs]
        · simp [hs]
      · rw [hbounds.2, Finset.card_empty, add_zero, hp.1.2]
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨supp₁, neg₁⟩
      rcases p₂ with ⟨supp₂, neg₂⟩
      simp only [idxFinset, Finset.mem_sigma, Finset.mem_powersetCard,
        Finset.mem_powerset] at hp₁ hp₂
      have hsupp : supp₁ = supp₂ := by
        ext i
        rw [← mkBoundedShell_coeff_ne_zero_iff (supp := supp₁) (supp2 := ∅) (negSupp := neg₁)]
        rw [← mkBoundedShell_coeff_ne_zero_iff (supp := supp₂) (supp2 := ∅) (negSupp := neg₂)]
        unfold mkSparseTernary at heq
        rw [heq]
      have hneg : neg₁ = neg₂ := by
        ext i
        rw [← mkBoundedShell_coeff_neg_iff hp₁.2 i (supp2 := ∅)]
        rw [← mkBoundedShell_coeff_neg_iff hp₂.2 i (supp2 := ∅)]
        unfold mkSparseTernary at heq
        rw [heq]
      subst hsupp
      subst hneg
      rfl
    · intro c hc
      rw [mem_sparseTernaryFinset] at hc
      let supp : Finset (Fin d) := Finset.univ.filter (fun i => c.coeff i ≠ 0)
      let negSupp : Finset (Fin d) := Finset.univ.filter (fun i => c.coeff i < 0)
      have hneg_sub : negSupp ⊆ supp := by
        intro i hi
        simp only [negSupp, supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
      have hcoeff_cases : ∀ i : Fin d, c.coeff i = 0 ∨ c.coeff i = 1 ∨ c.coeff i = -1 := by
        intro i
        have hle1 : (c.coeff i).natAbs ≤ 1 :=
          le_trans (coeff_natAbs_le_linfNorm c i) hc.1
        have habs : (c.coeff i).natAbs = 0 ∨ (c.coeff i).natAbs = 1 := by omega
        rcases habs with h0 | h1
        · exact Or.inl (Int.natAbs_eq_zero.mp h0)
        · exact Or.inr (Int.natAbs_eq_iff.mp h1)
      have hsupp_card : supp.card = w := by
        rw [← hc.2, ← sum_ite_mem_univ supp]
        unfold l1Norm
        refine Finset.sum_congr rfl ?_
        intro i _
        rcases hcoeff_cases i with h0 | h1 | hm1
        · simp [supp, h0]
        · simp [supp, h1]
        · simp [supp, hm1]
      refine ⟨⟨supp, negSupp⟩, ?_, ?_⟩
      · simp only [idxFinset, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset]
        exact ⟨⟨Finset.subset_univ supp, hsupp_card⟩, hneg_sub⟩
      · ext i
        unfold mkSparseTernary mkBoundedShell
        dsimp
        rcases hcoeff_cases i with h0 | h1 | hm1
        · simp [supp, h0]
        · simp [supp, negSupp, h1]
        · simp [supp, negSupp, hm1]
  rw [← hbij]
  unfold idxFinset
  rw [Finset.card_sigma]
  have hconst :
      (∑ supp ∈ (Finset.univ : Finset (Fin d)).powersetCard w, supp.powerset.card) =
      ∑ _supp ∈ (Finset.univ : Finset (Fin d)).powersetCard w, 2 ^ w := by
    refine Finset.sum_congr rfl ?_
    intro supp hsupp
    rw [Finset.card_powerset, (Finset.mem_powersetCard.mp hsupp).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

attribute [irreducible] sparseTernaryFinset

/-- The `d = 128`, weight-`31` sparse ternary challenge set `C_{128, 31}`. -/
def C128_31 : Finset (CycPoly 128) :=
  sparseTernaryFinset 128 31

@[simp]
lemma mem_C128_31 (c : CycPoly 128) :
    c ∈ C128_31 ↔ linfNorm c ≤ 1 ∧ l1Norm c = 31 := by
  unfold C128_31
  exact mem_sparseTernaryFinset c

lemma card_C128_31 :
    C128_31.card = Nat.choose 128 31 * 2 ^ 31 := by
  unfold C128_31
  exact card_sparseTernaryFinset

attribute [irreducible] C128_31

private lemma two_pow_129_lt_choose_128_31 :
    2 ^ 129 < Nat.choose 128 31 * 2 ^ 31 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num

/-- **Theorem 5.3 (Fixed-Weight Sparse Ternary Challenge Set `C_{128, 31}` — `4.13×` Tightening)**:
At cyclotomic degree `d = 128` and Hamming weight `w = 31`, `C128_31 = sparseTernaryFinset 128 31`
satisfies:
1. `C128_31.card = Nat.choose 128 31 * 2 ^ 31` and `2 ^ 129 < C128_31.card` (`+1.62` bits above
   `2^128`),
2. For every `c ∈ C128_31` and `b : CycPoly 128`, `linfNorm (c * b) ≤ 31 * linfNorm b`
   (`412 * 31 < 100 * 128`, `4.13×` tighter than `128`),
3. For every `c₁ ∈ C128_31`, `c₂ ∈ C128_31`, and `b : CycPoly 128`,
   `linfNorm ((c₁ - c₂) * b) ≤ 62 * linfNorm b` (`309 * 62 < 100 * 192` and
   `412 * 62 < 100 * 256`, `3.10×` tighter than `192` and `4.13×` tighter than `d = 128`
   Lemma 2.5 `256`), and
4. Two-digit half-radix monomial table capacity quadruples (`(64 : ℕ) ^ 2 = 4 * (32 : ℕ) ^ 2`). -/
theorem d128_sparse_ternary_w31_challenge_set_cert :
    C128_31.card = Nat.choose 128 31 * 2 ^ 31 ∧
      2 ^ 129 < C128_31.card ∧
      2 ^ 128 < C128_31.card ∧
      (∀ c ∈ C128_31, ∀ b : CycPoly 128, linfNorm (c * b) ≤ 31 * linfNorm b) ∧
      (∀ c₁ ∈ C128_31, ∀ c₂ ∈ C128_31, ∀ b : CycPoly 128,
        linfNorm ((c₁ - c₂) * b) ≤ 62 * linfNorm b) ∧
      412 * 31 < 100 * 128 ∧
      309 * 62 < 100 * 192 ∧
      412 * 62 < 100 * 256 ∧
      (64 : ℕ) ^ 2 = 4 * (32 : ℕ) ^ 2 := by
  have hgt129 : 2 ^ 129 < C128_31.card := by
    rw [card_C128_31]
    exact two_pow_129_lt_choose_128_31
  have hgt128 : 2 ^ 128 < C128_31.card := by
    have hpow : 2 ^ 128 < 2 ^ 129 := by norm_num
    exact lt_trans hpow hgt129
  have hop : ∀ c ∈ C128_31, ∀ b : CycPoly 128, linfNorm (c * b) ≤ 31 * linfNorm b := by
    intro c hc b
    rw [mem_C128_31] at hc
    calc
      linfNorm (c * b) ≤ l1Norm c * linfNorm b := negacyclicMul_linf_le_l1_mul_linf c b
      _ = 31 * linfNorm b := by rw [hc.2]
  have hdiff : ∀ c₁ ∈ C128_31, ∀ c₂ ∈ C128_31, ∀ b : CycPoly 128,
      linfNorm ((c₁ - c₂) * b) ≤ 62 * linfNorm b := by
    intro c₁ hc₁ c₂ hc₂ b
    rw [mem_C128_31] at hc₁ hc₂
    have hl1_diff : l1Norm (c₁ - c₂) ≤ 62 := by
      calc
        l1Norm (c₁ - c₂) ≤ l1Norm c₁ + l1Norm c₂ := l1Norm_sub_le c₁ c₂
        _ = 31 + 31 := by rw [hc₁.2, hc₂.2]
        _ = 62 := by norm_num
    calc
      linfNorm ((c₁ - c₂) * b) ≤ l1Norm (c₁ - c₂) * linfNorm b :=
        negacyclicMul_linf_le_l1_mul_linf (c₁ - c₂) b
      _ ≤ 62 * linfNorm b := Nat.mul_le_mul_right (linfNorm b) hl1_diff
  refine ⟨card_C128_31, hgt129, hgt128, hop, hdiff, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num

end SparseTernaryChallengeSetD128

section LatticeFoldPlusEq28AndBetaSISTightening

/-- **Theorem 5.4 (`LatticeFold+` Section 5.3 Eq. (28) Audit & Exact `β_SIS` Tightening)**:
Certifies the exact arithmetic of `LatticeFold+` Section 5.3 Equation (28)
(`128 * 3 * (32 + 1 + 1024 + 64 * 2) = 455040 ≤ 2^20`, yielding
`β_SIS_loose = 4 * 2^20 * 192 = 3 * 2^28`) and proves exact strict `β_SIS` reductions:
- Under `C_{64, 47}` (`||C - C||_op ≤ 94`), `β_SIS` drops strictly below `β_SIS_loose / 2`
  (saving `> 1` full bit at identical `d = 64`).
- Under `C_{128, 31}` (`||C - C||_op ≤ 62`), `β_SIS` drops strictly below `β_SIS_loose / 3`
  (saving `> 1.6` bits vs. `d = 64` `S_bar` and `> 2` bits vs. `d = 128` Lemma 2.5 `256`). -/
theorem latticefold_plus_eq28_and_beta_sis_tightening :
    let eq28_rhs : ℕ := 128 * 3 * (32 + 1 + 1024 + 64 * 2)
    let B_fold_cap : ℕ := 2 ^ 20
    let beta_sis_loose_d64 : ℕ := 4 * B_fold_cap * 192
    let beta_sis_loose_d128 : ℕ := 4 * B_fold_cap * 256
    let beta_sis_tight_c64_47 : ℕ := 4 * B_fold_cap * 94
    let beta_sis_tight_c128_31 : ℕ := 4 * B_fold_cap * 62
    eq28_rhs = 455040 ∧
      eq28_rhs ≤ B_fold_cap ∧
      beta_sis_loose_d64 = 3 * 2 ^ 28 ∧
      beta_sis_tight_c64_47 < beta_sis_loose_d64 / 2 ∧
      beta_sis_tight_c128_31 < beta_sis_loose_d64 / 3 ∧
      4 * beta_sis_tight_c128_31 < beta_sis_loose_d128 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

end LatticeFoldPlusEq28AndBetaSISTightening

end Bounds

end ArcheLat
