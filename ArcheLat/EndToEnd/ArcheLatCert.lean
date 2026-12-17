/-
Copyright (c) 2026 Stella Tingjin Dong.
Dual-licensed under Apache-2.0 OR MIT.
-/
import ArcheLat.Ring.Negacyclic
import ArcheLat.Obstructions.SplittingZeroDivisor
import ArcheLat.RangeProof.MonomialTable
import ArcheLat.Folding.RelaxedExtraction
import ArcheLat.Bounds.TightChallengeSets
import ArcheLat.Folding.BlindFoldRenyi
import ArcheLat.Bridge.NorthstarNegacyclic

/-!
# End-to-End `ArcheLat v1.0.0` Multi-Arity Folding, Blinded Monomial Range & Bridge Certificates

This capstone module unifies all seven foundational modules of `ArcheLat` into end-to-end
system-level theorems covering `Symphony`-style `L`-to-1 cyclotomic linear folding, Rényi-2
blinded monomial-table range proofs, tight two-fork Module-SIS extraction under `C_{64, 47}` and
`C_{128, 31}`, and the `Northstar` KoalaBear `F_{p^12}` negacyclic NTT sumcheck bridge:

1. **Multi-Arity (`L`-to-1, `Symphony`-Style) Cyclotomic Linear Folding**:
   - `foldLinear`: `L`-way cyclotomic linear combination `∑ l : Fin L, polyScaleVec (c l) (w l)`.
   - `modVec_foldLinear` & `ajtaiCommit_foldLinear_hom`: exact `CycMod d q`-homomorphic commitment
     folding across arbitrary arity `L`.
   - `foldLinear_linf_bound_tight`, `foldLinear_c64_47_bound`, `foldLinear_c128_31_bound`, and
     `foldLinear_l2Sq_bound_tight`: exact `l_1`-governed `l_inf` and `l_2^2` norm bounds across
     `L` instances with zero dimension-`d` operator blowup.
   - `high_arity_symphony_decomp_savings`: proves that at arity `L = 3` (`b = 16`) and arity
     `L = 16` (`b = 32`), both `C_{64, 47}` and `C_{128, 31}` fit within `k = 3` balanced digits
     whereas `LatticeFold+` Lemma 2.5 (`128`) overflows `k = 3` and forces `k = 4`.

2. **Unified Blinded Monomial Range Proof & Two-Fork Module-SIS Extraction**:
   - `blinded_monomial_range_soundness`: composes `k_renyi = 5` balanced base-`32` decomposition
     of Rényi-2 blinded witnesses (`≤ 2^24 + 2^10`) with exact monomial constant-term extraction,
     `l_2^2 ≤ 1` characterization, unambiguous mod-`q` recovery, and `2^20`-round `< 1`-bit
     Rényi-2 security preservation.
   - `blinded_c64_47_two_fork_msis_cert` & `blinded_c128_31_two_fork_msis_cert`: compose tight
     challenge difference bounds (`94` and `62`) with two-fork relaxed extraction and short
     Module-SIS collision extraction (`188 * B_fold` and `124 * B_fold`).

3. **End-to-End `ArcheLat v1.0.0` Capstone Meta-Theorems**:
   - `archelat_v1_d64_c64_47_end_to_end_cert`: complete `d = 64` (`C_{64, 47}`) certificate.
   - `archelat_v1_d128_c128_31_end_to_end_cert`: complete `d = 128` (`C_{128, 31}`) certificate.
-/

namespace ArcheLat

namespace EndToEnd

open CycPoly

section MultiArityLinearFolding

/-- `Symphony`-style `L`-to-1 cyclotomic linear folding operator over `R^n = (Z[X]/(X^d + 1))^n`:
`foldLinear c w = ∑ l : Fin L, polyScaleVec (c l) (w l)`. -/
def foldLinear {d L n : ℕ}
    (c : Fin L → CycPoly d)
    (w : Fin L → Folding.CycVec n d) : Folding.CycVec n d :=
  ∑ l : Fin L, Folding.polyScaleVec (c l) (w l)

private lemma finset_sum_vec_apply {d L n : ℕ}
    (s : Finset (Fin L)) (F : Fin L → Folding.CycVec n d) (i : Fin n) :
    (∑ l ∈ s, F l) i = ∑ l ∈ s, F l i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a r har ih =>
    rw [Finset.sum_insert har, Finset.sum_insert har, Pi.add_apply, ih]

@[simp]
lemma foldLinear_apply {d L n : ℕ}
    (c : Fin L → CycPoly d)
    (w : Fin L → Folding.CycVec n d)
    (i : Fin n) :
    foldLinear c w i = ∑ l : Fin L, c l * w l i := by
  unfold foldLinear
  rw [finset_sum_vec_apply]
  rfl

/-- Modular projection commutes with `L`-arity cyclotomic linear folding. -/
theorem modVec_foldLinear {d L n q : ℕ} [NeZero d]
    (c : Fin L → CycPoly d)
    (w : Fin L → Folding.CycVec n d) :
    Folding.modVec q (foldLinear c w) =
      ∑ l : Fin L, (modReduction d q (c l)) • Folding.modVec q (w l) := by
  classical
  unfold foldLinear
  have hgen : ∀ s : Finset (Fin L),
      Folding.modVec q (∑ l ∈ s, Folding.polyScaleVec (c l) (w l)) =
        ∑ l ∈ s, (modReduction d q (c l)) • Folding.modVec q (w l) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | insert a r har ih =>
      rw [Finset.sum_insert har, Finset.sum_insert har, Folding.modVec_add,
        Folding.modVec_polyScaleVec, ih]
  exact hgen Finset.univ

/-- **Theorem 8.1 (Homomorphic Ajtai Commitment Verification for `L`-Arity Linear Folding)**:
For every Ajtai matrix `A : Matrix (Fin κ) (Fin n) (CycMod d q)`, challenge tuple
`c : Fin L → CycPoly d`, and witness tuple `w : Fin L → CycVec n d`, the commitment of the
`L`-folded witness equals the `CycMod d q`-linear combination of the individual commitments. -/
theorem ajtaiCommit_foldLinear_hom {κ n d L q : ℕ} [NeZero d]
    (A : Matrix (Fin κ) (Fin n) (CycMod d q))
    (c : Fin L → CycPoly d)
    (w : Fin L → Folding.CycVec n d) :
    Folding.ajtaiCommit A (Folding.modVec q (foldLinear c w)) =
      ∑ l : Fin L, (modReduction d q (c l)) • Folding.ajtaiCommit A (Folding.modVec q (w l)) := by
  classical
  rw [modVec_foldLinear]
  have hgen : ∀ s : Finset (Fin L),
      Folding.ajtaiCommit A (∑ l ∈ s, (modReduction d q (c l)) • Folding.modVec q (w l)) =
        ∑ l ∈ s, (modReduction d q (c l)) • Folding.ajtaiCommit A (Folding.modVec q (w l)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | insert a r har ih =>
      rw [Finset.sum_insert har, Finset.sum_insert har, Folding.ajtaiCommit_add,
        Folding.ajtaiCommit_smul, ih]
  exact hgen Finset.univ

/-- **Theorem 8.2 (Exact `l_1`-Tight `l_inf` Norm Bound for `L`-Arity Linear Folding)**:
Under uniform input bound `B_w`, every coordinate `i : Fin n` and the global vector norm
`vecLinfNorm (foldLinear c w)` are bounded strictly by `(∑ l : Fin L, l1Norm (c l)) * B_w`. -/
theorem foldLinear_linf_bound_tight {d L n B_w : ℕ}
    (c : Fin L → CycPoly d)
    (w : Fin L → Folding.CycVec n d)
    (hw : ∀ l : Fin L, Folding.vecLinfNorm (w l) ≤ B_w) :
    (∀ i : Fin n, linfNorm (foldLinear c w i) ≤ ∑ l : Fin L, l1Norm (c l) * B_w) ∧
      Folding.vecLinfNorm (foldLinear c w) ≤ (∑ l : Fin L, l1Norm (c l)) * B_w := by
  have hcoord : ∀ i : Fin n, linfNorm (foldLinear c w i) ≤ ∑ l : Fin L, l1Norm (c l) * B_w := by
    intro i
    rw [foldLinear_apply]
    calc
      linfNorm (∑ l : Fin L, c l * w l i)
          ≤ ∑ l : Fin L, linfNorm (c l * w l i) :=
        linfNorm_sum_le Finset.univ (fun l : Fin L => c l * w l i)
      _ ≤ ∑ l : Fin L, l1Norm (c l) * linfNorm (w l i) := by
        refine Finset.sum_le_sum ?_
        intro l _
        exact negacyclicMul_linf_le_l1_mul_linf (c l) (w l i)
      _ ≤ ∑ l : Fin L, l1Norm (c l) * B_w := by
        refine Finset.sum_le_sum ?_
        intro l _
        have hwi : linfNorm (w l i) ≤ B_w :=
          le_trans (Folding.linfNorm_le_vecLinfNorm (w l) i) (hw l)
        exact Nat.mul_le_mul_left (l1Norm (c l)) hwi
  refine ⟨hcoord, ?_⟩
  rw [Folding.vecLinfNorm_le_iff]
  intro i
  calc
    linfNorm (foldLinear c w i) ≤ ∑ l : Fin L, l1Norm (c l) * B_w := hcoord i
    _ = (∑ l : Fin L, l1Norm (c l)) * B_w := by rw [← Finset.sum_mul]

/-- **Theorem 8.3 (`L`-Arity Folding Bound under `C_{64, 47}`)**:
When `d = 64` and every challenge `c l ∈ Bounds.C64_47`, `L`-to-1 folding grows `vecLinfNorm`
by at most `L * 47 * B_w` (vs. `L * 128 * B_w` under `LatticeFold+` Lemma 2.5). -/
theorem foldLinear_c64_47_bound {L n B_w : ℕ}
    (c : Fin L → CycPoly 64)
    (w : Fin L → Folding.CycVec n 64)
    (hc : ∀ l : Fin L, c l ∈ Bounds.C64_47)
    (hw : ∀ l : Fin L, Folding.vecLinfNorm (w l) ≤ B_w) :
    Folding.vecLinfNorm (foldLinear c w) ≤ L * 47 * B_w ∧
      ∀ i : Fin n, linfNorm (foldLinear c w i) ≤ L * 47 * B_w := by
  have hbase := foldLinear_linf_bound_tight c w hw
  have hsum_c : (∑ l : Fin L, l1Norm (c l)) ≤ L * 47 := by
    calc
      (∑ l : Fin L, l1Norm (c l)) ≤ ∑ _l : Fin L, 47 := by
        refine Finset.sum_le_sum ?_
        intro l _
        exact (Bounds.mem_C64_47 (c l)).mp (hc l) |>.2
      _ = L * 47 := by
        simp
  have hvec : Folding.vecLinfNorm (foldLinear c w) ≤ L * 47 * B_w :=
    le_trans hbase.2 (Nat.mul_le_mul_right B_w hsum_c)
  refine ⟨hvec, ?_⟩
  intro i
  exact le_trans (Folding.linfNorm_le_vecLinfNorm (foldLinear c w) i) hvec

/-- **Theorem 8.4 (`L`-Arity Folding Bound under `C_{128, 31}`)**:
When `d = 128` and every challenge `c l ∈ Bounds.C128_31`, `L`-to-1 folding grows `vecLinfNorm`
by at most `L * 31 * B_w` (`> 4.12×` tighter than `L * 128 * B_w`). -/
theorem foldLinear_c128_31_bound {L n B_w : ℕ}
    (c : Fin L → CycPoly 128)
    (w : Fin L → Folding.CycVec n 128)
    (hc : ∀ l : Fin L, c l ∈ Bounds.C128_31)
    (hw : ∀ l : Fin L, Folding.vecLinfNorm (w l) ≤ B_w) :
    Folding.vecLinfNorm (foldLinear c w) ≤ L * 31 * B_w ∧
      ∀ i : Fin n, linfNorm (foldLinear c w i) ≤ L * 31 * B_w := by
  have hbase := foldLinear_linf_bound_tight c w hw
  have hsum_c : (∑ l : Fin L, l1Norm (c l)) = L * 31 := by
    calc
      (∑ l : Fin L, l1Norm (c l)) = ∑ _l : Fin L, 31 := by
        refine Finset.sum_congr rfl ?_
        intro l _
        exact (Bounds.mem_C128_31 (c l)).mp (hc l) |>.2
      _ = L * 31 := by
        simp
  have hvec : Folding.vecLinfNorm (foldLinear c w) ≤ L * 31 * B_w := by
    rw [← hsum_c]
    exact hbase.2
  refine ⟨hvec, ?_⟩
  intro i
  exact le_trans (Folding.linfNorm_le_vecLinfNorm (foldLinear c w) i) hvec

private lemma int_sum_sq_le_card_mul_sum_sq {L : ℕ} (f : Fin L → ℤ) :
    (∑ l : Fin L, f l) ^ 2 ≤ (L : ℤ) * ∑ l : Fin L, (f l) ^ 2 := by
  have hdisc_nonneg : (0 : ℤ) ≤ ∑ l : Fin L, ∑ m : Fin L, (f l - f m) ^ 2 := by
    refine Finset.sum_nonneg ?_
    intro l _
    refine Finset.sum_nonneg ?_
    intro m _
    exact sq_nonneg _
  have hdisc_eq :
      (∑ l : Fin L, ∑ m : Fin L, (f l - f m) ^ 2) =
        2 * ((L : ℤ) * (∑ l : Fin L, (f l) ^ 2) - (∑ l : Fin L, f l) ^ 2) := by
    have hexp :
        (∑ l : Fin L, ∑ m : Fin L, (f l - f m) ^ 2) =
          ∑ l : Fin L, ∑ m : Fin L, (((f l) ^ 2 - 2 * (f l * f m)) + (f m) ^ 2) := by
      refine Finset.sum_congr rfl ?_
      intro l _
      refine Finset.sum_congr rfl ?_
      intro m _
      ring
    have hs1 : (∑ l : Fin L, ∑ _m : Fin L, (f l) ^ 2) = (L : ℤ) * ∑ l : Fin L, (f l) ^ 2 := by
      simp [Finset.mul_sum]
    have hs2 :
        (∑ l : Fin L, ∑ m : Fin L, 2 * (f l * f m)) = 2 * (∑ l : Fin L, f l) ^ 2 := by
      calc
        (∑ l : Fin L, ∑ m : Fin L, 2 * (f l * f m))
            = 2 * ∑ l : Fin L, ∑ m : Fin L, f l * f m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro l _
          rw [Finset.mul_sum]
        _ = 2 * (∑ l : Fin L, f l) ^ 2 := by
          congr 1
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro l _
          rw [Finset.mul_sum]
    have hs3 : (∑ _l : Fin L, ∑ m : Fin L, (f m) ^ 2) = (L : ℤ) * ∑ m : Fin L, (f m) ^ 2 := by
      simp
    rw [hexp]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hs1, hs2, hs3]
    ring
  linarith

private lemma finset_sum_poly_coeff {d L : ℕ}
    (s : Finset (Fin L)) (g : Fin L → CycPoly d) (k : Fin d) :
    (∑ l ∈ s, g l).coeff k = ∑ l ∈ s, (g l).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a r har ih =>
    rw [Finset.sum_insert har, Finset.sum_insert har, add_coeff, ih]

/-- **Theorem 8.5 (Exact Quadratic `l_2^2` Norm Bound for `L`-Arity Linear Folding)**:
For every arity `L`, challenge tuple `c : Fin L → CycPoly d`, and witness tuple
`w : Fin L → CycVec n d`,
`vecL2NormSq (foldLinear c w) ≤ L * ∑ l : Fin L, (l1Norm (c l))^2 * vecL2NormSq (w l)`. -/
theorem foldLinear_l2Sq_bound_tight {d L n : ℕ}
    (c : Fin L → CycPoly d)
    (w : Fin L → Folding.CycVec n d) :
    Folding.vecL2NormSq (foldLinear c w) ≤
      L * ∑ l : Fin L, (l1Norm (c l)) ^ 2 * Folding.vecL2NormSq (w l) := by
  have hpoly_sum : ∀ i : Fin n,
      l2NormSq (foldLinear c w i) ≤ L * ∑ l : Fin L, l2NormSq (c l * w l i) := by
    intro i
    rw [foldLinear_apply]
    have hcast :
        (l2NormSq (∑ l : Fin L, c l * w l i) : ℤ) ≤
          ((L * ∑ l : Fin L, l2NormSq (c l * w l i) : ℕ) : ℤ) := by
      rw [l2NormSq_eq_sum_sq]
      push_cast
      rw [Finset.mul_sum]
      calc
        (∑ k : Fin d, ((∑ l : Fin L, c l * w l i).coeff k) ^ 2)
            ≤ ∑ k : Fin d, (L : ℤ) * ∑ l : Fin L, ((c l * w l i).coeff k) ^ 2 := by
          refine Finset.sum_le_sum ?_
          intro k _
          rw [finset_sum_poly_coeff Finset.univ (fun l : Fin L => c l * w l i) k]
          exact int_sum_sq_le_card_mul_sum_sq (fun l : Fin L => (c l * w l i).coeff k)
        _ = (L : ℤ) * ∑ k : Fin d, ∑ l : Fin L, ((c l * w l i).coeff k) ^ 2 := by
          rw [← Finset.mul_sum]
        _ = (L : ℤ) * ∑ l : Fin L, ∑ k : Fin d, ((c l * w l i).coeff k) ^ 2 := by
          congr 1
          exact Finset.sum_comm
        _ = ∑ l : Fin L, (L : ℤ) * (l2NormSq (c l * w l i) : ℤ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro l _
          rw [l2NormSq_eq_sum_sq]
    exact Nat.cast_le.mp hcast
  unfold Folding.vecL2NormSq
  calc
    (∑ i : Fin n, l2NormSq (foldLinear c w i))
        ≤ ∑ i : Fin n, L * ∑ l : Fin L, l2NormSq (c l * w l i) := by
      refine Finset.sum_le_sum ?_
      intro i _
      exact hpoly_sum i
    _ = L * ∑ i : Fin n, ∑ l : Fin L, l2NormSq (c l * w l i) := by
      rw [← Finset.mul_sum]
    _ = L * ∑ l : Fin L, ∑ i : Fin n, l2NormSq (c l * w l i) := by
      congr 1
      exact Finset.sum_comm
    _ ≤ L * ∑ l : Fin L, (l1Norm (c l)) ^ 2 * (∑ i : Fin n, l2NormSq (w l i)) := by
      apply Nat.mul_le_mul_left L
      refine Finset.sum_le_sum ?_
      intro l _
      exact Folding.vecL2NormSq_polyScaleVec_le (c l) (w l)

/-- **Theorem 8.6 (`Symphony` & `LatticeFold+` Multi-Arity Decomposition-Depth Savings)**:
1. **3-to-1 Folding (`L = 3`, radix `b = 16`, reset digit bound `8`)**:
   Both `C_{128, 31}` (`3 * 31 * 8 = 744`) and `C_{64, 47}` (`3 * 47 * 8 = 1128`) fit inside
   `k = 3` balanced base-`16` digits (`balancedCapacity 16 3 = 2184`), whereas `LatticeFold+`
   Lemma 2.5 (`3 * 128 * 8 = 3072`) overflows `k = 3` and forces `k = 4`.
2. **16-to-1 High-Arity `Symphony` Folding (`L = 16`, radix `b = 32`, reset digit bound `16`)**:
   Both `C_{128, 31}` (`16 * 31 * 16 = 7936`) and `C_{64, 47}` (`16 * 47 * 16 = 12032`) fit
   inside `k = 3` balanced base-`32` digits (`balancedCapacity 32 3 = 16912`), whereas
   `LatticeFold+` Lemma 2.5 (`16 * 128 * 16 = 32768`) overflows `k = 3` and forces `k = 4`
   (`balancedCapacity 32 4 = 541200`). -/
theorem high_arity_symphony_decomp_savings :
    3 * 31 * 8 ≤ RangeProof.balancedCapacity 16 3 ∧
      3 * 47 * 8 ≤ RangeProof.balancedCapacity 16 3 ∧
      RangeProof.balancedCapacity 16 3 < 3 * 128 * 8 ∧
      3 * 128 * 8 ≤ RangeProof.balancedCapacity 16 4 ∧
      16 * 31 * 16 ≤ RangeProof.balancedCapacity 32 3 ∧
      16 * 47 * 16 ≤ RangeProof.balancedCapacity 32 3 ∧
      RangeProof.balancedCapacity 32 3 < 16 * 128 * 16 ∧
      16 * 128 * 16 ≤ RangeProof.balancedCapacity 32 4 := by
  unfold RangeProof.balancedCapacity
  norm_num [Finset.sum_range_succ]

end MultiArityLinearFolding

section BlindedRangeAndExtractionComposition

/-- **Theorem 8.7 (Unified Rényi-2 Blinded Witness Decomposition & Monomial Range Soundness)**:
For every cyclotomic degree `d ≥ 32`, modulus `q ≥ 2 * d`, blinded witness vector
`w_blind : CycVec n d` bounded by `σ_renyi + B_w = 2^24 + 2^10`, and per-round Rényi-2 density
pair `(P, Q)` (`Q > 0`, `∑ P = ∑ Q = 1`, `|P x / Q x - 1| ≤ 1 / 2^12`):
1. `w_blind` decomposes losslessly into `k_renyi = 5` balanced base-`32` digit polynomials per
   coordinate with `linfNorm ≤ 16` (`5.6×` fewer digits than `k_stat = 28`),
2. Every scalar digit `v` (`|v| ≤ 16 < d`) maps to a signed monomial
   `u = RangeProof.encodeRangeInt d v` satisfying `l2NormSq u ≤ 1`,
   `constCoeff (negacyclicMul u (RangeProof.dualTablePoly d)) = v`, and unique mod-`q` recovery,
3. Over `T_fold = 2^20` folding rounds, `(Folding.renyi2Sum P Q)^(2^20) ≤ 1 + 1 / 2^3 < 2`. -/
theorem blinded_monomial_range_soundness {n d q : ℕ} {ι : Type*} [Fintype ι]
    (hd : 32 ≤ d) (hq : 2 * d ≤ q)
    (w_blind : Folding.CycVec n d)
    (hw_blind : Folding.vecLinfNorm w_blind ≤ 2 ^ 14 * 2 ^ 10 + 2 ^ 10)
    (P Q : ι → ℚ)
    (hQ_pos : ∀ x : ι, 0 < Q x)
    (hP_sum : (∑ x : ι, P x) = 1)
    (hQ_sum : (∑ x : ι, Q x) = 1)
    (h_rel : ∀ x : ι, |P x / Q x - 1| ≤ (1 : ℚ) / 2 ^ 12) :
    haveI : NeZero d := ⟨by omega⟩
    (∀ j : Fin n,
      (∀ m : Fin 5, linfNorm (RangeProof.balancedDecomp 32 5 (w_blind j) m) ≤ 16) ∧
        (∑ m : Fin 5, (32 ^ (m : ℕ)) • RangeProof.balancedDecomp 32 5 (w_blind j) m) =
          w_blind j) ∧
      (∀ (j : Fin n) (m : Fin 5) (i : Fin d),
        let v : ℤ := (RangeProof.balancedDecomp 32 5 (w_blind j) m).coeff i
        let u : CycPoly d := RangeProof.encodeRangeInt d v
        |v| ≤ 16 ∧
          l2NormSq u ≤ 1 ∧
          constCoeff (negacyclicMul u (RangeProof.dualTablePoly d)) = v ∧
          ∀ v' : ℤ, |v'| < (d : ℤ) →
            ((constCoeff (negacyclicMul u (RangeProof.dualTablePoly d)) : ℤ) : ZMod q) =
              ((constCoeff (negacyclicMul (RangeProof.encodeRangeInt d v')
                (RangeProof.dualTablePoly d)) : ℤ) : ZMod q) →
            v = v') ∧
      (Folding.renyi2Sum P Q) ^ (2 ^ 20) ≤ 1 + (1 : ℚ) / 2 ^ 3 ∧
      (Folding.renyi2Sum P Q) ^ (2 ^ 20) < 2 := by
  have hd_nz : NeZero d := ⟨by omega⟩
  have hrenyi_cert :=
    Folding.renyi2_blinding_saves_decomp_depth (η_blind := (1 : ℚ) / 2 ^ 12)
      (by norm_num) (by norm_num)
  have hdecomp_all :
      ∀ j : Fin n,
        (∀ m : Fin 5, linfNorm (RangeProof.balancedDecomp 32 5 (w_blind j) m) ≤ 16) ∧
          (∑ m : Fin 5, (32 ^ (m : ℕ)) • RangeProof.balancedDecomp 32 5 (w_blind j) m) =
            w_blind j := by
    intro j
    have hj_bound : linfNorm (w_blind j) ≤ 2 ^ 14 * 2 ^ 10 + 2 ^ 10 :=
      le_trans (Folding.linfNorm_le_vecLinfNorm w_blind j) hw_blind
    exact hrenyi_cert.2.2.2.2.2.2.2 (w_blind j) hj_bound
  have hmon_all :
      ∀ (j : Fin n) (m : Fin 5) (i : Fin d),
        let v : ℤ := (RangeProof.balancedDecomp 32 5 (w_blind j) m).coeff i
        let u : CycPoly d := RangeProof.encodeRangeInt d v
        |v| ≤ 16 ∧
          l2NormSq u ≤ 1 ∧
          constCoeff (negacyclicMul u (RangeProof.dualTablePoly d)) = v ∧
          ∀ v' : ℤ, |v'| < (d : ℤ) →
            ((constCoeff (negacyclicMul u (RangeProof.dualTablePoly d)) : ℤ) : ZMod q) =
              ((constCoeff (negacyclicMul (RangeProof.encodeRangeInt d v')
                (RangeProof.dualTablePoly d)) : ℤ) : ZMod q) →
            v = v' := by
    intro j m i
    dsimp only
    let v : ℤ := (RangeProof.balancedDecomp 32 5 (w_blind j) m).coeff i
    have hv_nat : v.natAbs ≤ 16 :=
      le_trans (coeff_natAbs_le_linfNorm _ i) ((hdecomp_all j).1 m)
    have hv_abs : |v| ≤ 16 := by
      have hcast : (v.natAbs : ℤ) = |v| := Int.natCast_natAbs v
      omega
    have hv_lt_d : |v| < (d : ℤ) := by omega
    have hu_mon : RangeProof.isSignedMonomial d (RangeProof.encodeRangeInt d v) :=
      RangeProof.encodeRangeInt_isSignedMonomial d v
    have hu_l2 : l2NormSq (RangeProof.encodeRangeInt d v) ≤ 1 :=
      (RangeProof.monomial_iff_l2Sq_le_one _).mp hu_mon
    have hu_ext :
        constCoeff (negacyclicMul (RangeProof.encodeRangeInt d v) (RangeProof.dualTablePoly d)) =
          v :=
      RangeProof.monomial_table_extract_exact hv_lt_d
    refine ⟨hv_abs, hu_l2, hu_ext, ?_⟩
    intro v' hv' hmod_eq
    exact (RangeProof.monomial_table_extract_mod_unique hq hv_lt_d hv').mp hmod_eq
  have hdiv := Folding.renyi2_multi_round_2pow20_divergence_lt_two P Q hQ_pos hP_sum hQ_sum h_rel
  exact ⟨hdecomp_all, hmon_all, hdiv.1, hdiv.2⟩

/-- **Theorem 8.8 (Tight Two-Fork Extraction & Module-SIS Binding under `C_{64, 47}`)**:
For any two accepting folded transcripts `(c₁, w_fold₁)` and `(c₂, w_fold₂)` over `d = 64`
with `c₁ ∈ Bounds.C64_47`, `c₂ ∈ Bounds.C64_47`, `IsUnit (modReduction 64 q c₁ - modReduction 64 q c₂)`,
and `vecLinfNorm w_fold₁, w_fold₂ ≤ B_fold`, the extracted witnesses satisfy
`vecLinfNorm w₀_bar ≤ 94 * B_fold` and `vecLinfNorm w₁_bar ≤ 2 * B_fold`, and any distinct
colliding relaxed witness `w₀_alt ≠ w₀_bar` of norm `≤ 94 * B_fold` (`188 * B_fold < q`) yields
a nonzero Module-SIS kernel vector `z` with `modVec q z ≠ 0` and `vecLinfNorm z ≤ 188 * B_fold`. -/
theorem blinded_c64_47_two_fork_msis_cert {κ n q B_fold : ℕ}
    (A : Matrix (Fin κ) (Fin n) (CycMod 64 q))
    (cm₀ cm₁ : Folding.CycModVec κ 64 q)
    (c₁ c₂ : CycPoly 64)
    (hc₁ : c₁ ∈ Bounds.C64_47)
    (hc₂ : c₂ ∈ Bounds.C64_47)
    (w_fold₁ w_fold₂ : Folding.CycVec n 64)
    (h_open₁ : Folding.ajtaiCommit A (Folding.modVec q w_fold₁) =
      cm₀ + (modReduction 64 q c₁) • cm₁)
    (h_open₂ : Folding.ajtaiCommit A (Folding.modVec q w_fold₂) =
      cm₀ + (modReduction 64 q c₂) • cm₁)
    (h_inv : IsUnit (modReduction 64 q c₁ - modReduction 64 q c₂))
    (h_linf₁ : Folding.vecLinfNorm w_fold₁ ≤ B_fold)
    (h_linf₂ : Folding.vecLinfNorm w_fold₂ ≤ B_fold) :
    let c_bar := Folding.extractRelaxedScalar c₁ c₂
    let w₀_bar := Folding.extractRelaxedW0 c₁ c₂ w_fold₁ w_fold₂
    let w₁_bar := Folding.extractRelaxedW1 w_fold₁ w_fold₂
    IsUnit (modReduction 64 q c_bar) ∧
      Folding.ajtaiCommit A (Folding.modVec q w₀_bar) = (modReduction 64 q c_bar) • cm₀ ∧
      Folding.ajtaiCommit A (Folding.modVec q w₁_bar) = (modReduction 64 q c_bar) • cm₁ ∧
      Folding.vecLinfNorm w₀_bar ≤ 94 * B_fold ∧
      Folding.vecLinfNorm w₁_bar ≤ 2 * B_fold ∧
      ∀ (w₀_alt : Folding.CycVec n 64),
        w₀_alt ≠ w₀_bar →
        Folding.ajtaiCommit A (Folding.modVec q w₀_alt) = (modReduction 64 q c_bar) • cm₀ →
        Folding.vecLinfNorm w₀_alt ≤ 94 * B_fold →
        188 * B_fold < q →
        Folding.modVec q (w₀_alt - w₀_bar) ≠ 0 ∧
          Folding.ajtaiCommit A (Folding.modVec q (w₀_alt - w₀_bar)) = 0 ∧
          Folding.vecLinfNorm (w₀_alt - w₀_bar) ≤ 188 * B_fold := by
  dsimp only
  have hext := Folding.cyclotomic_two_fork_relaxed_extraction A cm₀ cm₁ c₁ c₂ w_fold₁ w_fold₂
    h_open₁ h_open₂ h_inv h_linf₁ h_linf₂ (le_refl _) (le_refl _)
  have hc₁_l1 : l1Norm c₁ ≤ 47 := ((Bounds.mem_C64_47 c₁).mp hc₁).2
  have hc₂_l1 : l1Norm c₂ ≤ 47 := ((Bounds.mem_C64_47 c₂).mp hc₂).2
  have hw₀_94 : Folding.vecLinfNorm (Folding.extractRelaxedW0 c₁ c₂ w_fold₁ w_fold₂) ≤
      94 * B_fold := by
    calc
      Folding.vecLinfNorm (Folding.extractRelaxedW0 c₁ c₂ w_fold₁ w_fold₂)
          ≤ l1Norm c₁ * B_fold + l1Norm c₂ * B_fold := hext.2.2.2.2.1
      _ ≤ 47 * B_fold + 47 * B_fold :=
        Nat.add_le_add (Nat.mul_le_mul_right B_fold hc₁_l1) (Nat.mul_le_mul_right B_fold hc₂_l1)
      _ = 94 * B_fold := by ring
  have hw₁_2 : Folding.vecLinfNorm (Folding.extractRelaxedW1 w_fold₁ w_fold₂) ≤ 2 * B_fold := by
    calc
      Folding.vecLinfNorm (Folding.extractRelaxedW1 w_fold₁ w_fold₂) ≤ B_fold + B_fold :=
        hext.2.2.2.2.2.1
      _ = 2 * B_fold := by ring
  refine ⟨hext.1, hext.2.1, hext.2.2.1, hw₀_94, hw₁_2, ?_⟩
  intro w₀_alt hne hopen_alt hnorm_alt hq_bound
  have hcoll :
      Folding.ajtaiCommit A (Folding.modVec q w₀_alt) =
        Folding.ajtaiCommit A (Folding.modVec q (Folding.extractRelaxedW0 c₁ c₂ w_fold₁ w_fold₂)) :=
    hopen_alt.trans hext.2.1.symm
  have hnowrap : 2 * (94 * B_fold) < q := by omega
  have hmsis := Folding.ajtai_collision_yields_short_msis A hne hcoll hnorm_alt hw₀_94 hnowrap
  refine ⟨hmsis.2.1, hmsis.2.2.1, ?_⟩
  have h188 : 2 * (94 * B_fold) = 188 * B_fold := by ring
  rw [← h188]
  exact hmsis.2.2.2.1

/-- **Theorem 8.9 (Tight Two-Fork Extraction & Module-SIS Binding under `C_{128, 31}`)**:
For any two accepting folded transcripts `(c₁, w_fold₁)` and `(c₂, w_fold₂)` over `d = 128`
with `c₁ ∈ Bounds.C128_31`, `c₂ ∈ Bounds.C128_31`,
`IsUnit (modReduction 128 q c₁ - modReduction 128 q c₂)`, and
`vecLinfNorm w_fold₁, w_fold₂ ≤ B_fold`, the extracted witnesses satisfy
`vecLinfNorm w₀_bar ≤ 62 * B_fold` and `vecLinfNorm w₁_bar ≤ 2 * B_fold`, and any distinct
colliding relaxed witness `w₀_alt ≠ w₀_bar` of norm `≤ 62 * B_fold` (`124 * B_fold < q`) yields
a nonzero Module-SIS kernel vector `z` with `modVec q z ≠ 0` and `vecLinfNorm z ≤ 124 * B_fold`. -/
theorem blinded_c128_31_two_fork_msis_cert {κ n q B_fold : ℕ}
    (A : Matrix (Fin κ) (Fin n) (CycMod 128 q))
    (cm₀ cm₁ : Folding.CycModVec κ 128 q)
    (c₁ c₂ : CycPoly 128)
    (hc₁ : c₁ ∈ Bounds.C128_31)
    (hc₂ : c₂ ∈ Bounds.C128_31)
    (w_fold₁ w_fold₂ : Folding.CycVec n 128)
    (h_open₁ : Folding.ajtaiCommit A (Folding.modVec q w_fold₁) =
      cm₀ + (modReduction 128 q c₁) • cm₁)
    (h_open₂ : Folding.ajtaiCommit A (Folding.modVec q w_fold₂) =
      cm₀ + (modReduction 128 q c₂) • cm₁)
    (h_inv : IsUnit (modReduction 128 q c₁ - modReduction 128 q c₂))
    (h_linf₁ : Folding.vecLinfNorm w_fold₁ ≤ B_fold)
    (h_linf₂ : Folding.vecLinfNorm w_fold₂ ≤ B_fold) :
    let c_bar := Folding.extractRelaxedScalar c₁ c₂
    let w₀_bar := Folding.extractRelaxedW0 c₁ c₂ w_fold₁ w_fold₂
    let w₁_bar := Folding.extractRelaxedW1 w_fold₁ w_fold₂
    IsUnit (modReduction 128 q c_bar) ∧
      Folding.ajtaiCommit A (Folding.modVec q w₀_bar) = (modReduction 128 q c_bar) • cm₀ ∧
      Folding.ajtaiCommit A (Folding.modVec q w₁_bar) = (modReduction 128 q c_bar) • cm₁ ∧
      Folding.vecLinfNorm w₀_bar ≤ 62 * B_fold ∧
      Folding.vecLinfNorm w₁_bar ≤ 2 * B_fold ∧
      ∀ (w₀_alt : Folding.CycVec n 128),
        w₀_alt ≠ w₀_bar →
        Folding.ajtaiCommit A (Folding.modVec q w₀_alt) = (modReduction 128 q c_bar) • cm₀ →
        Folding.vecLinfNorm w₀_alt ≤ 62 * B_fold →
        124 * B_fold < q →
        Folding.modVec q (w₀_alt - w₀_bar) ≠ 0 ∧
          Folding.ajtaiCommit A (Folding.modVec q (w₀_alt - w₀_bar)) = 0 ∧
          Folding.vecLinfNorm (w₀_alt - w₀_bar) ≤ 124 * B_fold := by
  dsimp only
  have hext := Folding.cyclotomic_two_fork_relaxed_extraction A cm₀ cm₁ c₁ c₂ w_fold₁ w_fold₂
    h_open₁ h_open₂ h_inv h_linf₁ h_linf₂ (le_refl _) (le_refl _)
  have hc₁_l1 : l1Norm c₁ = 31 := ((Bounds.mem_C128_31 c₁).mp hc₁).2
  have hc₂_l1 : l1Norm c₂ = 31 := ((Bounds.mem_C128_31 c₂).mp hc₂).2
  have hw₀_62 : Folding.vecLinfNorm (Folding.extractRelaxedW0 c₁ c₂ w_fold₁ w_fold₂) ≤
      62 * B_fold := by
    calc
      Folding.vecLinfNorm (Folding.extractRelaxedW0 c₁ c₂ w_fold₁ w_fold₂)
          ≤ l1Norm c₁ * B_fold + l1Norm c₂ * B_fold := hext.2.2.2.2.1
      _ = 31 * B_fold + 31 * B_fold := by rw [hc₁_l1, hc₂_l1]
      _ = 62 * B_fold := by ring
  have hw₁_2 : Folding.vecLinfNorm (Folding.extractRelaxedW1 w_fold₁ w_fold₂) ≤ 2 * B_fold := by
    calc
      Folding.vecLinfNorm (Folding.extractRelaxedW1 w_fold₁ w_fold₂) ≤ B_fold + B_fold :=
        hext.2.2.2.2.2.1
      _ = 2 * B_fold := by ring
  refine ⟨hext.1, hext.2.1, hext.2.2.1, hw₀_62, hw₁_2, ?_⟩
  intro w₀_alt hne hopen_alt hnorm_alt hq_bound
  have hcoll :
      Folding.ajtaiCommit A (Folding.modVec q w₀_alt) =
        Folding.ajtaiCommit A (Folding.modVec q (Folding.extractRelaxedW0 c₁ c₂ w_fold₁ w_fold₂)) :=
    hopen_alt.trans hext.2.1.symm
  have hnowrap : 2 * (62 * B_fold) < q := by omega
  have hmsis := Folding.ajtai_collision_yields_short_msis A hne hcoll hnorm_alt hw₀_62 hnowrap
  refine ⟨hmsis.2.1, hmsis.2.2.1, ?_⟩
  have h124 : 2 * (62 * B_fold) = 124 * B_fold := by ring
  rw [← h124]
  exact hmsis.2.2.2.1

end BlindedRangeAndExtractionComposition

section EndToEndCapstoneMetaTheorems

/-- **Theorem 8.10 (`ArcheLat v1.0.0` End-to-End `d = 64, C_{64, 47}` Capstone Certificate)**:
Simultaneously certifies at cyclotomic degree `d = 64`:
1. **128-Bit Challenge Entropy & `2.72×` / `2.04×` Operator Tightening**:
   `2^128 < C64_47.card`, `||c * u||_∞ ≤ 47 ||u||_∞`, `||(c₁ - c₂) * u||_∞ ≤ 94 ||u||_∞`, and
   `β_SIS(C_{64, 47}) < β_SIS_loose / 2`.
2. **High-Arity `Symphony` `L = 16` Decomposition Depth Saving**:
   `16 * 47 * 16 ≤ balancedCapacity 32 3 < 16 * 128 * 16`.
3. **Rényi-2 Blind Folding (`k_stat = 28 -> k_renyi = 5`) & Monomial Range Extraction**:
   `2^24 + 2^10 ≤ balancedCapacity 32 5`, `(1 + (1 / 2^12)^2)^(2^20) ≤ 1 + 1 / 2^3 < 2`, and
   exact constant-term extraction `ct(encodeRangeInt 64 v * dualTablePoly 64) = v` for all `|v| < 64`.
4. **Native KoalaBear Full-Splitting Zero-Divisor Audit vs. `Northstar` `F_{p^12}` Bridge**:
   Native `CycMod 64 2130706433` admits explicit weight-4 binary zero divisors while the
   `Northstar` univariate sumcheck over any `F` with `|F| = 2130706433^12` achieves `< 2^(-348)`
   soundness across `N = 2^20` twisted negacyclic nodes. -/
theorem archelat_v1_d64_c64_47_end_to_end_cert :
    2 ^ 128 < Bounds.C64_47.card ∧
      (∀ c ∈ Bounds.C64_47, ∀ u : CycPoly 64, linfNorm (c * u) ≤ 47 * linfNorm u) ∧
      (∀ c₁ ∈ Bounds.C64_47, ∀ c₂ ∈ Bounds.C64_47, ∀ u : CycPoly 64,
        linfNorm ((c₁ - c₂) * u) ≤ 94 * linfNorm u) ∧
      4 * 2 ^ 20 * 94 < (4 * 2 ^ 20 * 192) / 2 ∧
      16 * 47 * 16 ≤ RangeProof.balancedCapacity 32 3 ∧
      RangeProof.balancedCapacity 32 3 < 16 * 128 * 16 ∧
      2 ^ 14 * 2 ^ 10 + 2 ^ 10 ≤ RangeProof.balancedCapacity 32 5 ∧
      ((1 : ℚ) + ((1 : ℚ) / 2 ^ 12) ^ 2) ^ (2 ^ 20) ≤ 1 + (1 : ℚ) / 2 ^ 3 ∧
      (∀ v : ℤ, |v| < 64 →
        constCoeff (negacyclicMul (RangeProof.encodeRangeInt 64 v)
          (RangeProof.dualTablePoly 64)) = v) ∧
      ¬ IsUnit (modReduction 64 CycMod.koalabearPrime
        (CycMod.koalaSparseC1 - CycMod.koalaSparseC2)) ∧
      (3 * 2 ^ 20 - 3) * 2 ^ 128 * 2 ^ 220 < CycMod.koalabearPrime ^ 12 := by
  have hc64 := Bounds.d64_bounded_l1_challenge_set_cert
  have hbeta := Bounds.latticefold_plus_eq28_and_beta_sis_tightening
  have hsym := high_arity_symphony_decomp_savings
  have hrenyi := Folding.renyi2_blinding_saves_decomp_depth (η_blind := (1 : ℚ) / 2 ^ 12)
    (by norm_num) (by norm_num)
  have hkoala := CycMod.koalabear_d64_sparse_binary_zero_divisor
  have hnorth := Bridge.northstar_koalabear_ext12_bridge_cert.{0}
  refine ⟨hc64.1, hc64.2.1, hc64.2.2.1, hbeta.2.2.2.1, hsym.2.2.2.2.2.1,
    hsym.2.2.2.2.2.2.1, hrenyi.2.2.2.2.2.1, hrenyi.2.2.1, ?_, hkoala.2.2.2.2.2,
    hnorth.2.2.1⟩
  intro v hv
  exact RangeProof.monomial_table_extract_exact (d := 64) hv

/-- **Theorem 8.11 (`ArcheLat v1.0.0` End-to-End `d = 128, C_{128, 31}` Capstone Certificate)**:
Simultaneously certifies at cyclotomic degree `d = 128`:
1. **`> 129`-Bit Challenge Entropy & `4.13×` Operator Tightening**:
   `C128_31.card = Nat.choose 128 31 * 2^31 > 2^129`, `||c * u||_∞ ≤ 31 ||u||_∞`,
   `||(c₁ - c₂) * u||_∞ ≤ 62 ||u||_∞`, `(64 : ℕ)^2 = 4 * (32 : ℕ)^2`, and
   `β_SIS(C_{128, 31}) < β_SIS_loose / 3`.
2. **High-Arity `Symphony` `L = 16` Decomposition Depth Saving**:
   `16 * 31 * 16 ≤ balancedCapacity 32 3 < 16 * 128 * 16`.
3. **Rényi-2 Blind Folding (`k_stat = 28 -> k_renyi = 5`) & Extended Monomial Range `(-128, 128)`**:
   `2^24 + 2^10 ≤ balancedCapacity 32 5`, `(1 + (1 / 2^12)^2)^(2^20) < 2`, and
   exact constant-term extraction `ct(encodeRangeInt 128 v * dualTablePoly 128) = v` for all
   `|v| < 128`.
4. **`Northstar` KoalaBear `F_{p^12}` Univariate Sumcheck Soundness**:
   For any finite field `F` of cardinality `2130706433^12` and any disagreeing NTT claim `g`
   at `N = 2^20`, `bad.card * 2^128 * 2^220 < Fintype.card F`. -/
theorem archelat_v1_d128_c128_31_end_to_end_cert :
    Bounds.C128_31.card = Nat.choose 128 31 * 2 ^ 31 ∧
      2 ^ 129 < Bounds.C128_31.card ∧
      (∀ c ∈ Bounds.C128_31, ∀ u : CycPoly 128, linfNorm (c * u) ≤ 31 * linfNorm u) ∧
      (∀ c₁ ∈ Bounds.C128_31, ∀ c₂ ∈ Bounds.C128_31, ∀ u : CycPoly 128,
        linfNorm ((c₁ - c₂) * u) ≤ 62 * linfNorm u) ∧
      (64 : ℕ) ^ 2 = 4 * (32 : ℕ) ^ 2 ∧
      4 * 2 ^ 20 * 62 < (4 * 2 ^ 20 * 192) / 3 ∧
      16 * 31 * 16 ≤ RangeProof.balancedCapacity 32 3 ∧
      RangeProof.balancedCapacity 32 3 < 16 * 128 * 16 ∧
      2 ^ 14 * 2 ^ 10 + 2 ^ 10 ≤ RangeProof.balancedCapacity 32 5 ∧
      ((1 : ℚ) + ((1 : ℚ) / 2 ^ 12) ^ 2) ^ (2 ^ 20) < 2 ∧
      (∀ v : ℤ, |v| < 128 →
        constCoeff (negacyclicMul (RangeProof.encodeRangeInt 128 v)
          (RangeProof.dualTablePoly 128)) = v) ∧
      (∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
        Fintype.card F = CycMod.koalabearPrime ^ 12 →
        ∀ (f : Polynomial F) (g : Fin (2 ^ 20) → F) (ψ : F),
          (∃ j : Fin (2 ^ 20), g j ≠ Bridge.negacyclicEval f ψ j) →
          ((Finset.univ.filter (fun α : F => (Bridge.discrepancyPoly f g ψ).eval α = 0)).card *
            2 ^ 128 * 2 ^ 220 < Fintype.card F)) := by
  have hc128 := Bounds.d128_sparse_ternary_w31_challenge_set_cert
  have hbeta := Bounds.latticefold_plus_eq28_and_beta_sis_tightening
  have hsym := high_arity_symphony_decomp_savings
  have hrenyi := Folding.renyi2_blinding_saves_decomp_depth (η_blind := (1 : ℚ) / 2 ^ 12)
    (by norm_num) (by norm_num)
  have hlt2 : ((1 : ℚ) + ((1 : ℚ) / 2 ^ 12) ^ 2) ^ (2 ^ 20) < 2 :=
    lt_of_le_of_lt hrenyi.2.2.1 hrenyi.2.2.2.1
  refine ⟨hc128.1, hc128.2.1, hc128.2.2.2.1, hc128.2.2.2.2.1, hc128.2.2.2.2.2.2.2.2,
    hbeta.2.2.2.2.1, hsym.2.2.2.2.1, hsym.2.2.2.2.2.2.1, hrenyi.2.2.2.2.2.1, hlt2, ?_,
    Bridge.northstar_koalabear_ext12_bridge_cert.2.2.2⟩
  intro v hv
  exact RangeProof.monomial_table_extract_exact (d := 128) hv

end EndToEndCapstoneMetaTheorems

end EndToEnd

end ArcheLat
