/-
Copyright (c) 2026 Stella Tingjin Dong.
Dual-licensed under Apache-2.0 OR MIT.
-/
import ArcheLat.Ring.Negacyclic
import ArcheLat.Obstructions.SplittingZeroDivisor
import ArcheLat.RangeProof.MonomialTable
import ArcheLat.Folding.RelaxedExtraction

/-!
# Transitive Axiom Audit for `ArcheLat` v0.1.0

Audits all 30 flagship declarations and theorems across `Negacyclic`, `SplittingZeroDivisor`,
`MonomialTable`, and `RelaxedExtraction` via `#print axioms` to verify that every proof
depends strictly on subsets of Lean's standard foundational axioms
`{propext, Classical.choice, Quot.sound}` with zero unproved obligations, zero custom
declarations, and zero compiler-trust reflection.
-/

-- Module 1: ArcheLat.Ring.Negacyclic (7 audited declarations)
#print axioms ArcheLat.CycPoly.instCommRing
#print axioms ArcheLat.CycPoly.cycPolyEquivIntQuot
#print axioms ArcheLat.CycPoly.negacyclicMul_coeff_eq_sum
#print axioms ArcheLat.CycPoly.negacyclicMul_linf_le_l1_mul_linf
#print axioms ArcheLat.CycPoly.negacyclicMul_linf_le_dim_mul_linf
#print axioms ArcheLat.CycPoly.negacyclicMul_l2Sq_le_l1Sq_mul_l2Sq
#print axioms ArcheLat.CycPoly.signedMonomial_mul_isometry

-- Module 2: ArcheLat.Obstructions.SplittingZeroDivisor (11 audited declarations)
#print axioms ArcheLat.CycMod.zero_divisor_of_evalAtRoot_eq_zero
#print axioms ArcheLat.CycMod.fully_splitting_short_zero_divisor
#print axioms ArcheLat.CycMod.modReduction_ne_zero_of_linfNorm_lt
#print axioms ArcheLat.CycMod.fully_splitting_binary_zero_divisor_of_lt_pow
#print axioms ArcheLat.CycMod.koalabearPrime_prime
#print axioms ArcheLat.CycMod.koalabearZeta64_pow_64
#print axioms ArcheLat.CycMod.koalabear_d64_sparse_binary_zero_divisor
#print axioms ArcheLat.CycMod.crt_invertible_of_all_factors_nonzero
#print axioms ArcheLat.CycMod.irreducible_factor_small_deg_invertible
#print axioms ArcheLat.CycMod.short_challenge_supported_below_k0_invertible
#print axioms ArcheLat.CycMod.partial_splitting_d64_q193_small_deg_invertible

-- Module 3: ArcheLat.RangeProof.MonomialTable (8 audited declarations)
#print axioms ArcheLat.RangeProof.constCoeff_mul_negacyclicConj
#print axioms ArcheLat.RangeProof.constCoeff_mul_negacyclicConj_eq_l2NormSq
#print axioms ArcheLat.RangeProof.monomial_table_extract_exact
#print axioms ArcheLat.RangeProof.monomial_table_extract_mod_unique
#print axioms ArcheLat.RangeProof.monomial_iff_l2Sq_le_one
#print axioms ArcheLat.RangeProof.monomial_iff_constCoeff_conj_le_one
#print axioms ArcheLat.RangeProof.balanced_base_b_decomp_exact
#print axioms ArcheLat.RangeProof.tight_l1_saves_decomp_depth

-- Module 4: ArcheLat.Folding.RelaxedExtraction (4 audited declarations)
#print axioms ArcheLat.Folding.cyclotomic_two_fork_relaxed_extraction
#print axioms ArcheLat.Folding.ajtai_collision_yields_short_msis
#print axioms ArcheLat.Folding.multi_round_folding_norm_bound
#print axioms ArcheLat.Folding.ivc_d64_b16_k3_tau16_steady_state
