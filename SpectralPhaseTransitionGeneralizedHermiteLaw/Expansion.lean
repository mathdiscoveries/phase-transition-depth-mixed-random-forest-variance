/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Laguerre

/-!
# Laguerre coefficients of the generalized Hermite polynomials
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem hermite_expansion (r b m : ℕ) (hb : b ≤ 1) :
    genHermite (2*r+b) m =
      ∑ s ∈ Finset.range (r+1), C (lagCoeff r (m+b) s) * X ^ (2*s+b) := by
  have he : (2*r+b)%2 = b := by omega
  have hd : (2*r+b)/2 = r := by omega
  rw [genHermite,he,hd]
  apply Polynomial.funext
  intro x
  interval_cases b
  · simp only [ite_true,laguerre,eval_mul,eval_comp,eval_finsetSum,eval_pow,eval_X,eval_C,
      Finset.mul_sum,Nat.add_zero,lagCoeff]
    apply Finset.sum_congr rfl
    intro s _
    rw [mul_pow,pow_mul x 2 s]
    ring
  · simp only [one_ne_zero,ite_false,laguerre,eval_mul,eval_comp,eval_finsetSum,eval_pow,eval_X,
      eval_C,Finset.mul_sum,lagCoeff,Nat.cast_add,Nat.cast_one,
      show (m:ℝ)+1-1/2 = m+1/2 by ring]
    apply Finset.sum_congr rfl
    intro s _
    rw [mul_pow,pow_succ x (2*s),pow_mul x 2 s]
    ring

theorem hermite_monic (k m : ℕ) : (genHermite k m).Monic ∧ (genHermite k m).natDegree = k := by
  let b := k % 2
  let r := k / 2
  have hb : b ≤ 1 := by unfold b; omega
  have hk : k = 2*r+b := by unfold b r; omega
  have he := hermite_expansion r b m hb
  rw [← hk] at he
  have hd : (genHermite k m).natDegree ≤ k := by
    rw [he]
    apply natDegree_sum_le_of_forall_le
    intro s hs
    have := Finset.mem_range.mp hs
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    omega
  have hc : (genHermite k m).coeff k = 1 := by
    rw [he,finsetSum_coeff,Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr (Nat.lt_succ_self r))]
    · simp [lagCoeff_top,hk]
    intro s _ hs
    simp [show k ≠ 2*s+b by omega]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one k hd hc,le_antisymm hd ?_⟩
  exact le_of_not_gt fun h => one_ne_zero (hc.symm.trans (coeff_eq_zero_of_natDegree_lt h))

end SpectralPhaseTransitionGeneralizedHermiteLaw
