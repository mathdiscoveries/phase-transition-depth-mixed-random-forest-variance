/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Defs

/-!
# Removing all copies of the normalized root in the gap phase
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- The algebraic part of Theorem 1(2)(a), including the multiplicity-zero case. -/
theorem leadValue_factorization {A : ℝ} (ha : 1 < A) {H : ℝ[X]} (hH : H.eval 1 = 1)
    {m : ℕ} (hm : H.rootMultiplicity A = m) :
    ∃ Ht : ℝ[X], H = rootFactor A ^ m * Ht ∧ Ht.eval A = leadValue A H ∧
      leadValue A H ≠ 0 := by
  have ha' := sub_ne_zero.mpr ha.ne
  have hn : H ≠ 0 := by intro h; simp [h] at hH
  let Q := H /ₘ (X - C A) ^ m
  have he : leadValue A H = (1-A)^m * Q.eval A := by
    rw [leadValue, eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul, hm]
    have hfac : (m ! : ℝ) ≠ 0 := by positivity
    unfold Q
    field_simp
  refine ⟨C ((1-A)^m) * Q, ?_, by rw [he, eval_mul, eval_C], ?_⟩
  · rw [rootFactor, mul_pow, ← map_pow, inv_pow,
      mul_mul_mul_comm, ← map_mul, inv_mul_cancel₀ (pow_ne_zero m ha'), map_one, one_mul]
    unfold Q
    rw [← hm, pow_mul_divByMonic_rootMultiplicity_eq]
  · rw [he]
    apply mul_ne_zero (pow_ne_zero m ha')
    unfold Q
    rw [← hm]
    exact eval_divByMonic_pow_rootMultiplicity_ne_zero A hn

end SpectralPhaseTransitionGeneralizedHermiteLaw
