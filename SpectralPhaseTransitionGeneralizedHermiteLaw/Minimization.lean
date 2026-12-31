/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.PolynomialKernel
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Minimum

/-!
# Strict positivity and uniqueness of the finite-depth optimum
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- Lemma 4.1. For any split law on the open interval and normalized fixed polynomial,
the constrained variance at every depth is positive and has a unique minimizer. -/
theorem optimal_mixture_unique (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1) = 1) (D k : ℕ) (H : ℝ[X]) (hH : H.eval 1 = 1) :
    0 < depthVar d ν D k H ∧
      ∃ q : ℝ[X], IsMixMinimizer (forestVar d ν D) H k q ∧
        forestVar d ν D (H * q) = depthVar d ν D k H ∧
        ∀ p : ℝ[X], IsMixMinimizer (forestVar d ν D) H k p → p = q := by
  have h := ae_unit_of_prob hν
  have hn : H ≠ 0 := by intro he; simp [he] at hH
  let F := (kernelMap d ν D).comp (LinearMap.mulLeft ℝ H)
  have hi : Function.Injective F := fun p q hp =>
    mul_left_cancel₀ hn (kernelMap_injective d h D hp)
  exact polynomial_minimum (Q := forestVar d ν D) (H := H) hi
    (fun p => forestVar_eq_sq h D (H*p)) k

end SpectralPhaseTransitionGeneralizedHermiteLaw
