/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.AtomForm

/-!
# Three-term recurrence for powers of the Poisson kernel
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

open Real (pi)

noncomputable section

/-- Reciprocal denominator of the circle weight. -/
def circleDensity (n : ℕ) (x : ℝ) := ((3 - 2*√2*Real.cos x)^n)⁻¹

theorem continuous_circleDensity (n : ℕ) : Continuous (circleDensity n) :=
  Continuous.inv₀ (by fun_prop) fun x => (pow_pos (atom_denom_pos x) n).ne'

/-- The recurrence is the integral of an exact derivative over a whole period. -/
theorem circle_primitive (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (2*√2*Real.sin y)/(3-2*√2*Real.cos y)^(n+1))
      ((n+1:ℝ)*circleDensity (n+2) x - 3*(2*(n:ℝ)+1)*circleDensity (n+1) x +
        (n:ℝ)*circleDensity n x) x := by
  let b := 2 * √2
  let u := 3-b*Real.cos x
  have hu : 0 < u := atom_denom_pos x
  have hd : HasDerivAt (fun y => 3-b*Real.cos y) (b*Real.sin x) x := by
    convert ((Real.hasDerivAt_cos x).const_mul b).const_sub 3 using 1
    ring
  have h := ((Real.hasDerivAt_sin x).const_mul b).div (hd.pow (n+1)) (pow_ne_zero _ hu.ne')
  have he : (b*Real.sin x)^2 = -1+6*u-u^2 := by
    unfold u b
    have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sin_sq_add_cos_sq x, congrArg (fun t => t * Real.sin x ^ 2) h2,
      congrArg (fun t => t * Real.cos x ^ 2) h2]
  convert h using 1
  change (n+1:ℝ)*(u^(n+2))⁻¹ - 3*(2*(n:ℝ)+1)*(u^(n+1))⁻¹ + (n:ℝ)*(u^n)⁻¹ =
    (b*Real.cos x*u^(n+1) - b*Real.sin x * (↑(n+1) * u^(n+1-1) * (b*Real.sin x))) /
      (u^(n+1))^2
  have hcos : b*Real.cos x = 3-u := by unfold u; ring
  rw [hcos, Nat.add_sub_cancel, Nat.cast_succ,
    show b*Real.sin x*((n+1:ℝ)*u^n*(b*Real.sin x)) = (n+1:ℝ)*u^n*(b*Real.sin x)^2 by ring, he,
    pow_succ u (n+1), pow_succ u n]
  field_simp
  ring

theorem atomForm_plain (n : ℕ) :
    atomForm n 1 = (2*pi)⁻¹ * ∫ θ in (-pi)..pi, circleDensity n θ := by
  simp [atomForm_eq,circleDensity]

theorem circle_recurrence (n : ℕ) :
    (n+1:ℝ) * atomForm (n+2) 1 = 3*(2*(n:ℝ)+1)*atomForm (n+1) 1 - (n:ℝ)*atomForm n 1 := by
  have h₁ := continuous_const (y := (n+1:ℝ)) |>.mul (continuous_circleDensity (n+2))
  have h₂ := continuous_const (y := 3*(2*(n:ℝ)+1)) |>.mul (continuous_circleDensity (n+1))
  have h₃ := continuous_const (y := (n:ℝ)) |>.mul (continuous_circleDensity n)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -pi) (b := pi)
    (fun x _ => circle_primitive n x) (((h₁.sub h₂).add h₃).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub] at he
  all_goals try exact (h₁.sub h₂).intervalIntegrable _ _
  all_goals try exact h₁.intervalIntegrable _ _
  all_goals try exact h₂.intervalIntegrable _ _
  all_goals try exact h₃.intervalIntegrable _ _
  simp only [Real.sin_neg, Real.sin_pi, neg_zero, mul_zero, zero_div, sub_self,
    intervalIntegral.integral_const_mul] at he
  simp_rw [atomForm_plain]
  linear_combination (2*pi)⁻¹ * he

end

end SpectralPhaseTransitionGeneralizedHermiteLaw
