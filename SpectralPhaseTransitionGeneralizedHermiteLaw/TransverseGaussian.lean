/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Defs

/-!
# The transverse Gaussian integral by completing a square
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {r : ℕ}
open Real (exp)

/-- The transverse exponent with the sign used in the limiting integrand. -/
noncomputable def transverseExponent (x : Fin r → ℝ) :=
  ((∑ i, x i)^2 - ((r:ℝ)+1) * ∑ i, (x i)^2) / ((r:ℝ)+1)^2

theorem shifted_square (x : Fin r → ℝ) (t : ℝ) :
    -(((r:ℝ)+1)⁻¹) * t^2 + (∑ i, -(((r:ℝ)+1)⁻¹) * (x i + t)^2) =
      transverseExponent x + -1 * (t + (∑ i, x i) / ((r:ℝ)+1)) ^ 2 := by
  simp only [add_sq (x _) t,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul,transverseExponent]
  field_simp
  ring

theorem gaussian_translate {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Integrable (fun x : ℝ => exp (-b * (x+t)^2)) ∧
      (∫ x : ℝ, exp (-b * (x+t)^2)) = √(Real.pi / b) := by
  exact ⟨(measurePreserving_add_right volume t).integrable_comp_of_integrable (integrable_exp_neg_mul_sq hb),
    (integral_add_right_eq_self (fun x : ℝ => exp (-b * x^2)) t).trans (integral_gaussian b)⟩

theorem gaussian_vector {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Integrable (fun x : Fin r → ℝ => ∏ i, exp (-b * (x i+t)^2)) ∧
      (∫ x : Fin r → ℝ, ∏ i, exp (-b * (x i+t)^2)) = √(Real.pi / b)^r := by
  refine ⟨Integrable.fintype_prod (f:=fun _ : Fin r => fun x => exp (-b * (x+t)^2))
    (μ:=fun _ => volume) (fun _ => (gaussian_translate hb t).1),?_⟩
  rw [integral_fintype_prod_volume_eq_prod
    (fun _ : Fin r => fun x : ℝ => exp (-b * (x+t)^2))]
  simp only [(gaussian_translate hb t).2,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem transverse_integral (r : ℕ) :
    (∫ x : Fin r → ℝ, exp (transverseExponent x)) =
      √(Real.pi * ((r:ℝ)+1)) ^ (r+1) / √Real.pi := by
  let b := ((r:ℝ)+1)⁻¹
  have hb : 0 < b := by unfold b; positivity
  let F := fun (t : ℝ) (x : Fin r → ℝ) => exp (-b*t^2) * ∏ i, exp (-b*(x i+t)^2)
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hc : Continuous (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
    refine (integrable_prod_iff hc.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun t =>
      (gaussian_vector (r:=r) hb t).1.const_mul (exp (-b*t^2)),?_⟩
    have hn (t : ℝ) (x : Fin r → ℝ) : ‖Function.uncurry F (t,x)‖ = F t x :=
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
    simp_rw [hn,F,integral_const_mul, (gaussian_vector (r:=r) hb _).2]
    exact (integrable_exp_neg_mul_sq hb).mul_const _
  have he (t : ℝ) (x : Fin r → ℝ) :
      F t x = exp (transverseExponent x) * exp (-1 * (t + (∑ i, x i) / ((r:ℝ)+1))^2) := by
    unfold F b
    rw [← Real.exp_sum,← Real.exp_add,shifted_square,Real.exp_add]
  have h := integral_integral_swap (f:=F) hi
  have h1 (t : ℝ) : (∫ x : Fin r → ℝ, F t x) = exp (-b*t^2) * √(Real.pi / b)^r := by
    unfold F
    rw [integral_const_mul,(gaussian_vector hb t).2]
  have h2 (x : Fin r → ℝ) : (∫ t, F t x) = exp (transverseExponent x) * √Real.pi := by
    simp_rw [he]
    rw [integral_const_mul,(gaussian_translate zero_lt_one _).2,div_one]
  simp_rw [h1,h2] at h
  rw [integral_mul_const,integral_gaussian,integral_mul_const] at h
  rw [eq_div_iff (by positivity),← h, pow_succ']
  simp [b]

end SpectralPhaseTransitionGeneralizedHermiteLaw
