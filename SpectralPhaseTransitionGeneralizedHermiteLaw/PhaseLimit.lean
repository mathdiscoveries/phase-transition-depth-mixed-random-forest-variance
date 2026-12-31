/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Transverse
public import SpectralPhaseTransitionGeneralizedHermiteLaw.TransverseGaussian

/-!
# Gaussian limit of the powers of the transverse symbol
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {r : ℕ}

theorem inv_sqrt_limit : Tendsto (fun D : ℕ => (√D)⁻¹) atTop (𝓝 (0:ℝ)) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

theorem scale_vector_limit (x : Fin r → ℝ) :
    Tendsto (fun D : ℕ => (√D)⁻¹ • x) atTop (𝓝 0) := by
  simpa using inv_sqrt_limit.smul_const x

theorem scaled_sine (x : ℝ) :
    Tendsto (fun D : ℕ => √D * Real.sin ((√D)⁻¹ * x)) atTop (𝓝 x) := by
  have hs : Tendsto (fun D : ℕ => Real.sinc ((√D)⁻¹ * x) * x) atTop (𝓝 x) := by
    simpa using ((Real.continuous_sinc.tendsto _).comp (inv_sqrt_limit.mul_const x)).mul_const x
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with D hD
  by_cases hn : x = 0
  · simp [hn]
  rw [Real.sinc_of_ne_zero (mul_ne_zero (by positivity) hn)]
  field_simp

theorem scaled_cosine (x : ℝ) :
    Tendsto (fun D : ℕ => (D:ℝ) * (1-Real.cos ((√D)⁻¹*x))) atTop (𝓝 (x^2/2)) := by
  have h := ((scaled_sine (x/2)).pow 2).const_mul 2
  rw [show 2 * (x/2)^2 = x^2/2 by ring] at h
  refine h.congr' (Eventually.of_forall fun D => ?_)
  dsimp only
  rw [mul_pow,Real.sq_sqrt (by positivity),
    show (√D)⁻¹*x = 2*((√D)⁻¹*(x/2)) by ring, Real.cos_two_mul_eq_one_sub]
  ring

theorem scaled_loss (x : Fin r → ℝ) :
    Tendsto (fun D : ℕ => (D:ℝ) * phaseLoss ((√D)⁻¹ • x)) atTop
      (𝓝 ((∑ i, (x i)^2) / 2)) := by
  simp only [phaseLoss,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,Finset.sum_div]
  exact tendsto_finsetSum _ fun i _ => scaled_cosine (x i)

theorem exponent_limit (x : Fin r → ℝ) :
    Tendsto (fun D : ℕ => (D:ℝ) * (‖transverse ((√D)⁻¹ • x)‖^2 - 1)) atTop
      (𝓝 (transverseExponent x)) := by
  have hl : Tendsto (fun D : ℕ => phaseLoss ((√D)⁻¹ • x)) atTop (𝓝 0) := by
    have hc : Continuous (phaseLoss (r:=r)) := by unfold phaseLoss; fun_prop
    simpa [Function.comp_def,phaseLoss] using (hc.tendsto _).comp (scale_vector_limit x)
  have hs : Tendsto (fun D : ℕ => √D * ∑ i, Real.sin ((√D)⁻¹ * x i)) atTop
      (𝓝 (∑ i, x i)) := by
    simp only [Finset.mul_sum]
    exact tendsto_finsetSum _ fun i _ => scaled_sine (x i)
  have ht := ((hs.pow 2).sub ((hl.const_sub (2*((r:ℝ)+1))).mul (scaled_loss x))).div_const
    (((r:ℝ)+1)^2)
  rw [sub_zero,show 2*((r:ℝ)+1)*((∑ i, (x i)^2)/2) = ((r:ℝ)+1)*∑ i, (x i)^2 by ring] at ht
  refine ht.congr' (Eventually.of_forall fun D => ?_)
  dsimp only
  rw [transverse_square,mul_pow,Real.sq_sqrt (by positivity)]
  simp only [Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem transverse_limit (x : Fin r → ℝ) :
    Tendsto (fun D : ℕ => (‖transverse ((√D)⁻¹ • x)‖^2)^D) atTop
      (𝓝 (Real.exp (transverseExponent x))) := by
  simpa using Real.tendsto_one_add_pow_exp_of_tendsto
    (g:=fun D => ‖transverse ((√D)⁻¹ • x)‖^2 - 1) (exponent_limit x)

end SpectralPhaseTransitionGeneralizedHermiteLaw
