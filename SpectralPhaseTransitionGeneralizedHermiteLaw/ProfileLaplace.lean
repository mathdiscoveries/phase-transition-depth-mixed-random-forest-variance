/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.ProfileIntegral

/-!
# The transverse Gaussian factor for scattering
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

local notation "Strip" => Lp ℂ 2 stripMeasure
local notation "π" => Real.pi
variable {r : ℕ} {v : ℝ → Strip}

theorem phaseMean_factor (t : ℝ) (x : Fin r → ℝ) :
    phaseMean (t,x) = Complex.exp (t * Complex.I) * transverse x := by
  rw [phaseMean,Fin.sum_univ_succ,transverse,← mul_div_assoc,mul_add,mul_one,Finset.mul_sum]
  simp only [wave_pow,pow_one,angles,Fin.cons_zero,Fin.cons_succ,Nat.cast_add,Nat.cast_one]
  simp [add_mul,Complex.exp_add]

theorem phaseMean_norm (t : ℝ) (x : Fin r → ℝ) :
    ‖phaseMean (t,x)‖ = ‖transverse x‖ := by
  rw [phaseMean_factor,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

/-- Integration in the common phase at fixed transverse displacement. -/
noncomputable def profileAverage (v : ℝ → Strip) (R : ℝ) (P : ℝ[X]) (x : Fin r → ℝ) : ℝ :=
  ∫ t in (-π)..π, profileAmplitude v R P (t,x)

theorem profileAverage_continuous (hv : Continuous v) (R : ℝ) (P : ℝ[X]) :
    Continuous (profileAverage (r:=r) v R P) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun (x : Fin r → ℝ) t => profileAmplitude v R P (t,x))
    ((profileAmplitude_continuous hv R P).comp continuous_swap) _ _

theorem profileAverage_zero (R : ℝ) (P : ℝ[X]) :
    profileAverage v R P (0 : Fin r → ℝ) =
      (2*π)⁻¹ ^ r * circleForm R (fun θ => ‖v θ‖^(2*(r+1))) P := by
  rw [profileAverage,circleForm,← mul_assoc,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  have he (i : Fin (r+1)) : angles (x,(0 : Fin r → ℝ)) i = x := by
    cases i using Fin.cases <;> simp [angles]
  simp only [profileAmplitude,he,phaseMean_factor,transverse_zero,mul_one,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,profileWeight,mul_pow,pow_mul]
  rw [pow_succ ((2*π)⁻¹) r]
  ring

theorem profile_integral_box (hv : Continuous v) (R : ℝ) (P : ℝ[X]) (D : ℕ) :
    profileIntegral r v R P D =
      ∫ x in phaseBox r, profileAverage v R P x * (‖transverse x‖^2)^D := by
  have hc : Continuous fun p : ℝ × (Fin r → ℝ) =>
      profileAmplitude v R P p * (‖phaseMean p‖^2)^D :=
    (profileAmplitude_continuous hv R P).mul ((phaseMean_continuous.norm.pow 2).pow D)
  have hi := torus_integrable hc
  have : IsFiniteMeasure angleMeasure := by unfold angleMeasure; infer_instance
  rw [torus_prod] at hi
  rw [profileIntegral,torus_prod,integral_prod_symm _ hi]
  unfold angleMeasure
  rw [← Measure.restrict_pi_pi (fun _ : Fin r => (volume : Measure ℝ))
    (fun _ => Set.Ioc (-π) π)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [phaseMean_norm,profileAverage,intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos] : -π ≤ π),integral_mul_const]

theorem profile_laplace (r : ℕ) (hv : Continuous v) (R : ℝ) (P : ℝ[X]) :
    Tendsto (fun D : ℕ => (√D)^r * profileIntegral r v R P D) atTop
      (𝓝 (dimConst (r+1) * circleForm R (fun θ => ‖v θ‖^(2*(r+1))) P)) := by
  have ht := laplace_box (r:=r) _ (profileAverage_continuous hv R P)
  rw [profileAverage_zero,mul_right_comm,← dimConst_succ] at ht
  simp_rw [profile_integral_box hv]
  exact ht

end SpectralPhaseTransitionGeneralizedHermiteLaw
