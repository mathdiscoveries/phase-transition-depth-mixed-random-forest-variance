/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.AtomIntegral
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Transverse

/-!
# Integration of the common phase in the pure-atom formula
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

open Real (pi)
variable {r : ℕ}

theorem atomPoint_factor (t : ℝ) (x : Fin r → ℝ) :
    atomPoint (t,x) = circleMap 0 √2 t * transverse x := by
  rw [atomPoint,Fin.sum_univ_succ,transverse,← mul_div_assoc,mul_add,mul_one,Finset.mul_sum]
  simp only [axisPoint,angles,Fin.cons_zero,Fin.cons_succ,Nat.cast_add,Nat.cast_one]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [circleMap,add_mul,Complex.exp_add,mul_assoc]

theorem atomPoint_norm (t : ℝ) (x : Fin r → ℝ) :
    ‖atomPoint (t,x)‖ ^ 2 = 2 * ‖transverse x‖^2 := by
  rw [atomPoint_factor,norm_mul,mul_pow]
  simp [circleMap]

/-- Continuous part of the integrand, independent of the base depth. -/
noncomputable def atomAmplitude (P : ℝ[X]) (p : ℝ × (Fin r → ℝ)) : ℝ :=
  (∏ i, atomDensity (angles p i)) * ‖aeval (atomPoint p) P‖ ^ 2

theorem atomAmplitude_continuous (P : ℝ[X]) : Continuous (atomAmplitude (r:=r) P) :=
  (continuous_finsetProd _ fun i _ => atomDensity_continuous.comp (angles_continuous i)).mul
    ((P.differentiable_aeval.continuous.comp atomPoint_continuous).norm.pow 2)

/-- Average at fixed relative angles, with the normalization in atomDensity. -/
noncomputable def angleAverage (P : ℝ[X]) (x : Fin r → ℝ) : ℝ :=
  ∫ t in (-pi)..pi, atomAmplitude P (t,x)

theorem angleAverage_continuous (P : ℝ[X]) : Continuous (angleAverage (r:=r) P) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun (x : Fin r → ℝ) t => atomAmplitude P (t,x))
    ((atomAmplitude_continuous P).comp continuous_swap) _ _

theorem angleAverage_zero (P : ℝ[X]) :
    angleAverage P (0 : Fin r → ℝ) = (2*pi)⁻¹ ^ r * atomForm (r+1) P := by
  rw [angleAverage,atomForm_eq,← mul_assoc,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  have he (i : Fin (r+1)) : angles (x,(0 : Fin r → ℝ)) i = x := by
    cases i using Fin.cases <;> simp [angles]
  simp only [atomAmplitude,he,atomPoint_factor,transverse_zero,mul_one,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,atomDensity,mul_pow]
  rw [← inv_pow (3 - 2 * √2 * Real.cos x) (r+1),pow_succ ((2*pi)⁻¹) r]
  ring

theorem atom_integral_box {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (P : ℝ[X]) (D : ℕ) :
    forestVar (r+1) (Measure.dirac a) D P / 2^D =
      ∫ x in phaseBox r, angleAverage P x * (‖transverse x‖^2)^D := by
  have hc : Continuous fun p : ℝ × (Fin r → ℝ) =>
      atomAmplitude P p * (‖atomPoint p‖^2)^D :=
    (atomAmplitude_continuous P).mul ((atomPoint_continuous.norm.pow 2).pow D)
  have hi := torus_integrable hc
  have : IsFiniteMeasure angleMeasure := by unfold angleMeasure; infer_instance
  rw [torus_prod] at hi
  rw [atom_integral ha,torus_prod]
  change (∫ p, atomAmplitude P p * (‖atomPoint p‖ ^ 2)^D
    ∂angleMeasure.prod (Measure.pi fun _ : Fin r => angleMeasure)) / 2^D = _
  rw [integral_prod_symm _ hi,← integral_div]
  unfold angleMeasure
  rw [← Measure.restrict_pi_pi (fun _ : Fin r => (volume : Measure ℝ))
    (fun _ => Set.Ioc (-pi) pi)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [atomPoint_norm,angleAverage,intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos] : -pi ≤ pi),integral_mul_const,mul_pow]
  field_simp

end SpectralPhaseTransitionGeneralizedHermiteLaw
