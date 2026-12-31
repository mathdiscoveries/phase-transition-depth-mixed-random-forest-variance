/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.CompactOscillation
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Oscillation in the logarithm of the odds
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


local notation "E" => Lp ℂ 2 unitMeasure
local notation "Op" => (E →L[ℂ] E)
open Bornology FourierTransform

/-- Unimodular part of one child multiplier. -/
noncomputable def lengthWave (t x : ℝ) : ℂ :=
  Complex.exp ((t:ℂ) * Real.log x * Complex.I)

theorem lengthWave_norm (t x : ℝ) : ‖lengthWave t x‖ = 1 := by
  simp [lengthWave,Complex.norm_exp]

theorem length_multiplier {f : ℝ → ℝ} (hf : Measurable f) :
    ∃ M : ℝ → Op, (∀ t, ‖M t‖ ≤ 1) ∧ ∀ t (h : E),
      M t h =ᵐ[unitMeasure] fun x => lengthWave t (f x) * h x := by
  choose M hm he using fun t => multiplier_exists (fun x => lengthWave t (f x))
    (by unfold lengthWave; fun_prop) (fun _ => (lengthWave_norm ..).le)
  exact ⟨M,hm,he⟩

/-- The sigmoid substitution puts the phase between opposite branches into Fourier form. -/
theorem logit_decay (f : ℝ → ℂ) :
    Tendsto (fun t => ∫ x, lengthWave (-t) x * lengthWave t (1-x) * f x ∂unitMeasure)
      (cobounded ℝ) (𝓝 0) := by
  let u := Real.sigmoid
  let j := fun x => u x * (1 - u x)
  let g := fun x => |j x| • f (u x)
  have ha := Real.zero_at_infty_fourier g
  rw [← Metric.cobounded_eq_cocompact] at ha
  refine (ha.comp (tendsto_mul_right_cobounded
    (show (2 * Real.pi)⁻¹ ≠ 0 by positivity))).congr' ?_
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [Function.comp_apply,Real.fourier_real_eq_integral_exp_smul,unitMeasure,
    ← Real.range_sigmoid,← Set.image_univ,integral_image_eq_integral_abs_deriv_smul
      (f := u) (f' := j) MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_sigmoid x).hasDerivWithinAt)
      Real.sigmoid_strictMono.injective.injOn,setIntegral_univ]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have he : Real.log (1-u x) = Real.log (u x) + -x := by
    rw [show 1-u x = u x * Real.exp (-x) by
      rw [show u = Real.sigmoid from rfl,Real.sigmoid_mul_rexp_neg,Real.sigmoid_neg],
      Real.log_mul (Real.sigmoid_pos x).ne' (Real.exp_pos _).ne',Real.log_exp]
  dsimp only [g,lengthWave]
  rw [he,← Complex.exp_add, Complex.real_smul,Complex.real_smul,smul_eq_mul]
  have h : -2 * Real.pi * x * (t * (2 * Real.pi)⁻¹) = -x*t := by
    field_simp
  rw [h]
  push_cast
  ring_nf

theorem logit_weak {M N : ℝ → Op}
    (hm : ∀ t (h : E), M t h =ᵐ[unitMeasure] fun x => lengthWave t x * h x)
    (hn : ∀ t (h : E), N t h =ᵐ[unitMeasure] fun x => lengthWave t (1-x) * h x)
    (g h : E) :
    Tendsto (fun t => inner ℂ g ((M (-t) * N t) h)) (cobounded ℝ) (𝓝 0) := by
  refine (logit_decay (fun x => inner ℂ (g x) (h x))).congr' ?_
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [L2.inner_def,mul_apply_eq_comp]
  apply integral_congr_ae
  filter_upwards [hm (-t) (N t h),hn t h] with x hx hy
  rw [hx,hy, RCLike.inner_apply,RCLike.inner_apply]
  ring


end SpectralPhaseTransitionGeneralizedHermiteLaw
