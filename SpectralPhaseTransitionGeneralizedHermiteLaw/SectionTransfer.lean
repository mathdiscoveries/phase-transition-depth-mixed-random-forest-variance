/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Vertical
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Supersolution

/-!
# Transfer of vertical bounds through a random split
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {ν : Measure ℝ} [IsFiniteMeasure ν]
  {g : Lp ℂ 2 stripMeasure} {h : Lp ℂ 2 unitMeasure}

theorem vertical_branch (g : Lp ℂ 2 stripMeasure) (u : ℝ) {l : ℝ} (hl : 0 < l) :
    (∫⁻ s, ‖(((√l)⁻¹ : ℝ) : ℂ) * g (u, s + Real.log l)‖ₑ ^ 2) =
      ENNReal.ofReal (√l)⁻¹ ^ 2 * verticalSq g u := by
  simp_rw [enorm_mul,mul_pow,← ofReal_norm (((√l)⁻¹ : ℝ) : ℂ),Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ (√l)⁻¹ by positivity)]
  rw [lintegral_const_mul' _ _ (by finiteness)]
  exact congrArg _ (lintegral_add_right_eq_self (fun s => ‖g (u,s)‖ₑ ^ 2) (Real.log l))

theorem SectionBound.branch (hd : SectionBound g h)
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᵐ x ∂unitMeasure, ∀ᵐ v ∂ν, 0 ≤ (branchValue 0 h x v).re ∧
      (∫⁻ s, ‖stripValue g (x,s) v‖ₑ ^ 2) ≤ ENNReal.ofReal (branchValue 0 h x v).re ^ 2 := by
  have hm := Complex.continuous_re.measurable.comp (Lp.stronglyMeasurable h).measurable
  have ht := valid_branches hν ((measurableSet_le measurable_const hm).inter
    (measurableSet_le (measurable_verticalSq g) (hm.ennreal_ofReal.pow_const 2))) hd
  filter_upwards [ht] with x hx
  filter_upwards [hx,hν] with v hv hv'
  rw [weightStep_re h x hv']
  rcases lt_trichotomy x v with h|h|h
  · obtain ⟨hn,he⟩ := hv.1 h
    simp only [weightStep,stripValue,h,h.not_gt,ite_true,ite_false,add_zero]
    rw [vertical_branch _ _ hv'.1,ENNReal.ofReal_mul (by positivity),mul_pow]
    exact ⟨mul_nonneg (by positivity) hn,mul_le_mul_right he _⟩
  · simp [weightStep,stripValue,h]
  · obtain ⟨hn,he⟩ := hv.2 h
    simp only [weightStep,stripValue,h,h.not_gt,ite_true,ite_false,zero_add]
    rw [vertical_branch _ _ (sub_pos.mpr hv'.2),ENNReal.ofReal_mul (by positivity),mul_pow]
    exact ⟨mul_nonneg (by positivity) hn,mul_le_mul_right he _⟩

theorem SectionBound.step (hd : SectionBound g h)
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) :
    SectionBound (stripOp ν g) (transferOp 0 ν h) := by
  obtain ⟨hi,he⟩ := transferOp_spec (ae_iff.mp hν) 0 h
  have hs := (stripOp_spec (ae_iff.mp hν) g).2
  unfold stripMeasure at hs
  filter_upwards [hd.branch hν,hi,he,Measure.ae_ae_of_ae_prod hs,vertical_finite (stripOp ν g)]
    with x hx hi he hs hf
  have hn := hx.mono fun v hv => hv.1
  rw [he,← show (∫ v, (branchValue 0 h x v).re ∂ν) = (∫ v, branchValue 0 h x v ∂ν).re
    from integral_re hi]
  refine ⟨integral_nonneg_of_ae hn,section_average _ hf
    (F:=fun s v => stripValue g (x,s) v) ?_ hs hi.re hn (hx.mono fun _ hv => hv.2)⟩
  have hg := (Lp.stronglyMeasurable g).measurable
  unfold Function.uncurry stripValue
  exact (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (by fun_prop) measurable_const).add
    (Measurable.ite (measurableSet_lt measurable_snd measurable_const) (by fun_prop) measurable_const)

end SpectralPhaseTransitionGeneralizedHermiteLaw
