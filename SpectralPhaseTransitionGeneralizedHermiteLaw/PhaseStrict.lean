/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.MassFree

/-!
# Strict loss of mass at nonzero frequencies under positive absolutely continuous mass
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


/-- A level set of the logarithmic character is countable at nonzero frequency. -/
theorem countable_child_phase {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    {v : ℝ | 0 < v ∧ childPhase t v = (√v : ℂ) * z}.Countable := by
  refine (((Set.countable_singleton z).preimage_cexp).image
    (fun x : ℂ => Real.exp (x.im / t))).mono ?_
  rintro v ⟨hv,he⟩
  have hv' : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  refine ⟨(Real.log v:ℂ) * (Complex.I * t),?_,?_⟩
  · change Complex.exp _ = z
    rw [Complex.ofReal_log hv.le,← Complex.cpow_def_of_ne_zero hv']
    have hh := half_power hv
    rw [Complex.ofReal_zero,mul_zero,add_zero] at hh
    rw [childPhase,Complex.cpow_add _ _ hv',← mul_assoc,hh] at he
    exact mul_left_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr hv).ne' : (√v:ℂ) ≠ 0) he
  simp [Complex.mul_im,mul_div_cancel_right₀ _ ht,Real.exp_log hv]

theorem acMass_not_countable {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hf : 0 < acMass ν) {s : Set ℝ} (hs : s.Countable) (ha : ∀ᵐ v ∂ν, v ∈ s) : False := by
  let μ := volume.withDensity (ν.rnDeriv volume)
  have hμ : μ Set.univ ≠ 0 := by
    rw [show μ = _ from rfl,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hf.ne'
  have hz : μ s = 0 := withDensity_absolutelyContinuous volume _ (hs.measure_zero volume)
  have hu : ∀ᵐ v ∂μ, v ∈ s := ha.filter_mono (ae_mono (ν.withDensity_rnDeriv_le volume))
  apply hμ
  rw [← Set.union_compl_self s,measure_union (disjoint_compl_right) hs.measurableSet.compl,
    hz,zero_add]
  exact ae_iff.mp hu

theorem childPhase_rigid {t v : ℝ} (hv : 0 < v) {w : ℂ} (hw : ‖w‖ = 1)
    (h : (w * childPhase t v).re = √v) :
    childPhase t v = (√v:ℂ) * w⁻¹ := by
  have hn : ‖w * childPhase t v‖ = √v := by rw [norm_mul,hw,one_mul,childPhase_norm t hv]
  have hi : (w * childPhase t v).im = 0 := Complex.abs_re_eq_norm.mp
    (by rw [h,hn,abs_of_nonneg (Real.sqrt_nonneg _)])
  have he : w * childPhase t v = (√v:ℂ) := Complex.ext h hi
  rw [← he,mul_comm w,mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)),mul_one]



theorem childPhase_integrable {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) :
    Integrable (fun v => childPhase t v + childPhase t (1-v)) ν := by
  refine ((integrable_sqrt_left hν).add (integrable_sqrt_right hν)).mono'
    (by unfold childPhase; apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [hν] with v hv
  exact (norm_add_le ..).trans_eq (by rw [childPhase_norm t hv.1,childPhase_norm t (sub_pos.mpr hv.2),Pi.add_apply])

theorem massFactor_strict {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (hf : 0 < acMass ν)
    {t : ℝ} (ht : t ≠ 0) : ‖massFactor ν t‖ < growthFactor ν := by
  by_contra! hn
  have hp := zero_lt_one.trans ((one_lt_growthFactor hν).trans_le hn)
  let w := (‖massFactor ν t‖:ℂ) / massFactor ν t
  have hw : ‖w‖ = 1 := by
    rw [show w = _ from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,div_self hp.ne']
  have he : w * massFactor ν t = (‖massFactor ν t‖:ℂ) := div_mul_cancel₀ _ (norm_pos_iff.mp hp)
  let F := fun v => (w * (childPhase t v + childPhase t (1-v))).re
  let G := fun v : ℝ => √v + √(1-v)
  have hi := (childPhase_integrable hν t).const_mul w
  have hj : Integrable G ν := (integrable_sqrt_left hν).add (integrable_sqrt_right hν)
  have hm (v : ℝ) (hv : 0 < v) : (w * childPhase t v).re ≤ √v :=
    (Complex.re_le_norm _).trans_eq (by rw [norm_mul,hw,one_mul,childPhase_norm t hv])
  have hl : F ≤ᵐ[ν] G := by
    filter_upwards [hν] with v hv
    unfold F G
    rw [mul_add,Complex.add_re]
    exact add_le_add (hm _ hv.1) (hm _ (sub_pos.mpr hv.2))
  have hEq : (∫ v, F v ∂ν) = ‖massFactor ν t‖ := by
    unfold F
    change (∫ v, RCLike.re (w * (childPhase t v + childPhase t (1-v))) ∂ν) = _
    rw [integral_re hi,integral_const_mul,← massFactor,he]
    rfl
  have hae : F =ᵐ[ν] G := (integral_eq_iff_of_ae_le hi.re hj hl).mp
    (le_antisymm (integral_mono_ae hi.re hj hl) (hEq.symm ▸ hn))
  apply acMass_not_countable hf (countable_child_phase ht w⁻¹)
  filter_upwards [hν,hae] with v hv heq
  refine ⟨hv.1, childPhase_rigid hv.1 hw ?_⟩
  unfold F G at heq
  rw [mul_add,Complex.add_re] at heq
  exact le_antisymm (hm v hv.1) (by linarith [hm (1-v) (sub_pos.mpr hv.2)])


end SpectralPhaseTransitionGeneralizedHermiteLaw
