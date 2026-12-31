/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.LogCharacteristic

/-!
# Quadratic loss for the characteristic function near zero
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem logLength_probability (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) :
    IsProbabilityMeasure (logLengthLaw ν) := by
  have := isProbabilityMeasure_tiltedLaw hν
  unfold logLengthLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem logLength_loss (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun t : ℝ => (‖charFun (logLengthLaw ν) t‖ ^ 2 - 1) / t^2)
      (𝓝[≠] 0) (𝓝 (-varLog ν)) := by
  have := logLength_probability hν
  have h := (logLength_taylor hν).tendsto_inv_smul_nhds_zero
  have hr : Tendsto (fun t : ℝ => ((charFun (logLengthLaw ν) t).re - 1) / t^2)
      (𝓝[≠] 0) (𝓝 (-(varLog ν + meanLog ν ^ 2) / 2)) := by
    have ht := ((Complex.continuous_re.tendsto _).comp h).add_const
      (-(varLog ν + meanLog ν ^ 2) / 2)
    rw [Complex.zero_re,zero_add] at ht
    refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    simp only [Function.comp_apply,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.sub_re,Complex.one_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.div_ofNat_re,← Complex.ofReal_pow,zero_mul,mul_zero,sub_zero,add_zero]
    field_simp
    ring
  have hi : Tendsto (fun t : ℝ => (charFun (logLengthLaw ν) t).im / t)
      (𝓝[≠] 0) (𝓝 (-meanLog ν)) := by
    have ht := (tendsto_id.mul ((Complex.continuous_im.tendsto _).comp h)).add_const (-meanLog ν)
    rw [zero_mul,zero_add] at ht
    refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    simp only [Function.comp_apply,id_eq,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.sub_im,Complex.one_im,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.div_ofNat_im,← Complex.ofReal_pow,zero_mul,mul_zero,zero_sub,sub_zero,
      add_zero,mul_one,zero_div]
    field_simp
    ring
  have hc : Tendsto (fun t : ℝ => (charFun (logLengthLaw ν) t).re) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Function.comp_def] using ((Complex.continuous_re.comp (smooth_logLength hν 1).1.continuous).tendsto
      (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  have hu := (hr.mul (hc.add_const 1)).add (hi.pow 2)
  rw [show -(varLog ν + meanLog ν ^ 2) / 2 * (1+1) + (-meanLog ν)^2 = -varLog ν by ring] at hu
  refine hu.congr' (Eventually.of_forall fun t => ?_)
  dsimp
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

theorem logLength_bound (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (hne : ν ≠ Measure.dirac (1/2)) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖charFun (logLengthLaw ν) t‖ ^ 2 ≤ 1 - varLog ν / 2 * t^2 := by
  have := logLength_probability hν
  have hl := (logLength_loss hν).eventually (gt_mem_nhds
    (show -varLog ν < -(varLog ν / 2) by linarith [varLog_pos hν hne]))
  rw [eventually_nhdsWithin_iff] at hl
  filter_upwards [hl] with t ht
  by_cases h : t = 0
  · simp [h]
  have he := (div_lt_iff₀ (sq_pos_of_ne_zero h)).mp (ht h)
  linarith


end SpectralPhaseTransitionGeneralizedHermiteLaw
