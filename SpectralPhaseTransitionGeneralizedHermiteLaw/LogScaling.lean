/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.LogCharacteristic
public import SpectralPhaseTransitionGeneralizedHermiteLaw.PhaseLimit
public import SpectralPhaseTransitionGeneralizedHermiteLaw.CovarianceForm

/-!
# Gaussian scaling for the tilted log-length characteristic function
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem scale_remainder {f : ℝ → ℂ} (hf : f =o[𝓝 0] fun x => x^2)
    (hz : f 0 = 0) (x : ℝ) :
    Tendsto (fun D : ℕ => (D:ℝ) • f ((√D)⁻¹*x)) atTop (𝓝 0) := by
  by_cases hx : x = 0
  · simp [hx,hz]
  have ht : Tendsto (fun D : ℕ => (√D)⁻¹*x) atTop (𝓝 0) := by
    simpa using inv_sqrt_limit.mul_const x
  have h := (hf.tendsto_inv_smul_nhds_zero.comp ht).const_smul (x^2)
  rw [smul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with D hD
  dsimp only [Function.comp_apply]
  rw [smul_smul,mul_pow,inv_pow,Real.sq_sqrt (by positivity)]
  congr 1
  field_simp

theorem logLength_scaled (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (x : ℝ) :
    Tendsto (fun D : ℕ => (D:ℝ) *
      ((charFun (logLengthLaw ν) ((√D)⁻¹*x)).re - 1)) atTop
        (𝓝 (-(varLog ν + meanLog ν ^ 2) * x^2 / 2)) ∧
    Tendsto (fun D : ℕ => √D * (charFun (logLengthLaw ν) ((√D)⁻¹*x)).im) atTop
      (𝓝 (-meanLog ν * x)) := by
  have := isProbabilityMeasure_tiltedLaw hν
  have : IsProbabilityMeasure (logLengthLaw ν) := by
    unfold logLengthLaw
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have h := scale_remainder (logLength_taylor hν) (by simp) x
  constructor
  · have hr := (Complex.continuous_re.tendsto _).comp h
    have ht := hr.add_const (-(varLog ν + meanLog ν ^ 2) * x^2 / 2)
    rw [Complex.zero_re,zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with D hD
    simp only [Function.comp_apply,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.sub_re,Complex.one_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.div_ofNat_re,← Complex.ofReal_pow,zero_mul,mul_zero,sub_zero,add_zero,
      mul_pow,inv_pow,Real.sq_sqrt (by positivity : 0 ≤ (D:ℝ))]
    field_simp
    ring
  · have hi := (Complex.continuous_im.tendsto _).comp h
    have ht := (inv_sqrt_limit.mul hi).add_const (-meanLog ν * x)
    rw [zero_mul,zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with D hD
    have he : (√D)⁻¹ * D = √D := by field_simp; rw [Real.sq_sqrt (by positivity)]
    simp only [Function.comp_apply,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.sub_im,Complex.one_im,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.div_ofNat_im,← Complex.ofReal_pow,zero_mul,mul_zero,zero_sub,sub_zero,
      add_zero,mul_one,zero_div,← mul_assoc,he]
    field_simp
    ring



variable {d : ℕ} [NeZero d]

/-- Normalized leading multiplier for a uniformly chosen split axis. -/
noncomputable def logSymbol (ν : Measure ℝ) (x : Fin d → ℝ) : ℂ :=
  ((d:ℝ)⁻¹:ℝ) • ∑ i, charFun (logLengthLaw ν) (x i)

theorem symbol_parts (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (x : Fin d → ℝ) :
    Tendsto (fun D : ℕ => (D:ℝ) * ((logSymbol ν ((√D)⁻¹ • x)).re - 1)) atTop
      (𝓝 (-(varLog ν + meanLog ν ^ 2) / d * (∑ i, x i ^ 2) / 2)) ∧
    Tendsto (fun D : ℕ => √D * (logSymbol ν ((√D)⁻¹ • x)).im) atTop
      (𝓝 (-meanLog ν / d * ∑ i, x i)) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  constructor
  · have h := (tendsto_finsetSum Finset.univ fun i _ =>
      (logLength_scaled hν (x i)).1).div_const (d:ℝ)
    convert h using 2
    · rename_i D
      simp only [logSymbol,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero,Complex.re_sum,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,
        Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,mul_one]
      field_simp
    · rw [← Finset.sum_div,← Finset.mul_sum]
      ring
  · have h := (tendsto_finsetSum Finset.univ fun i _ =>
      (logLength_scaled hν (x i)).2).div_const (d:ℝ)
    convert h using 2
    · simp only [logSymbol,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,add_zero,Complex.im_sum,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
      ring
    · rw [← Finset.mul_sum]
      ring

open Matrix in
theorem symbol_limit (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (x : Fin d → ℝ) :
    Tendsto (fun D : ℕ => (‖logSymbol ν ((√D)⁻¹ • x)‖^2)^D) atTop
      (𝓝 (Real.exp (-(x ⬝ᵥ (covMatrix d ν *ᵥ x))))) := by
  obtain ⟨hr,hi⟩ := symbol_parts hν x
  have hr' : Tendsto (fun D : ℕ => (logSymbol ν ((√D)⁻¹ • x)).re - 1) atTop (𝓝 0) := by
    have h := hr.mul (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with D hD
    dsimp
    field_simp
  have h := (hr.mul (hr'.add_const 2)).add (hi.pow 2)
  have he : Tendsto (fun D : ℕ => (D:ℝ) * (‖logSymbol ν ((√D)⁻¹ • x)‖ ^ 2 - 1)) atTop
      (𝓝 (-(x ⬝ᵥ (covMatrix d ν *ᵥ x)))) := by
    convert h using 2
    · rename_i D
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,mul_pow,Real.sq_sqrt (by positivity)]
      ring
    · have heq : x ⬝ᵥ (covMatrix d ν *ᵥ x) =
          (varLog ν + meanLog ν ^ 2) / d * (∑ j, x j ^ 2) -
          (meanLog ν / d)^2 * (∑ j, x j)^2 := by
        rw [dotProduct,sq (∑ j, x j),← mul_assoc,Finset.mul_sum,Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [covariance_action hν]; ring
      rw [heq]
      ring
  simpa using Real.tendsto_one_add_pow_exp_of_tendsto
    (g:=fun D => ‖logSymbol ν ((√D)⁻¹ • x)‖^2 - 1) he


end SpectralPhaseTransitionGeneralizedHermiteLaw
