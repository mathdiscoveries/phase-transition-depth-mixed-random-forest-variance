/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.SymbolIntegral
public import SpectralPhaseTransitionGeneralizedHermiteLaw.GaussianMarginal

/-!
# Scaling the normalized polynomial root in frequency space
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {d : ℕ} [NeZero d]

/-- The normalized root evaluated at the leading eigenvalue, with depth scaling. -/
noncomputable def symbolRoot (ν : Measure ℝ) (D : ℕ) (x : Fin d → ℝ) : ℂ :=
  (√D * (growthFactor ν / (1 - growthFactor ν))) • (logSymbol ν x - 1)

theorem logSymbol_zero (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (d : ℕ) [NeZero d] :
    logSymbol ν (0 : Fin d → ℝ) = 1 := by
  have := logLength_probability hν
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  simp [logSymbol,Complex.real_smul,hd]

theorem symbol_linear (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (d : ℕ) [NeZero d] :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ y : Fin d → ℝ in 𝓝 0, ‖logSymbol ν y - 1‖ ≤ L * ‖y‖ := by
  have hd : Differentiable ℝ (logSymbol ν (d:=d)) := by
    unfold logSymbol
    simpa only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
      using ((smooth_logLength hν d).2.differentiable (by simp))
  obtain ⟨L,hL,hl⟩ := (hd 0).isBigO_sub.exists_pos
  exact ⟨L,hL,by simpa only [logSymbol_zero hν,sub_zero] using hl.bound⟩

omit [IsProbabilityMeasure ν] [NeZero d] in
theorem symbolRoot_bound {L : ℝ} {x : Fin d → ℝ} {D : ℕ} (hD : 0 < D)
    (hl : ‖logSymbol ν ((√D)⁻¹ • x) - 1‖ ≤ L * ‖(√D)⁻¹ • x‖) :
    ‖symbolRoot ν D ((√D)⁻¹ • x)‖ ≤
      (‖growthFactor ν / (1 - growthFactor ν)‖ * L) * ‖x‖ := by
  rw [symbolRoot,norm_smul]
  refine (mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans_eq ?_
  rw [norm_mul,norm_smul,norm_inv,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  field_simp

theorem gap_sqrt (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (ha : 1 < growthFactor ν) (hne : ν ≠ Measure.dirac (1/2)) :
    √(gapConst ν) = growthFactor ν * meanLog ν / (√(2 * varLog ν) * (growthFactor ν - 1)) := by
  have hm := meanLog_pos hν
  have hv := varLog_pos hν hne
  have hp : 0 < growthFactor ν - 1 := by linarith
  rw [gapConst,← mul_pow,Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity),
    Real.sqrt_mul (by positivity),Real.sqrt_sq hp.le]

theorem symbolRoot_limit (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (ha : 1 < growthFactor ν) (hne : ν ≠ Measure.dirac (1/2)) (x : Fin d → ℝ) :
    Tendsto (fun D : ℕ => symbolRoot ν D ((√D)⁻¹ • x)) atTop
      (𝓝 ((↑(√(gapConst ν) * meanCoordinate ν x) : ℂ) * Complex.I)) := by
  obtain ⟨hr,hi⟩ := symbol_parts hν x
  have hv := varLog_pos hν hne
  have hz := (Complex.continuous_ofReal.tendsto _).comp (inv_sqrt_limit.mul hr)
  have ht := (hz.add (((Complex.continuous_ofReal.tendsto _).comp hi).mul_const Complex.I)).const_smul
    (growthFactor ν / (1 - growthFactor ν))
  have heq : growthFactor ν / (1 - growthFactor ν) * (-meanLog ν / d * ∑ i, x i) =
      √(gapConst ν) * meanCoordinate ν x := by
    have hp := sub_pos.mpr ha
    rw [gap_sqrt hν ha hne,meanCoordinate,show 1 - growthFactor ν = -(growthFactor ν - 1) by ring]
    field_simp
  rw [zero_mul,Complex.ofReal_zero,zero_add,Complex.real_smul,← mul_assoc,
    ← Complex.ofReal_mul,heq] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with D hD
  have he : (√D)⁻¹ * (D:ℝ) = √D := by field_simp; rw [Real.sq_sqrt (by positivity)]
  simp only [Function.comp_apply,← mul_assoc,he,symbolRoot,Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  generalize logSymbol ν ((√D)⁻¹ • x) = z
  linear_combination (↑(√D) * ↑(growthFactor ν / (1 - growthFactor ν)) : ℂ) * Complex.re_add_im z

end SpectralPhaseTransitionGeneralizedHermiteLaw
