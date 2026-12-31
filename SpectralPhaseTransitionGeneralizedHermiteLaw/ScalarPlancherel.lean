/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.SeedFourier
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Plancherel in angular frequency for integrable square-integrable functions
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


open FourierTransform SchwartzMap
open scoped ComplexConjugate

/-- Identify the two Fourier transforms by testing against compactly supported
smooth functions in the distributional Fourier identity. -/
theorem fourier_agrees {f : ℝ → ℂ} (hf : Integrable f) (hf' : MemLp f 2) :
    (𝓕 hf'.toLp : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 f := by
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hg hk
  have hs : HasCompactSupport (fun x => (g x : ℂ)) :=
    hk.comp_left (show ((0:ℝ):ℂ) = 0 by simp)
  let testFn : 𝓢(ℝ,ℂ) := hs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have he := congrArg (fun u : 𝓢'(ℝ,ℂ) => u testFn)
    (Lp.fourier_toTemperedDistribution_eq hf'.toLp)
  simp only [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply] at he
  have ht : (∫ x, 𝓕 testFn x • f x) = ∫ x, testFn x • 𝓕 f x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner testFn.integrable hf
  simp only [Complex.real_smul]
  change (∫ x, testFn x • (𝓕 hf'.toLp : Lp ℂ 2 (volume : Measure ℝ)) x) = ∫ x, testFn x • 𝓕 f x
  rw [← he,← ht]
  apply integral_congr_ae
  filter_upwards [hf'.coeFn_toLp] with x hx
  rw [hx]

theorem angular_frequency (g : ℝ × ℝ → ℂ) (x u : ℝ) :
    𝓕 (fun s => g (x,s)) u = stripFourier g (2 * Real.pi * u) x := by
  rw [Real.fourier_real_eq_integral_exp_smul,stripFourier]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  dsimp only
  rw [smul_eq_mul]
  push_cast
  ring_nf

theorem angular_plancherel {g h : ℝ × ℝ → ℂ} {x : ℝ}
    (hg : Integrable (fun s => g (x,s))) (hg' : MemLp (fun s => g (x,s)) 2)
    (hh : Integrable (fun s => h (x,s))) (hh' : MemLp (fun s => h (x,s)) 2) :
    (∫ s, inner ℂ (g (x,s)) (h (x,s))) =
      (2 * Real.pi)⁻¹ • (∫ t, inner ℂ (stripFourier g t x) (stripFourier h t x)) := by
  have hp : 0 < 2 * Real.pi := by positivity
  rw [← abs_of_pos (inv_pos.mpr hp),← Measure.integral_comp_mul_left
    (fun t => inner ℂ (stripFourier g t x) (stripFourier h t x))]
  have he := (Lp.inner_fourier_eq hg'.toLp hh'.toLp).symm
  rw [L2.inner_def,L2.inner_def] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hg'.coeFn_toLp,hh'.coeFn_toLp] with s hs ht
    rw [hs,ht]
  · apply integral_congr_ae
    filter_upwards [fourier_agrees hg hg',fourier_agrees hh hh'] with u hu hv
    rw [hu,hv,angular_frequency,angular_frequency]


end SpectralPhaseTransitionGeneralizedHermiteLaw
