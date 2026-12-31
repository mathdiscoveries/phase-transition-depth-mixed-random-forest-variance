/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Threshold

/-!
# Log-length moments and rigidity at zero variance
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- The tilt controls both ends of the cut interval, even without integrability of the
unweighted logarithm under the split law. -/
theorem log_moment_bound {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal √x * ‖-Real.log x‖ₑ ^ n ≤ ENNReal.ofReal ((2 * (n : ℝ)) ^ n) := by
  have h := Real.abs_log_mul_self_rpow_lt x (1/(2*n)) hx.1 hx.2.le (by positivity)
  rw [one_div_one_div] at h
  have he := pow_le_pow_left₀ (abs_nonneg _) h.le n
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.1.le _), mul_pow,
    ← Real.rpow_mul_natCast hx.1.le] at he
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    norm_neg, Real.norm_eq_abs, Real.sqrt_eq_rpow, mul_comm]
  apply ENNReal.ofReal_le_ofReal
  rw [show 1 / (2 * (n : ℝ)) * n = 1 / 2 by field_simp] at he
  exact he

theorem log_moment_finite {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 0 < n) :
    ∫⁻ p, ‖-Real.log p.2‖ₑ ^ n ∂tiltedLaw ν < ∞ := by
  rw [lintegral_tiltedLaw _ (by fun_prop)]
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  apply ENNReal.add_lt_top.mpr
  have hmax : ∫⁻ _ : ℝ, ENNReal.ofReal ((2 * (n : ℝ)) ^ n) ∂ν < ∞ := by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top
  refine ⟨lt_of_le_of_lt (lintegral_mono_ae ?_) hmax, lt_of_le_of_lt (lintegral_mono_ae ?_) hmax⟩
  · filter_upwards [hν] with x hx
    exact log_moment_bound hx hn
  · filter_upwards [hν] with x hx
    exact log_moment_bound ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩ hn

theorem memLp_log {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0 : ℝ) 1) :
    MemLp (fun p : ℝ × ℝ => -Real.log p.2) 2 (tiltedLaw ν) := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (Measurable.aestronglyMeasurable (by fun_prop))]
  simpa using log_moment_finite hν (show 0 < 2 by decide)

theorem meanLog_pos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0 : ℝ) 1) : 0 < meanLog ν := by
  have := isProbabilityMeasure_tiltedLaw hν
  have hp : ∀ᵐ p ∂tiltedLaw ν, 0 < -Real.log p.2 :=
    (ae_tiltedLaw hν).mono fun p h => neg_pos.mpr (Real.log_neg h.2.1 h.2.2.1)
  rw [meanLog, integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le)
    ((memLp_log hν).integrable one_le_two)]
  apply lt_of_lt_of_le (by simp : 0 < tiltedLaw ν Set.univ)
  apply measure_mono_ae
  filter_upwards [hp] with x hx _
  exact hx.ne'

theorem varLog_pos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0 : ℝ) 1) (hne : ν ≠ Measure.dirac (1/2)) :
    0 < varLog ν := by
  have := isProbabilityMeasure_tiltedLaw hν
  by_contra! he
  have heq := ae_eq_integral_of_variance_eq_zero (memLp_log hν)
    (le_antisymm he (variance_nonneg _ _))
  let S := {p : ℝ × ℝ | -Real.log p.2 ≠ meanLog ν}
  have hS : MeasurableSet S := (measurableSet_eq_fun (by fun_prop) measurable_const).compl
  have hz : tiltedLaw ν S = 0 := ae_iff.mp heq
  let F := S.indicator (1 : ℝ × ℝ → ℝ≥0∞)
  have hm : Measurable F := measurable_one.indicator hS
  have hA : 0 < growthFactor ν := zero_lt_one.trans (one_lt_growthFactor hν)
  rw [← lintegral_indicator_one hS, lintegral_tiltedLaw _ hm, mul_eq_zero, add_eq_zero] at hz
  obtain ⟨h1,h2⟩ := hz.resolve_left (ENNReal.ofReal_pos.mpr (inv_pos.mpr hA)).ne'
  rw [lintegral_eq_zero_iff' (by fun_prop)] at h1 h2
  have hc : ∀ᵐ x ∂ν, x = 1/2 := by
    filter_upwards [hν, h1, h2] with x hx hx1 hx2
    have h3 := (mul_eq_zero.mp hx1).resolve_left (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hx.1)).ne'
    have h4 := (mul_eq_zero.mp hx2).resolve_left
      (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hx.2))).ne'
    simp [F, S, Set.indicator_apply] at h3 h4
    have he' : x = 1-x := Real.log_injOn_pos hx.1 (sub_pos.mpr hx.2) (by linarith)
    linarith
  apply hne
  have hmap : ν.map id = ν.map (fun _ => (1/2 : ℝ)) := Measure.map_congr hc
  simpa using hmap

end SpectralPhaseTransitionGeneralizedHermiteLaw
