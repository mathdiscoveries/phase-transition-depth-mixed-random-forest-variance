/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Operators
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The seed vector of the half-strip

The vector `g_0` of `L²(Ω)` is given by its formula and has norm `1`.
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

open Classical in
/-- The formula for `g_0`. -/
noncomputable def seedFun (p : ℝ × ℝ) : ℂ :=
  if 0 < p.2 ∧ p.1 + Real.exp (-p.2) < 1 then ((√2 * Real.exp (-p.2 / 2) : ℝ) : ℂ) else 0

theorem measurable_seedFun : Measurable seedFun := by
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  exact (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt (f := fun p : ℝ × ℝ => p.1 + Real.exp (-p.2)) (by fun_prop) measurable_const)

theorem lintegral_seedFun : ∫⁻ p, ‖seedFun p‖ₑ ^ 2 ∂stripMeasure = 1 := by
  unfold stripMeasure
  rw [lintegral_prod _ (measurable_seedFun.enorm.pow_const 2).aemeasurable]
  have h1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∫⁻ s, ‖seedFun (x, s)‖ₑ ^ 2 = ENNReal.ofReal (2 * (1 - x)) := by
    intro x hx
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hc : 0 < -Real.log (1 - x) := by
      have := Real.log_neg hx1 (by linarith [hx.1]); linarith
    have h2 : ∀ s : ℝ, ‖seedFun (x, s)‖ₑ ^ 2 =
        (Set.Ioi (-Real.log (1 - x))).indicator (fun s => ENNReal.ofReal (2 * Real.exp (-s))) s := by
      intro s
      have hiff : (0 < s ∧ x + Real.exp (-s) < 1) ↔ s ∈ Set.Ioi (-Real.log (1 - x)) := by
        rw [Set.mem_Ioi]
        constructor
        · rintro ⟨-, h⟩
          have := (Real.lt_log_iff_exp_lt hx1).2 (by linarith : Real.exp (-s) < 1 - x)
          linarith
        · intro h
          have := (Real.lt_log_iff_exp_lt hx1).1 (by linarith : -s < Real.log (1 - x))
          exact ⟨hc.trans h, by linarith⟩
      by_cases h : s ∈ Set.Ioi (-Real.log (1 - x))
      · rw [Set.indicator_of_mem h, seedFun, ite_eq_left (hiff.2 h), ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
          Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
        congr 3; push_cast; ring
      · rw [Set.indicator_of_notMem h, seedFun, ite_eq_right fun h' => h (hiff.1 h')]
        simp
    simp_rw [h2]
    rw [lintegral_indicator measurableSet_Ioi, ← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_neg_Ioi _).const_mul 2) (Eventually.of_forall fun s => by positivity),
      integral_const_mul, integral_exp_neg_Ioi, neg_neg, Real.exp_log hx1]
  rw [unitMeasure, setLIntegral_congr_fun measurableSet_Ioo h1,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (by simp)]
    norm_num
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have := hx.2
    simp only [Pi.zero_apply]; linarith

theorem memLp_seedFun : MemLp seedFun 2 stripMeasure := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    measurable_seedFun.aestronglyMeasurable]
  simp [lintegral_seedFun]

theorem coeFn_gapSeed : gapSeed =ᵐ[stripMeasure] seedFun := coeFn_classOf memLp_seedFun

theorem norm_gapSeed : ‖gapSeed‖ = 1 := by
  have h : gapSeed = memLp_seedFun.toLp seedFun := classOf_eq_toLp memLp_seedFun
  rw [h, Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    measurable_seedFun.aestronglyMeasurable]
  simp [lintegral_seedFun]

end SpectralPhaseTransitionGeneralizedHermiteLaw
