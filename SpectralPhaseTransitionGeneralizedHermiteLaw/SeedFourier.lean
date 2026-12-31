/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Seed
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Partial Fourier transform of the one-coordinate seed
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


/-- Fourier transform in the log-distance variable, using angular frequency. -/
noncomputable def stripFourier (g : ℝ × ℝ → ℂ) (t x : ℝ) : ℂ :=
  ∫ s : ℝ, Complex.exp (-Complex.I * t * s) * g (x,s)

/-- One-coordinate transformed seed, evaluated on the open unit interval. -/
noncomputable def seedFrequency (t x : ℝ) : ℂ :=
  (↑(√2) : ℂ) * (↑(1-x) : ℂ) ^ (1/2 + t * Complex.I) / (1/2 + t * Complex.I)

theorem seed_transform (t : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    Integrable (fun s : ℝ => Complex.exp (-Complex.I * t * s) * seedFun (x,s)) ∧
    stripFourier seedFun t x = seedFrequency t x := by
  let a := (1/2 + t * Complex.I : ℂ)
  let c := -Real.log (1-x)
  have hp := sub_pos.mpr hx.2
  have hc : 0 < c := neg_pos.mpr (Real.log_neg hp (by linarith [hx.1]))
  have ha : (-a).re < 0 := by norm_num [a,Complex.mul_re]
  have he (s : ℝ) : Complex.exp (-Complex.I * t * s) * seedFun (x,s) =
      (Set.Ioi c).indicator (fun u : ℝ => (↑(√2):ℂ) * Complex.exp (-a * u)) s := by
    have hi : (0 < s ∧ x + Real.exp (-s) < 1) ↔ s ∈ Set.Ioi c := by
      rw [Set.mem_Ioi]
      have ht : c < s ↔ Real.exp (-s) < 1 - x := by
        rw [← Real.lt_log_iff_exp_lt hp]
        unfold c
        constructor <;> intro <;> linarith
      constructor
      · exact fun h => ht.mpr (by linarith [h.2])
      · exact fun h => ⟨hc.trans h,by linarith [ht.mp h]⟩
    by_cases hs : s ∈ Set.Ioi c
    · rw [Set.indicator_of_mem hs,seedFun,ite_eq_left (hi.mpr hs),Complex.ofReal_mul,
        Complex.ofReal_exp,mul_left_comm,← Complex.exp_add]
      congr 2
      unfold a
      push_cast
      ring
    · rw [Set.indicator_of_notMem hs,seedFun,ite_eq_right (mt hi.mp hs),mul_zero]
  unfold stripFourier
  simp_rw [he]
  constructor
  · exact (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_complex_Ioi ha c).const_mul _)
  · rw [integral_indicator measurableSet_Ioi,integral_const_mul,integral_exp_mul_complex_Ioi ha,
      seedFrequency,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
      ← Complex.ofReal_log hp.le]
    unfold c a
    rw [Complex.ofReal_neg,neg_mul_neg,mul_comm (1/2 + (t:ℂ) * Complex.I),neg_div_neg_eq]
    ring

theorem seed_frequency_mass (t : ℝ) :
    (∫ x, seedFrequency t x ∂unitMeasure) =
      (↑(√2) : ℂ) / ((1/2 + t * Complex.I) * (3/2 + t * Complex.I)) := by
  let a := (1/2 + t * Complex.I : ℂ)
  have ha : -1 < a.re := by norm_num [a,Complex.mul_re]
  have hn : a + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at this
    linarith
  rw [unitMeasure,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
  unfold seedFrequency
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (f:=fun x : ℝ => (x:ℂ)^a),sub_zero,sub_self,
    integral_cpow (Or.inl ha),Complex.ofReal_zero,Complex.ofReal_one,Complex.one_cpow,
    Complex.zero_cpow hn,sub_zero,show a + 1 = 3/2 + t * Complex.I by unfold a; ring]
  simp only [div_eq_mul_inv,mul_inv_rev]; ring



theorem seed_frequency_norm (t : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    ‖seedFrequency t x‖ = √2 * √(1-x) / ‖(1/2 + t * Complex.I : ℂ)‖ := by
  rw [seedFrequency,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx.2),Real.sqrt_eq_rpow (1-x)]
  norm_num [Complex.mul_re]

theorem seed_frequency_mem (t : ℝ) : MemLp (seedFrequency t) 2 unitMeasure := by
  have hm : Measurable (seedFrequency t) := by unfold seedFrequency; fun_prop
  refine MemLp.of_bound hm.aestronglyMeasurable (√2 / ‖(1/2 + t * Complex.I : ℂ)‖) ?_
  filter_upwards [ae_unit_mem] with x hx
  rw [seed_frequency_norm t hx]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.mpr (by linarith [hx.1]))

theorem seed_frequency_zero :
    ‖∫ x, seedFrequency 0 x ∂unitMeasure‖ ^ 2 = 32 / 9 := by
  rw [seed_frequency_mass,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  norm_num [norm_div,div_pow,Real.sq_sqrt]


end SpectralPhaseTransitionGeneralizedHermiteLaw
