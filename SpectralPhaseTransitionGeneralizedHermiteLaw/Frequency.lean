/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Domination

/-!
# Variation of a single cut with frequency
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- Sum of the two changes of unit phase at the child lengths. -/
noncomputable def phaseChange (t s v : ℝ) : ℝ :=
  ‖(v:ℂ) ^ (Complex.I * t : ℂ) - (v:ℂ) ^ (Complex.I * s : ℂ)‖ +
  ‖((1-v:ℝ):ℂ) ^ (Complex.I * t : ℂ) - ((1-v:ℝ):ℂ) ^ (Complex.I * s : ℂ)‖

theorem phaseChange_nonneg (t s v : ℝ) : 0 ≤ phaseChange t s v := by
  unfold phaseChange
  positivity

theorem phaseChange_bound (t s : ℝ) {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    ‖phaseChange t s v‖ ≤ 4 := by
  have h (a : ℝ) (ha : 0 < a) :
      ‖(a:ℂ) ^ (Complex.I * t : ℂ) - (a:ℂ) ^ (Complex.I * s : ℂ)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha, Complex.norm_cpow_eq_rpow_re_of_pos ha]
    simp
    norm_num
  rw [Real.norm_of_nonneg (phaseChange_nonneg ..)]
  unfold phaseChange
  linarith [h v hv.1, h (1-v) (sub_pos.mpr hv.2)]

theorem phaseChange_continuous (s : ℝ) {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    Continuous fun t => phaseChange t s v := by
  have h (a : ℝ) (ha : 0 < a) : Continuous fun t : ℝ => (a:ℂ) ^ (Complex.I * t : ℂ) :=
    Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast ha.ne'))
  exact ((h v hv.1).sub continuous_const).norm.add
    (((h (1-v) (sub_pos.mpr hv.2)).sub continuous_const).norm)

theorem phaseChange_measurable (t s : ℝ) : Measurable (phaseChange t s) := by
  unfold phaseChange
  fun_prop

/-- The two disjoint branches contribute their squared phase increments separately. -/
theorem phaseChange_energy (t s : ℝ) (h : Lp ℂ 2 unitMeasure) {v : ℝ}
    (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    ∫⁻ x, ‖branchValue t h x v - branchValue s h x v‖ₑ ^ 2 ∂unitMeasure ≤
      (ENNReal.ofReal (phaseChange t s v) * ‖h‖ₑ)^2 := by
  let p := fun a : ℝ => (a:ℂ) ^ (Complex.I * t : ℂ) - (a:ℂ) ^ (Complex.I * s : ℂ)
  let w := fun x : ℝ => if x < v then ‖p v‖ₑ^2 else ‖p (1-v)‖ₑ^2
  have he (a : ℝ) (ha : 0 < a) (z : ℂ) :
      (a:ℂ)^(-(1/2)+Complex.I*t:ℂ)*z - (a:ℂ)^(-(1/2)+Complex.I*s:ℂ)*z =
      p a * ((a:ℂ)^(-(1/2)+Complex.I*(0:ℝ):ℂ)*z) := by
    have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [Complex.cpow_add _ _ ha', Complex.cpow_add _ _ ha', Complex.ofReal_zero, mul_zero, add_zero]
    unfold p
    ring
  have hh (x : ℝ) : ‖branchValue t h x v - branchValue s h x v‖ₑ ^ 2 =
      w x * ‖branchValue 0 h x v‖ₑ ^ 2 := by
    rcases lt_trichotomy x v with hx | rfl | hx
    · simp only [branchValue, w, hx, hx.not_gt, ↓reduceIte, add_zero, he v hv.1, enorm_mul, mul_pow]
    · simp [branchValue]
    · simp only [branchValue, w, hx, hx.not_gt, ↓reduceIte, zero_add,
        he (1-v) (sub_pos.mpr hv.2), enorm_mul, mul_pow]
  have hw : Measurable w :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
  simp_rw [hh]
  rw [weighted_branch 0 hv h w hw, mul_pow, ← lintegral_norm_sq,
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono_ae
  filter_upwards [ae_unit_mem] with y hy
  refine mul_le_mul_left ?_ _
  have hl : v*y < v := by nlinarith [mul_lt_mul_of_pos_left hy.2 hv.1]
  have hr : ¬ v + (1-v)*y < v := not_lt.mpr (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hv.2.le) hy.1.le))
  change w _ + w _ ≤ ENNReal.ofReal (‖p v‖ + ‖p (1-v)‖) ^ 2
  simp only [w, hl, hr, ↓reduceIte, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ofReal_norm, add_sq]
  gcongr
  exact le_self_add

end SpectralPhaseTransitionGeneralizedHermiteLaw
