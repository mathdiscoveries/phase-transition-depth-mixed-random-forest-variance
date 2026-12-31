/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Threshold

/-!
# Weighted branch energies for the symmetric two-atom operator
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem lintegral_norm_sq {X : Type} [MeasurableSpace X] {μ : Measure X} (h : Lp ℂ 2 μ) :
    ∫⁻ x, ‖h x‖ₑ ^ 2 ∂μ = ‖h‖ₑ ^ 2 := by
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.memLp h).aestronglyMeasurable]
  have he : ∀ y : ℝ≥0∞, (y ^ (1 / (2 : ℝ))) ^ 2 = y := fun y => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  simp [-one_div, he]

theorem measurable_branchValue (t a : ℝ) (h : Lp ℂ 2 unitMeasure) :
    Measurable fun x => branchValue t h x a := by
  have hh := (Lp.stronglyMeasurable h).measurable
  exact (Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_const.mul (hh.comp (measurable_id.div_const a))) measurable_const).add
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (measurable_const.mul (hh.comp ((measurable_id.sub_const a).div_const (1-a)))) measurable_const)

/-- Pulling an output weight back to the two child intervals lets us compare different cuts
on a common input variable. -/
theorem weighted_branch (t : ℝ) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (h : Lp ℂ 2 unitMeasure) (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    ∫⁻ x, w x * ‖branchValue t h x a‖ₑ ^ 2 ∂unitMeasure =
      ∫⁻ y, (w (a * y) + w (a + (1-a) * y)) * ‖h y‖ₑ ^ 2 ∂unitMeasure := by
  let F := fun x => w x * ‖branchValue t h x a‖ₑ ^ 2
  have hm : Measurable F := hw.mul ((measurable_branchValue t a h).enorm.pow_const 2)
  have hh := (Lp.stronglyMeasurable h).measurable
  have hl := lintegral_branch (b := 0) le_rfl ha.1 (by linarith [ha.2])
    (fun y => w (a*y) * ‖h y‖ₑ ^ 2) (k := fun x => if x < a then F x else 0) (by
      intro x hx
      simp only [F, Set.mem_Ioo, hx.1, true_and, zero_add, sub_zero, mul_div_cancel₀ _ ha.1.ne']
      split_ifs with hx'
      · rw [branchValue, ite_eq_left hx', ite_eq_right (not_lt.mpr hx'.le), add_zero, enorm_mul, mul_pow,
          enorm_cpow_sq ha.1, mul_left_comm]
      · rfl)
  have hr := lintegral_branch ha.1.le (sub_pos.mpr ha.2) (by linarith)
    (fun y => w (a + (1-a)*y) * ‖h y‖ₑ ^ 2) (k := fun x => if a < x then F x else 0) (by
      intro x hx
      simp only [F, Set.mem_Ioo, add_sub_cancel, hx.2, and_true,
        mul_div_cancel₀ _ (sub_pos.mpr ha.2).ne', add_sub_cancel]
      split_ifs with hx'
      · rw [branchValue, ite_eq_left hx', ite_eq_right (not_lt.mpr hx'.le), zero_add, enorm_mul, mul_pow,
          enorm_cpow_sq (sub_pos.mpr ha.2), mul_left_comm]
      · rfl)
  simp_rw [add_mul]
  rw [lintegral_add_left (f := fun y => w (a * y) * ‖h y‖ₑ ^ 2) (by fun_prop),
    ← hl, ← hr, ← lintegral_add_left (f := fun x => if x < a then F x else 0)
      (Measurable.ite (measurableSet_lt measurable_id measurable_const) hm measurable_const)]
  apply lintegral_congr
  intro x
  rcases lt_trichotomy x a with hxa | rfl | hax
  · simp [hxa, not_lt.mpr hxa.le, F]
  · simp [F, branchValue]
  · simp [hax, not_lt.mpr hax.le, F]

theorem mirrorLaw_prob (a : ℝ) : IsProbabilityMeasure (mirrorLaw a) := by
  constructor
  rw [mirrorLaw, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
    one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

theorem mirrorLaw_ae {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ v ∂mirrorLaw a, v ∈ Set.Ioo (0 : ℝ) 1 := by
  have hb : 1-a ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ha.2, sub_lt_self _ ha.1⟩
  rw [ae_iff]
  change mirrorLaw a (Set.Ioo 0 1)ᶜ = 0
  simp [mirrorLaw, ha, hb]

theorem mirror_apply {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (h : Lp ℂ 2 unitMeasure) :
    transferOp 0 (mirrorLaw a) h =ᵐ[unitMeasure] fun x =>
      (2⁻¹ : ℝ) • (branchValue 0 h x a + branchValue 0 h x (1-a)) := by
  have := mirrorLaw_prob a
  refine (transferOp_spec (m := mirrorLaw a) (ae_iff.mp (mirrorLaw_ae ha)) 0 h).2.trans ?_
  filter_upwards with x
  rw [mirrorLaw, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  simp

/-- Young's inequality with reciprocal weights on either side of the middle interval. -/
theorem edge_sq (u v : ℂ) :
    ‖(2⁻¹ : ℝ) • (u + v)‖ ^ 2 ≤
      (1 + √2 / 2) / 4 * ‖u‖ ^ 2 + (1 + √2) / 4 * ‖v‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  have h := mul_nonneg (Real.sqrt_nonneg 2) (sq_nonneg (‖u‖ - √2 * ‖v‖))
  have h2 := Real.sq_sqrt two_pos.le
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [congrArg (fun x => x * ‖u‖ * ‖v‖) h2,
    congrArg (fun x => √2 * x * ‖v‖ ^ 2) h2]

theorem middle_sq (u v : ℂ) :
    ‖(2⁻¹ : ℝ) • (u + v)‖ ^ 2 ≤ 2 / 4 * ‖u‖ ^ 2 + 2 / 4 * ‖v‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2, sq_nonneg (‖u‖ - ‖v‖)]

theorem mirror_norm_le {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 3) :
    ‖transferOp 0 (mirrorLaw a)‖ ≤ √((5 + 2 * √2) / 4) := by
  let b := 1-a
  have hb : 0 < b := by dsimp [b]; linarith
  have hab : a < b := by dsimp [b]; linarith
  have ha1 : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha, by linarith⟩
  have hb1 : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨hb, sub_lt_self _ ha⟩
  let l : ℝ := (1 + √2 / 2) / 4
  let r : ℝ := (1 + √2) / 4
  let c : ℝ := 2 / 4
  let w : ℝ → ℝ := fun x => if x < a then l else if b < x then r else c
  let z : ℝ → ℝ := fun x => if x < a then r else if b < x then l else c
  have hw : Measurable w := Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)
  have hz : Measurable z := Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)
  have hwp (x : ℝ) : 0 ≤ w x := by unfold w l r c; split_ifs <;> positivity
  have hzp (x : ℝ) : 0 ≤ z x := by unfold z l r c; split_ifs <;> positivity
  have hpoint (x : ℝ) (u v : ℂ) : ‖(2⁻¹ : ℝ) • (u + v)‖ ^ 2 ≤
      w x * ‖u‖ ^ 2 + z x * ‖v‖ ^ 2 := by
    unfold w z
    split_ifs
    · exact edge_sq u v
    · rw [add_comm u, add_comm (_ * _)]
      exact edge_sq v u
    · exact middle_sq u v
  have hfour (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
      w (a*y) + w (a + (1-a)*y) + (z (b*y) + z (b + (1-b)*y)) ≤ (5 + 2 * √2) / 4 := by
    have h1 : a*y < a := mul_lt_of_lt_one_right ha hy.2
    have h2 : a ≤ a + (1-a)*y := le_add_of_nonneg_right (mul_nonneg hb.le hy.1.le)
    have h3 : b*y < b := mul_lt_of_lt_one_right hb hy.2
    have h4 : b < b + (1-b)*y := lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hb1.2) hy.1)
    have h5 : 1 ≤ √2 := by norm_num
    unfold w z l r c
    rw [ite_eq_left h1, ite_eq_right (not_lt.mpr h2), ite_eq_right (not_lt.mpr h3.le),
      ite_eq_right (not_lt.mpr (hab.trans h4).le), ite_eq_left h4]
    unfold b
    split_ifs <;> linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  have hh := (Lp.stronglyMeasurable h).measurable
  let W := fun x => ENNReal.ofReal (w x)
  let Z := fun x => ENNReal.ofReal (z x)
  have hW : Measurable W := hw.ennreal_ofReal
  have hZ : Measurable Z := hz.ennreal_ofReal
  have hsq : ‖transferOp 0 (mirrorLaw a) h‖ₑ ^ 2 ≤
      ENNReal.ofReal ((5 + 2 * √2) / 4) * ‖h‖ₑ ^ 2 := by
    rw [← lintegral_norm_sq, ← lintegral_norm_sq, ← lintegral_const_mul _ (hh.enorm.pow_const 2)]
    refine le_trans (b := ∫⁻ x, W x * ‖branchValue 0 h x a‖ₑ ^ 2 +
      Z x * ‖branchValue 0 h x b‖ₑ ^ 2 ∂unitMeasure) ?_ ?_
    · apply lintegral_mono_ae
      filter_upwards [mirror_apply ha1 h] with x hx
      rw [hx]
      simpa only [ENNReal.ofReal_add (mul_nonneg (hwp x) (sq_nonneg _))
          (mul_nonneg (hzp x) (sq_nonneg _)), ENNReal.ofReal_mul (hwp x),
          ENNReal.ofReal_mul (hzp x), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, W, Z, b] using
        ENNReal.ofReal_le_ofReal (hpoint x (branchValue 0 h x a) (branchValue 0 h x b))
    · rw [lintegral_add_left (f := fun x => W x * ‖branchValue 0 h x a‖ₑ ^ 2)
          (hW.mul ((measurable_branchValue 0 a h).enorm.pow_const 2)),
        weighted_branch 0 ha1 h W hW, weighted_branch 0 hb1 h Z hZ,
        ← lintegral_add_left (f := fun y => (W (a*y) + W (a + (1-a)*y)) * ‖h y‖ₑ ^ 2) (by fun_prop)]
      apply lintegral_mono_ae
      filter_upwards [ae_unit_mem] with y hy
      rw [← add_mul]
      apply mul_le_mul_left
      unfold W Z
      rw [← ENNReal.ofReal_add (hwp _) (hwp _), ← ENNReal.ofReal_add (hzp _) (hzp _),
        ← ENNReal.ofReal_add (add_nonneg (hwp _) (hwp _)) (add_nonneg (hzp _) (hzp _))]
      exact ENNReal.ofReal_le_ofReal (hfour y hy)
  rw [← ofReal_norm, ← ofReal_norm h, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg h), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hsq
  apply le_of_sq_le_sq _ (by positivity)
  rwa [mul_pow, Real.sq_sqrt (by positivity)]

end SpectralPhaseTransitionGeneralizedHermiteLaw
