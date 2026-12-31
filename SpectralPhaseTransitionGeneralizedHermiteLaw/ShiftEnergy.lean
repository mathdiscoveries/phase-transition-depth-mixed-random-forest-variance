/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.MirrorBound

/-!
# Vertical section energies and the range intersection of the normalized strip shift
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- Squared vertical section norm, retaining infinite values on exceptional sections. -/
noncomputable def verticalSq (h : Lp ℂ 2 stripMeasure) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ s, ‖h (x, s)‖ₑ ^ 2

theorem measurable_verticalSq (h : Lp ℂ 2 stripMeasure) : Measurable (verticalSq h) :=
  Measurable.lintegral_prod_right' ((Lp.stronglyMeasurable h).measurable.enorm.pow_const 2)

theorem integral_verticalSq (h : Lp ℂ 2 stripMeasure) :
    ∫⁻ x, verticalSq h x ∂unitMeasure = ‖h‖ₑ ^ 2 := by
  rw [← lintegral_norm_sq]
  exact (lintegral_prod _ ((Lp.stronglyMeasurable h).measurable.enorm.pow_const 2).aemeasurable).symm

theorem shift_verticalSq {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (h : Lp ℂ 2 stripMeasure) :
    ∀ᵐ x ∂unitMeasure, verticalSq (shiftV a h) x =
      if x < a then ENNReal.ofReal (2⁻¹ * a⁻¹) * verticalSq h (x/a)
      else if a < x then ENNReal.ofReal (2⁻¹ * (1-a)⁻¹) * verticalSq h ((x-a)/(1-a)) else 0 := by
  have hd : Measure.dirac a (Set.Ioo 0 1)ᶜ = 0 := by simp [ha]
  have hrep : ∀ᵐ p ∂unitMeasure.prod (volume : Measure ℝ),
      shiftV a h p = (((√2)⁻¹ : ℝ) : ℂ) * stripValue h p a := by
    filter_upwards [(stripOp_spec hd h).2,
      Lp.coeFn_smul (((√2)⁻¹ : ℝ) : ℂ) (stripOp (Measure.dirac a) h)] with p hp he
    rw [shiftV, smul_apply, he, Pi.smul_apply, hp, integral_dirac, smul_eq_mul]
  have hs (u l : ℝ) (hl : 0 < l) :
      ∫⁻ s, ‖(((√2)⁻¹ : ℝ) : ℂ) *
        ((((√l)⁻¹ : ℝ) : ℂ) * h (u, s + Real.log l))‖ₑ ^ 2 =
        ENNReal.ofReal (2⁻¹ * l⁻¹) * verticalSq h u := by
    simp_rw [enorm_mul, mul_pow, enorm_sqrt_inv_sq hl, enorm_sqrt_inv_sq two_pos,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2⁻¹)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact congrArg _ (lintegral_add_right_eq_self (fun s => ‖h (u, s)‖ₑ ^ 2) (Real.log l))
  filter_upwards [Measure.ae_ae_of_ae_prod hrep] with x hx
  unfold verticalSq
  rw [lintegral_congr_ae (hx.mono fun s hxs => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) hxs)]
  rcases lt_trichotomy x a with hxa | rfl | hax
  · simp only [stripValue, hxa, not_lt.mpr hxa.le, ↓reduceIte, add_zero]
    exact hs _ _ ha.1
  · simp [stripValue]
  · simp only [stripValue, hax, not_lt.mpr hax.le, ↓reduceIte, zero_add]
    exact hs _ _ (sub_pos.mpr ha.2)

/-- A single change of variables covers both isometry and mixed-norm decay. -/
theorem shift_moment {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (h : Lp ℂ 2 stripMeasure)
    {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, verticalSq (shiftV a h) x ^ p ∂unitMeasure =
      ENNReal.ofReal (a * (2⁻¹ * a⁻¹) ^ p + (1-a) * (2⁻¹ * (1-a)⁻¹) ^ p) *
        ∫⁻ y, verticalSq h y ^ p ∂unitMeasure := by
  let F := fun x => verticalSq h x ^ p
  have hF : Measurable F := (measurable_verticalSq h).pow_const p
  let G := fun l y => ENNReal.ofReal (l * (2⁻¹ * l⁻¹) ^ p) * F y
  have hg (l : ℝ) : ∫⁻ y, G l y ∂unitMeasure =
      ENNReal.ofReal (l * (2⁻¹ * l⁻¹) ^ p) * ∫⁻ y, F y ∂unitMeasure :=
    lintegral_const_mul _ hF
  have aux (l y : ℝ) (hl : 0 < l) :
      ENNReal.ofReal l⁻¹ * G l y =
      (ENNReal.ofReal (2⁻¹ * l⁻¹) * verticalSq h y) ^ p := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_pos (by positivity)]
    unfold G F
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_left₀ hl.ne']
  have hb := sub_pos.mpr ha.2
  let K := fun b l x => if x ∈ Set.Ioo b (b+l) then
    ENNReal.ofReal l⁻¹ * G l ((x-b)/l) else 0
  have hm : Measurable (K 0 a) := by
    unfold K G
    exact Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const
  have h1 := ha.1
  rw [ENNReal.ofReal_add (by positivity) (by positivity), add_mul, ← hg a, ← hg (1-a),
    ← lintegral_branch (b := 0) le_rfl ha.1 (by linarith [ha.2]) _ (k := K 0 a) (fun _ _ => rfl),
    ← lintegral_branch ha.1.le hb (by linarith) _ (k := K a (1-a)) (fun _ _ => rfl),
    ← lintegral_add_left hm]
  apply lintegral_congr_ae
  filter_upwards [shift_verticalSq ha h, ae_unit_mem] with x hx hmem
  rw [hx]
  simp only [K, Set.mem_Ioo, hmem.1, hmem.2, zero_add, sub_zero, add_sub_cancel, true_and,
    and_true, aux a _ h1, aux (1-a) _ hb]
  rcases lt_trichotomy x a with hxa | rfl | hax
  · simp [hxa, not_lt.mpr hxa.le]
  · simp [ENNReal.zero_rpow_of_pos hp]
  · simp [hax, not_lt.mpr hax.le]

theorem shift_norm {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (h : Lp ℂ 2 stripMeasure) :
    ‖shiftV a h‖ = ‖h‖ := by
  have e (l : ℝ) (hl : 0 < l) : l * (2⁻¹ * l⁻¹) = 2⁻¹ := by field_simp
  have h1 := shift_moment ha h zero_lt_one
  simp only [ENNReal.rpow_one, Real.rpow_one, integral_verticalSq, e a ha.1, e (1-a) (sub_pos.mpr ha.2),
    show (2⁻¹ : ℝ) + 2⁻¹ = 1 by norm_num, ENNReal.ofReal_one, one_mul] at h1
  have he := congrArg ENNReal.toReal h1
  simp only [ENNReal.toReal_pow, toReal_enorm] at he
  nlinarith [norm_nonneg (shiftV a h), norm_nonneg h]

/-- The mixed norm used in the proof of purity, with exponent one in the spatial variable. -/
noncomputable def mixedOne (h : Lp ℂ 2 stripMeasure) : ℝ≥0∞ :=
  ∫⁻ x, verticalSq h x ^ (1 / 2 : ℝ) ∂unitMeasure

theorem mixedOne_bound (h : Lp ℂ 2 stripMeasure) : mixedOne h ≤ 1 + ‖h‖ₑ ^ 2 := by
  rw [← integral_verticalSq, ← show ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂unitMeasure = 1 by simp,
    ← lintegral_add_left measurable_const]
  apply lintegral_mono
  intro x
  rcases le_total (verticalSq h x) 1 with he | he
  · exact (ENNReal.rpow_le_one he (by norm_num)).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le he (by norm_num : (1 : ℝ)/2 ≤ 1)).trans
      (by rw [ENNReal.rpow_one]; exact le_add_self)

theorem mixedOne_definite {h : Lp ℂ 2 stripMeasure} (he : mixedOne h = 0) : h = 0 := by
  have hm := measurable_verticalSq h
  have he' := (lintegral_eq_zero_iff' (hm.pow_const (1 / 2 : ℝ)).aemeasurable).mp he
  have hz : ∫⁻ x, verticalSq h x ∂unitMeasure = 0 := by
    rw [lintegral_eq_zero_iff' hm.aemeasurable]
    filter_upwards [he'] with x hx
    change verticalSq h x = 0
    by_contra hn
    exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hn) (by norm_num : (0 : ℝ) ≤ 1/2)).ne' hx
  rw [integral_verticalSq] at hz
  simpa using hz

theorem mixedOne_shift {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (h : Lp ℂ 2 stripMeasure) :
    mixedOne (shiftV a h) = ENNReal.ofReal ((√a + √(1-a))/√2) * mixedOne h := by
  have he (l : ℝ) (hl : 0 < l) : l * (2⁻¹ * l⁻¹) ^ (1/2 : ℝ) = √l / √2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), Real.sqrt_inv, Real.sqrt_inv]
    have hs := Real.sq_sqrt hl.le
    field_simp
    nlinarith
  unfold mixedOne
  rw [shift_moment ha h (by norm_num : (0 : ℝ) < 1 / 2), he a ha.1, he (1-a) (sub_pos.mpr ha.2),
    add_div]

theorem shift_range_zero {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (ha' : a ≠ 1 / 2)
    (h : Lp ℂ 2 stripMeasure) (hh : ∀ n : ℕ, ∃ u, (shiftV a ^ n) u = h) : h = 0 := by
  let c := ENNReal.ofReal ((√a + √(1-a))/√2)
  have hc : c < 1 := ENNReal.ofReal_lt_one.mpr ((div_lt_one (by positivity)).mpr (sqrt_add_lt ha ha'))
  have hpow (n : ℕ) (u : Lp ℂ 2 stripMeasure) :
      mixedOne ((shiftV a ^ n) u) = c ^ n * mixedOne u ∧ ‖(shiftV a ^ n) u‖ₑ = ‖u‖ₑ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, mixedOne_shift ha, ih.1, pow_succ', mul_assoc,
        ← ofReal_norm, shift_norm ha, ofReal_norm, ih.2]
      exact ⟨rfl, rfl⟩
  have hb (n : ℕ) : mixedOne h ≤ c ^ n * (1 + ‖h‖ₑ ^ 2) := by
    obtain ⟨u, hu⟩ := hh n
    rw [← hu, (hpow n u).1, (hpow n u).2]
    exact mul_le_mul_right (mixedOne_bound _) _
  have ht := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc)
    (b := 1 + ‖h‖ₑ ^ 2) (Or.inr (by finiteness))
  rw [zero_mul] at ht
  exact mixedOne_definite (nonpos_iff_eq_zero.mp (ge_of_tendsto' ht hb))

end SpectralPhaseTransitionGeneralizedHermiteLaw
