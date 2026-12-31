/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Forest

/-!
# Product moments of the within-cell separation
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- Joint gap test. Taking the same power in every coordinate removes the dependence
of the rescaling factor on the coordinate chosen by the tree. -/
noncomputable def gapTest {d : ℕ} (n : ℕ) (p : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  ∏ i, |p.1 i - p.2 i| ^ n

theorem gapTest_measurable {d : ℕ} (n : ℕ) : Measurable (gapTest (d := d) n) := by
  unfold gapTest
  fun_prop

theorem gapTest_bound {d : ℕ} [NeZero d] (n : ℕ) : ∀ᵐ p ∂(cube d).prod (cube d), ‖gapTest n p‖ ≤ 1 := by
  have h := ae_mem_root (d := d) (fun _ => (Classical.ofNonempty,0))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h, Measure.quasiMeasurePreserving_snd.ae h] with p hx hy
  rw [Real.norm_eq_abs, gapTest, Finset.abs_prod]
  apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro i _
  have h1 : p.1 i ∈ Set.Ioo (0:ℝ) 1 := hx i (Set.mem_univ _)
  have h2 : p.2 i ∈ Set.Ioo (0:ℝ) 1 := hy i (Set.mem_univ _)
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_one₀ (by positivity) (abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩)

theorem gapTest_memLp {d : ℕ} [NeZero d] (n : ℕ) :
    MemLp (gapTest (d := d) n) 2 ((cube d).prod (cube d)) :=
  MemLp.of_bound (gapTest_measurable n).aestronglyMeasurable 1 (gapTest_bound n)

/-- One-dimensional normalization in the product test. -/
noncomputable def unitGap (n : ℕ) : ℝ :=
  ∫ x, ∫ y, |x-y|^n ∂unitMeasure ∂unitMeasure

theorem positive_integral {Y : Type} [MeasurableSpace Y] {P : Measure Y} [IsProbabilityMeasure P]
    {f : Y → ℝ} (hi : Integrable f P) (hp : ∀ᵐ y ∂P, 0 < f y) : 0 < ∫ y, f y ∂P := by
  apply (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) hi).mpr
  by_contra! he
  have hn : ∀ᵐ y ∂P, f y = 0 := ae_iff.mpr (nonpos_iff_eq_zero.mp he)
  obtain ⟨y,hy,hz⟩ := (hp.and hn).exists
  exact hy.ne' hz

theorem unitGap_pos (n : ℕ) : 0 < unitGap n := by
  have h : NullSingletonClass unitMeasure := by unfold unitMeasure; infer_instance
  have hi (x : ℝ) : Integrable (fun y => |x-y|^n) unitMeasure :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
  have hp (x : ℝ) : 0 < ∫ y, |x-y|^n ∂unitMeasure := by
    apply positive_integral (hi x)
    filter_upwards [show ∀ᵐ y ∂unitMeasure, y ≠ x by simp [ae_iff]] with y hy
    exact pow_pos (abs_pos.mpr (sub_ne_zero.mpr hy.symm)) _
  apply positive_integral _ (Eventually.of_forall hp)
  apply Integrable.of_bound (C := 1)
  · exact (show Measurable (fun p : ℝ × ℝ => |p.1-p.2|^n) by fun_prop).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards [ae_unit_mem] with x hx
  exact (norm_integral_le_of_norm_le_const (μ := unitMeasure) (C := 1) (by
    filter_upwards [ae_unit_mem] with y hy
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) (abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩))).trans (by simp)

theorem interval_rescale {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    (∫ x in Set.Ioo a b, f x) = (b-a) * ∫ x, f (a+(b-a)*x) ∂unitMeasure := by
  have hl := sub_pos.mpr hab
  have himg : (fun x => a+(b-a)*x) '' Set.Ioo (0:ℝ) 1 = Set.Ioo a b := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨by linarith [mul_pos hl hu.1],by linarith [mul_lt_mul_of_pos_left hu.2 hl]⟩
    intro hx
    exact ⟨(x-a)/(b-a), ⟨div_pos (sub_pos.mpr hx.1) hl,
      (div_lt_one hl).mpr (by linarith [hx.2])⟩, by field_simp; ring⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul (f := fun x => a+(b-a)*x)
    (f' := fun _ => b-a) measurableSet_Ioo (fun x _ => by
      simpa using (((hasDerivAt_id x).const_mul (b-a)).const_add a).hasDerivWithinAt)
      (fun _ _ _ _ e => mul_left_cancel₀ hl.ne' (add_left_cancel e))]
  simp_rw [abs_of_pos hl, smul_eq_mul, integral_const_mul]
  rfl

theorem interval_moment {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) (n : ℕ) :
    (∫ x in Set.Ioo a b, ∫ y in Set.Ioo a b, |x-y|^n ∂unitMeasure ∂unitMeasure) =
      (b-a)^(n+2) * unitGap n := by
  have hs : Set.Ioo a b ⊆ Set.Ioo (0:ℝ) 1 := fun _ hx => ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩
  have hr : unitMeasure.restrict (Set.Ioo a b) = volume.restrict (Set.Ioo a b) := by
    rw [unitMeasure, Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hs]
  rw [hr, interval_rescale hab]
  have he (x y : ℝ) : |a+(b-a)*x-(a+(b-a)*y)|^n = (b-a)^n * |x-y|^n := by
    rw [show a+(b-a)*x-(a+(b-a)*y) = (b-a)*(x-y) by ring,
      abs_mul, abs_of_pos (sub_pos.mpr hab), mul_pow]
  simp_rw [interval_rescale hab, he, integral_const_mul]
  unfold unitGap
  ring

end SpectralPhaseTransitionGeneralizedHermiteLaw
