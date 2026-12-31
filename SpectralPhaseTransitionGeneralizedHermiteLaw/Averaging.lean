/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import SpectralPhaseTransitionGeneralizedHermiteLaw.KernelNorm

/-!
# Taking expectations of kernels with uniformly bounded squared integrals
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {P : Measure Y} [IsProbabilityMeasure P]

theorem joint_memLp {F : Y → X → ℝ} (hm : Measurable (Function.uncurry F))
    (hf : ∀ y, MemLp (F y) 2 μ) {C : ℝ} (hc : ∀ᵐ y ∂P, ∫ x, F y x ^ 2 ∂μ ≤ C) :
    MemLp (Function.uncurry F) 2 (P.prod μ) := by
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have hs := (hm.pow_const 2).aestronglyMeasurable (μ := P.prod μ)
  refine (integrable_prod_iff hs).mpr ⟨Eventually.of_forall fun y => (hf y).integrable_sq, ?_⟩
  apply Integrable.of_bound hs.norm.integral_prod_right' C
  filter_upwards [hc] with y hy
  simp only [Real.norm_eq_abs, abs_pow, sq_abs]
  rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact hy

theorem mean_memLp {F : Y → X → ℝ} (hf : MemLp (Function.uncurry F) 2 (P.prod μ))
    {C : ℝ} (hc : ∀ᵐ y ∂P, ∫ x, F y x ^ 2 ∂μ ≤ C) :
    MemLp (fun x => ∫ y, F y x ∂P) 2 μ ∧ (∫ x, (∫ y, F y x ∂P) ^ 2 ∂μ) ≤ C := by
  have hm : AEStronglyMeasurable (fun x => ∫ y, F y x ∂P) μ :=
    hf.aestronglyMeasurable.prod_swap.integral_prod_right'
  have hi : Integrable (fun x => ∫ y, F y x ^ 2 ∂P) μ := hf.integrable_sq.integral_prod_right
  have he : ∀ᵐ x ∂μ, (∫ y, F y x ∂P)^2 ≤ ∫ y, F y x ^ 2 ∂P := by
    filter_upwards [hf.integrable_sq.prod_left_ae, hf.aestronglyMeasurable.prodMk_right] with x hx hm'
    have hs : MemLp (fun y => F y x) 2 P := (memLp_two_iff_integrable_sq hm').mpr hx
    exact sub_nonneg.mp ((variance_eq_sub hs) ▸ variance_nonneg _ _)
  have hsq : Integrable (fun x => (∫ y, F y x ∂P)^2) μ := by
    refine hi.mono' ((hm.aemeasurable.pow_const 2).aestronglyMeasurable) ?_
    filter_upwards [he] with x hx
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hsq, (integral_mono_ae hsq hi he).trans ?_⟩
  rw [integral_integral_swap (f := fun x y => F y x ^ 2) hf.integrable_sq.swap]
  have hj : Integrable (fun y => ∫ x, F y x ^ 2 ∂μ) P := hf.integrable_sq.integral_prod_left
  simpa using integral_mono_ae hj (integrable_const C) hc

theorem test_indicator {s : Set X} (hs : MeasurableSet s) (g : Lp ℝ 2 μ) :
    inner ℝ (classOf μ (s.indicator fun _ => (1:ℝ))) g = ∫ x in s, g x ∂μ := by
  rw [row_inner ((memLp_const _).indicator hs.nullMeasurableSet), ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ s <;> simp [h]

theorem mean_kernel_rep {F : Y → X × X → ℝ}
    (hf : MemLp (Function.uncurry F) 2 (P.prod (μ.prod μ)))
    (hmean : MemLp (fun p => ∫ y, F y p ∂P) 2 (μ.prod μ))
    (h : Lp ℝ 2 μ) {U : Y → Lp ℝ 2 μ} (hu : Integrable U P)
    (hrep : ∀ᵐ y ∂P, U y =ᵐ[μ] fun x => ∫ z, F y (x,z) * h z ∂μ) :
    ⇑(∫ y, U y ∂P) =ᵐ[μ] fun x => ∫ z, (∫ y, F y (x,z) ∂P) * h z ∂μ := by
  have hh : MemLp (fun p : X × X => h p.2) 2 (μ.prod μ) := (Lp.memLp h).comp_snd μ
  have hi := hmean.integrable_mul hh
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp _).integrable one_le_two) hi.integral_prod_left
  intro s hs _
  let G := fun p : X × X => (s.indicator fun _ => (1:ℝ)) p.1 * h p.2
  have hg : MemLp G 2 (μ.prod μ) := by
    apply hh.mono
    · exact ((measurable_const.indicator hs).comp measurable_fst).mul
        ((Lp.stronglyMeasurable h).measurable.comp measurable_snd) |>.aestronglyMeasurable
    filter_upwards with p
    by_cases he : p.1 ∈ s <;> simp [G,he]
  have hj : Integrable (fun p : Y × X × X => F p.1 p.2 * G p.2) (P.prod (μ.prod μ)) :=
    hf.integrable_mul (hg.comp_snd P)
  have hpair (f : X × X → ℝ) (hi : Integrable (fun p => f p * G p) (μ.prod μ)) :
      (∫ p, f p * G p ∂μ.prod μ) = ∫ x in s, ∫ z, f (x,z) * h z ∂μ ∂μ := by
    rw [integral_prod _ hi, ← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ s <;> simp [G,hx]
  simp only [Pi.mul_apply]
  rw [← test_indicator hs, ← integral_inner hu, ← hpair _ (hmean.integrable_mul hg)]
  calc
    _ = ∫ y, ∫ p, F y p * G p ∂μ.prod μ ∂P := by
      apply integral_congr_ae
      filter_upwards [hrep,hj.prod_right_ae] with y hy hy'
      rw [test_indicator hs, hpair (F y) hy']
      exact integral_congr_ae (hy.filter_mono (ae_mono Measure.restrict_le_self))
    _ = _ := by
      rw [integral_integral_swap (f := fun y p => F y p * G p) hj]
      simp_rw [integral_mul_const]

end SpectralPhaseTransitionGeneralizedHermiteLaw
