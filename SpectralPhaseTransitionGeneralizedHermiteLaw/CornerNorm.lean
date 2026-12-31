/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Corners

/-!
# One-step control of the endpoint projection
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem corner_energy (t : ℝ) (h : Lp ℂ 2 unitMeasure)
    {δ d v : ℝ} (hδ : 0 < δ) (hd : 0 < d) (hd' : d ≤ 1/2)
    (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    ∫⁻ x, ‖(Set.Icc (δ*d) (1-δ*d))ᶜ.indicator (fun x => branchValue t h x v) x‖ₑ ^ 2
      ∂unitMeasure ≤
      (‖corners d h‖ₑ + (Set.Icc δ (1-δ))ᶜ.indicator (fun _ => 2*‖h‖ₑ) v)^2 := by
  by_cases hvc : v ∈ Set.Icc δ (1-δ)
  · rw [Set.indicator_of_notMem (not_not.mpr hvc),add_zero,← lintegral_norm_sq]
    let W := fun c : ℝ => (Set.Icc c (1-c))ᶜ.indicator (fun _ => (1:ℝ≥0∞))
    have eq (x) : ‖(Set.Icc (δ*d) (1-δ*d))ᶜ.indicator (fun x => branchValue t h x v) x‖ₑ ^ 2 =
        W (δ*d) x * ‖branchValue t h x v‖ₑ ^ 2 := by
      by_cases hx : x ∈ Set.Icc (δ*d) (1-δ*d) <;> simp [W,hx]
    simp_rw [eq]
    rw [weighted_branch t hv h _ (measurable_const.indicator measurableSet_Icc.compl)]
    apply lintegral_mono_ae
    filter_upwards [ae_unit_mem,corners_rep d h] with y hy hr
    refine (mul_le_mul_left (corner_preimages hδ hd hd' hvc hy) _).trans_eq ?_
    rw [hr]
    by_cases hx : y ∈ Set.Icc d (1-d) <;> simp [hx]
  · rw [Set.indicator_of_mem (Set.mem_compl hvc)]
    have he := weighted_branch t hv h (fun _ => 1) measurable_const
    simp only [one_mul, one_add_one_eq_two] at he
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_norm_sq] at he
    refine le_trans (b := ∫⁻ x, ‖branchValue t h x v‖ₑ ^ 2 ∂unitMeasure) ?_ ?_
    · apply lintegral_mono
      intro x
      by_cases hx : x ∈ Set.Icc (δ*d) (1-δ*d) <;> simp [hx]
    · rw [he]
      refine le_trans ?_ (pow_le_pow_left' le_add_self 2)
      rw [mul_pow]
      exact mul_le_mul_left (by norm_num : (2:ℝ≥0∞) ≤ 2^2) _


theorem corner_step {m : Measure ℝ} [IsFiniteMeasure m] (hm : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1)
    (t : ℝ) {δ d : ℝ} (hδ : 0 < δ) (hd : 0 < d) (hd' : d ≤ 1/2)
    (h : Lp ℂ 2 unitMeasure) :
    ‖corners (δ*d) (transferOp t m h)‖ ≤ m.real Set.univ * ‖corners d h‖ +
      2 * m.real (Set.Icc δ (1-δ))ᶜ * ‖h‖ := by
  let S := (Set.Icc (δ*d) (1-δ*d))ᶜ
  let F := fun x v => S.indicator (fun x => branchValue t h x v) x
  have hF : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F Set.indicator
    exact Measurable.ite (measurable_fst measurableSet_Icc.compl) (branch_joint t h) measurable_const
  have hg : corners (δ*d) (transferOp t m h) =ᵐ[unitMeasure] fun x => ∫ v, F x v ∂m := by
    filter_upwards [corners_rep (δ*d) (transferOp t m h),
      (transferOp_spec (m := m) (ae_iff.mp hm) t h).2] with x hx hy
    change _ = S.indicator _ x at hx
    rw [hx]
    by_cases hs : x ∈ S <;> simp [F,hs,hy]
  have hu := average_norm_lintegral hF hg (hm.mono fun v hv => corner_energy t h hδ hd hd' hv)
  rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator measurableSet_Icc.compl,
    setLIntegral_const] at hu
  have ht := ENNReal.toReal_mono (by finiteness) hu
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at ht
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofNat,toReal_enorm] at ht
  unfold Measure.real
  linarith

end SpectralPhaseTransitionGeneralizedHermiteLaw
