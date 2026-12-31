/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Continuity
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Endpoint

/-!
# Restriction to the two endpoint intervals
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- Projection onto the complement of the central interval, acting on both endpoints at once. -/
noncomputable def corners (c : ℝ) : Lp ℂ 2 unitMeasure →L[ℂ] Lp ℂ 2 unitMeasure := by
  let S := (Set.Icc c (1-c))ᶜ
  have hm : MeasurableSet S := measurableSet_Icc.compl
  let F := fun h : Lp ℂ 2 unitMeasure => ((Lp.memLp h).indicator hm.nullMeasurableSet).toLp (S.indicator h)
  have he (h) : F h =ᵐ[unitMeasure] S.indicator h := ((Lp.memLp h).indicator hm.nullMeasurableSet).coeFn_toLp
  let L : Lp ℂ 2 unitMeasure →ₗ[ℂ] Lp ℂ 2 unitMeasure :=
    { toFun := F
      map_add' := by
        intro h g
        apply Lp.ext
        filter_upwards [he (h+g),Lp.coeFn_add h g, Lp.coeFn_add (F h) (F g),he h,he g]
          with x h₁ h₂ h₃ h₄ h₅
        rw [h₁,h₃,Pi.add_apply,h₄,h₅]
        by_cases hx : x ∈ S <;> simp only [Set.indicator,hx,ite_true,ite_false,h₂,Pi.add_apply,zero_add]
      map_smul' := by
        intro a h
        apply Lp.ext
        filter_upwards [he (a • h),Lp.coeFn_smul a h,Lp.coeFn_smul a (F h),he h]
          with x h₁ h₂ h₃ h₄
        change F (a • h) x = (a • F h : Lp ℂ 2 unitMeasure) x
        by_cases hx : x ∈ S <;> simp [h₁,h₂,h₃,h₄,hx] }
  refine L.mkContinuous 1 (fun h => ?_)
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  change ∀ᵐ x ∂unitMeasure, ‖F h x‖ ≤ ‖h x‖
  filter_upwards [he h] with x hx
  by_cases hs : x ∈ S <;> simp [hx,hs]

theorem corners_rep (c : ℝ) (h : Lp ℂ 2 unitMeasure) :
    corners c h =ᵐ[unitMeasure] (Set.Icc c (1-c))ᶜ.indicator h :=
  ((Lp.memLp h).indicator measurableSet_Icc.compl.nullMeasurableSet).coeFn_toLp

theorem corners_le (c : ℝ) (h : Lp ℂ 2 unitMeasure) : ‖corners c h‖ ≤ ‖h‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [corners_rep c h] with x hx
  rw [hx]
  by_cases hs : x ∈ Set.Icc c (1-c) <;> simp [hs]

/-- If the split avoids the endpoints, only one child can reach an outer interval from a
given input and that input is already in a larger outer interval. -/
theorem corner_preimages {δ d v y : ℝ} (hδ : 0 < δ) (hd : 0 < d) (hd' : d ≤ 1/2)
    (hv : v ∈ Set.Icc δ (1-δ)) (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    let W := fun c => (Set.Icc c (1-c))ᶜ.indicator (fun _ => (1:ℝ≥0∞))
    W (δ*d) (v*y) + W (δ*d) (v+(1-v)*y) ≤ W d y := by
  have hl : ¬ v*y ∈ (Set.Icc (δ*d) (1-δ*d))ᶜ ∨ y < d := by
    by_cases h : y < d
    · exact Or.inr h
    left
    apply not_not.mpr
    exact ⟨mul_le_mul hv.1 (le_of_not_gt h) hd.le (hδ.trans_le hv.1).le,
      by nlinarith [hv.1,hv.2,hy.2]⟩
  have hr : ¬ v+(1-v)*y ∈ (Set.Icc (δ*d) (1-δ*d))ᶜ ∨ 1-d < y := by
    by_cases h : 1-d < y
    · exact Or.inr h
    left
    apply not_not.mpr
    exact ⟨by nlinarith [hv.1,hv.2,hy.1], by
      have := mul_le_mul (show δ ≤ 1-v by linarith [hv.2])
        (show d ≤ 1-y by linarith) hd.le (by linarith [hv.2])
      nlinarith⟩
  dsimp only
  rcases hl with hl|hl <;> rcases hr with hr|hr
  · simp only [Set.indicator_of_notMem hl,Set.indicator_of_notMem hr,zero_add,zero_le]
  · rw [Set.indicator_of_notMem hl,zero_add,Set.indicator_of_mem
      (show y ∈ (Set.Icc d (1-d))ᶜ from fun h => hr.not_ge h.2)]
    unfold Set.indicator; split <;> simp
  · rw [Set.indicator_of_notMem hr,add_zero,Set.indicator_of_mem
      (show y ∈ (Set.Icc d (1-d))ᶜ from fun h => hl.not_ge h.1)]
    unfold Set.indicator; split <;> simp
  · linarith

end SpectralPhaseTransitionGeneralizedHermiteLaw
