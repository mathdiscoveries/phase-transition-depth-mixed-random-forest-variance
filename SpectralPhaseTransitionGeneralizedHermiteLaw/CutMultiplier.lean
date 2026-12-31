/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.OrderBounds
public import SpectralPhaseTransitionGeneralizedHermiteLaw.CentralCompact

/-!
# Spatial cutoffs and multiplication by phases
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


local notation "E" => Lp ℂ 2 unitMeasure
local notation "Op" => (E →L[ℂ] E)

theorem multiplier_exists (m : ℝ → ℂ) (hm : Measurable m) (hb : ∀ x, ‖m x‖ ≤ 1) :
    ∃ M : Op, ‖M‖ ≤ 1 ∧ ∀ h : E, M h =ᵐ[unitMeasure] fun x => m x * h x := by
  have hn (h : E) (x : ℝ) : ‖m x * h x‖ ≤ ‖h x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _)
  have hi (h : E) : MemLp (fun x => m x * h x) 2 unitMeasure :=
    (Lp.memLp h).mono (hm.mul (Lp.stronglyMeasurable h).measurable).aestronglyMeasurable
      (Eventually.of_forall (hn h))
  let F := fun h : E => (hi h).toLp _
  have he (h : E) : F h =ᵐ[unitMeasure] fun x => m x * h x := (hi h).coeFn_toLp
  let L : E →ₗ[ℂ] E :=
    { toFun := F
      map_add' := by
        intro h g
        apply Lp.ext
        filter_upwards [he (h+g),Lp.coeFn_add h g,Lp.coeFn_add (F h) (F g),he h,he g]
          with x h₁ h₂ h₃ h₄ h₅
        simp only [h₁,h₃,Pi.add_apply,h₄,h₅,h₂,mul_add]
      map_smul' := by
        intro a h
        apply Lp.ext
        filter_upwards [he (a • h),Lp.coeFn_smul a h,Lp.coeFn_smul a (F h),he h]
          with x h₁ h₂ h₃ h₄
        change F (a • h) x = (a • F h : E) x
        simp [h₁,h₂,h₃,h₄,mul_left_comm] }
  have hl (h : E) : ‖L h‖ ≤ 1 * ‖h‖ := by
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    change ∀ᵐ x ∂unitMeasure, ‖F h x‖ ≤ ‖h x‖
    filter_upwards [he h] with x hx
    exact (congrArg norm hx).le.trans (hn h x)
  exact ⟨L.mkContinuous 1 hl,ContinuousLinearMap.opNorm_le_bound _ zero_le_one hl,he⟩

theorem mask_exists {s : Set ℝ} (hs : MeasurableSet s) :
    ∃ M : Op, (∀ h : E, M h =ᵐ[unitMeasure] s.indicator h) ∧
      Controls M M ∧ Controls (1-M) (1-M) := by
  obtain ⟨M,_,he⟩ := multiplier_exists (s.indicator fun _ => (1:ℂ))
    (measurable_const.indicator hs) (fun x => by by_cases h : x ∈ s <;> simp [h])
  have hm (h : E) : M h =ᵐ[unitMeasure] s.indicator h := by
    filter_upwards [he h] with x hx
    by_cases ha : x ∈ s <;> simp [hx,ha]
  refine ⟨M,hm,?_,?_⟩
  · intro h g ha
    filter_upwards [ha,hm h,hm g] with x hx hy hz
    by_cases h' : x ∈ s <;> simp [hy,hz,h',hx]
  intro h g ha
  rw [sub_apply,sub_apply,one_apply_eq_self,one_apply_eq_self]
  filter_upwards [ha,hm h,hm g,Lp.coeFn_sub h (M h),Lp.coeFn_sub g (M g)] with x hx hy hz hu hv
  rw [hu,hv,Pi.sub_apply,Pi.sub_apply,hy,hz]
  by_cases h' : x ∈ s <;> simp [h',hx]

/-- The central projection is the input cutoff for the compact transfer. -/
theorem central_rep (c : ℝ) (h : E) :
    (1 - corners c : Op) h =ᵐ[unitMeasure] (Set.Icc c (1-c)).indicator h := by
  rw [sub_apply,one_apply_eq_self]
  filter_upwards [Lp.coeFn_sub h (corners c h), corners_rep c h] with x hx hy
  rw [hx,Pi.sub_apply,hy]
  by_cases hz : x ∈ Set.Icc c (1-c) <;> simp [hz]

theorem controls_central (c : ℝ) :
    Controls (1 - corners c) (1 - corners c) ∧ Controls (corners c) (corners c) := by
  constructor
  · intro h g ha
    filter_upwards [ha,central_rep c h,central_rep c g] with x hx hy hz
    rw [hy,hz]; by_cases h' : x ∈ Set.Icc c (1-c) <;> simp [h',hx]
  intro h g ha
  filter_upwards [ha,corners_rep c h,corners_rep c g] with x hx hy hz
  rw [hy,hz]; by_cases h' : x ∈ Set.Icc c (1-c) <;> simp [h',hx]


end SpectralPhaseTransitionGeneralizedHermiteLaw
