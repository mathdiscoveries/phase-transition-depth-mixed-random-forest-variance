/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.CutMultiplier
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Norm decay between two compact factors
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


local notation "E" => Lp ℂ 2 unitMeasure
local notation "Op" => (E →L[ℂ] E)
open Bornology

/-- First compactness step in the oscillatory estimate, at a fixed input. -/
theorem weak_compact_limit {f : ℝ → E} {K : Set E} (hc : IsCompact K)
    (hf : ∀ t, f t ∈ K)
    (hw : ∀ y : E, Tendsto (fun t => inner ℂ y (f t)) (cobounded ℝ) (𝓝 0)) :
    Tendsto f (cobounded ℝ) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  suffices ∀ᶠ t in cobounded ℝ, f t ∈ K → dist (f t) 0 < ε from
    this.mono fun t ht => ht (hf t)
  refine hc.induction_on (p := fun s => ∀ᶠ t in cobounded ℝ, f t ∈ s → dist (f t) 0 < ε)
    (by simp) (fun _ _ h h' => h'.mono fun _ ht hx => ht (h hx)) ?_ ?_
  · intro s u hs hu
    filter_upwards [hs,hu] with t ht ht'
    exact fun h => h.elim ht ht'
  intro y _
  by_cases hy : y = 0
  · subst y
    exact ⟨Metric.ball 0 ε,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hε),
      Eventually.of_forall fun _ h => h⟩
  let r := ‖inner ℂ y y‖ / 2
  have h : 0 < ‖inner ℂ y y‖ := norm_pos_iff.mpr (inner_self_ne_zero.mpr hy)
  have hh : ∀ᶠ x in 𝓝 y, r < ‖inner ℂ y x‖ :=
    (continuous_const.inner continuous_id).norm.continuousAt.eventually
      (lt_mem_nhds (half_lt_self h))
  refine ⟨_,mem_nhdsWithin_of_mem_nhds hh,?_⟩
  filter_upwards [(hw y).norm.eventually (gt_mem_nhds
    (show ‖(0:ℂ)‖ < r by rw [norm_zero]; exact half_pos h))] with t ht
  exact fun ht' => False.elim (lt_asymm ht ht')

/-- The second compact operator makes the decay uniform on the unit ball. -/
theorem compact_oscillation {L R : Op} (hl : IsCompactOperator L) (hr : IsCompactOperator R)
    {W : ℝ → Op} (hn : ∀ t, ‖W t‖ ≤ 1)
    (hw : ∀ y x : E, Tendsto (fun t => inner ℂ y (W t x)) (cobounded ℝ) (𝓝 0)) :
    Tendsto (fun t => L * W t * R) (cobounded ℝ) (𝓝 0) := by
  have h (x : E) : Tendsto (fun t => L (W t x)) (cobounded ℝ) (𝓝 0) := by
    obtain ⟨K,hc,hk⟩ := hl.image_closedBall_subset_compact ‖x‖
    refine weak_compact_limit hc ?_ ?_
    swap
    · intro y
      exact (hw (ContinuousLinearMap.adjoint L y) x).congr'
        (Eventually.of_forall fun t => ContinuousLinearMap.adjoint_inner_left L (W t x) y)
    intro t
    refine hk ⟨W t x,?_,rfl⟩
    simp only [Metric.mem_closedBall,dist_zero_right]
    exact (W t).le_opNorm x |>.trans (mul_le_of_le_one_left (norm_nonneg _) (hn t))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hc,hk⟩ := hr.image_closedBall_subset_compact 1
  suffices ∀ᶠ t in cobounded ℝ, ∀ x ∈ K, ‖L (W t x)‖ ≤ ε / 2 by
    filter_upwards [this] with t ht
    rw [dist_zero_right]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le ?_)
      (half_lt_self hε)
    intro x hx
    exact ht _ (hk ⟨x,by simpa using hx.le,rfl⟩)
  refine hc.induction_on (p := fun s =>
      ∀ᶠ t in cobounded ℝ, ∀ x ∈ s, ‖L (W t x)‖ ≤ ε / 2) (by simp)
    (fun _ _ h h' => h'.mono fun _ ht x hx => ht x (h hx)) ?_ ?_
  · intro s u hs hu
    filter_upwards [hs,hu] with t ht ht' x hx
    exact hx.elim (ht x) (ht' x)
  intro x _
  have hx : ∀ᶠ y in 𝓝 x, ‖L‖ * ‖y-x‖ < ε / 4 :=
    (show Continuous (fun y : E => ‖L‖ * ‖y-x‖) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simp; positivity))
  refine ⟨_,mem_nhdsWithin_of_mem_nhds hx,?_⟩
  filter_upwards [(h x).norm.eventually (gt_mem_nhds
    (show ‖(0:E)‖ < ε/4 by rw [norm_zero]; positivity))] with t ht y hy
  have hy' : ‖L‖ * ‖y-x‖ < ε / 4 := hy
  apply (norm_le_norm_sub_add _ (L (W t x))).trans
  rw [← map_sub,← map_sub]
  have hb := (L.le_opNorm (W t (y-x))).trans (mul_le_mul_of_nonneg_left
    (((W t).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hn t))) (norm_nonneg _))
  linarith


end SpectralPhaseTransitionGeneralizedHermiteLaw
