/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.PathVolume

/-!
# Resampling a node independently of its ancestors
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- Refresh one coordinate of an iid tree. -/
theorem resample_law {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (w : List Bool) :
    MeasurePreserving (fun p : (List Bool → X) × X => Function.update p.1 w p.2)
      ((Measure.infinitePi fun _ : List Bool => μ).prod μ) (Measure.infinitePi fun _ => μ) := by
  let F := fun p : (List Bool → X) × X => Function.update p.1 w p.2
  have hm : Measurable F := by
    apply Measurable.of_eval
    intro i
    by_cases he : i = w
    · subst i; simp [F]; exact measurable_snd
    · simpa [F, Function.comp_def,Function.update_of_ne he] using (measurable_pi_apply i).comp
        (measurable_fst (α := List Bool → X) (β := X))
  refine ⟨hm,Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  have he : F ⁻¹' Set.pi (↑s) t =
      Set.pi (↑(s.erase w)) t ×ˢ (if w ∈ s then t w else Set.univ) := by
    ext p
    constructor
    · intro h
      refine ⟨fun i hi => ?_,?_⟩
      · obtain ⟨hn,his⟩ := Finset.mem_erase.mp hi
        simpa [F,Function.update_of_ne hn] using h i his
      split_ifs with hw
      · simpa [F] using h w hw
      exact Set.mem_univ _
    · rintro ⟨h,h'⟩ i hi
      by_cases hn : i = w
      · subst i; simpa [F,show w ∈ s from hi] using h'
      · simpa [F,Function.update_of_ne hn] using h i (Finset.mem_erase.mpr ⟨hn,hi⟩)
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i),he,
    Measure.prod_prod,Measure.infinitePi_pi _ (fun i _ => ht _),mul_comm]
  split_ifs with hw
  · exact Finset.mul_prod_erase s (fun i => μ (t i)) hw
  · simp [Finset.erase_eq_of_notMem hw]

theorem nodeBox_update {d : ℕ} (ω : List Bool → Fin d × ℝ) (w u : List Bool)
    (a : Fin d × ℝ) (h : u.length ≤ w.length) :
    nodeBox (Function.update ω w a) u = nodeBox ω u := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    have hu : u ≠ w := by rintro rfl; simp at h
    rw [nodeBox,nodeBox, Function.update_of_ne hu, ih (by simp at h; omega)]

theorem valid_update {d : ℕ} {ω : List Bool → Fin d × ℝ} (hω : validTree ω) (w : List Bool)
    {a : Fin d × ℝ} (ha : a.2 ∈ Set.Ioo (0:ℝ) 1) : validTree (Function.update ω w a) := by
  intro i
  by_cases h : i = w
  · simpa [h] using ha
  · simpa [Function.update_of_ne h] using hω i

end SpectralPhaseTransitionGeneralizedHermiteLaw
