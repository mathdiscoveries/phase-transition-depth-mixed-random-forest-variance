/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.ForestZero

/-!
# Measurable random boxes and the partition off the cutting hyperplanes
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {d : ℕ}

/-- All the node splits have their relative cut strictly inside the parent interval. -/
def validTree (ω : List Bool → Fin d × ℝ) : Prop :=
  ∀ w, (ω w).2 ∈ Set.Ioo (0:ℝ) 1

theorem validTree_ae [NeZero d] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂treeLaw d ν, validTree ω := by
  apply ae_all_iff.mpr
  intro w
  have hn : ∀ᵐ c ∂nodeLaw d ν, c.2 ∈ Set.Ioo (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae hν
  exact (measurePreserving_eval_infinitePi (fun _ : List Bool => nodeLaw d ν) w).quasiMeasurePreserving.ae hn

theorem measurable_nodeBox (w : List Bool) :
    Measurable (fun ω : List Bool → Fin d × ℝ => nodeBox ω w) := by
  induction w with
  | nil => exact measurable_const
  | cons b w ih =>
    have hm (j : Fin d) : Measurable (fun ω : List Bool → Fin d × ℝ =>
        (nodeBox ω w).1 j + (ω w).2 * ((nodeBox ω w).2 j - (nodeBox ω w).1 j)) :=
      ((measurable_pi_apply j).comp ih.fst).add (((measurable_pi_apply w).snd).mul
        (((measurable_pi_apply j).comp ih.snd).sub ((measurable_pi_apply j).comp ih.fst)))
    have hu (g : (List Bool → Fin d × ℝ) → (Fin d → ℝ)) (hg : Measurable g) :
        Measurable (fun ω => Function.update (g ω) (ω w).1
          ((nodeBox ω w).1 (ω w).1 + (ω w).2 * ((nodeBox ω w).2 (ω w).1 - (nodeBox ω w).1 (ω w).1))) := by
      apply Measurable.of_eval
      intro j
      convert Measurable.ite (measurableSet_eq_fun (measurable_const (a := j)) (measurable_pi_apply w).fst)
        (hm j) ((measurable_pi_apply j).comp hg) using 1
      funext ω
      simp only [Function.comp_apply, Function.update_apply]
      split_ifs with he
      · rw [he]
      · rfl
      · infer_instance
    cases b
    · exact ih.fst.prodMk (hu _ ih.snd)
    · exact (hu _ ih.fst).prodMk ih.snd

theorem measurable_leaf (ω : List Bool → Fin d × ℝ) (w : List Bool) :
    MeasurableSet (leaf ω w) := MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ioo

theorem measurable_leaf_family (w : List Bool) :
    MeasurableSet {p : (List Bool → Fin d × ℝ) × (Fin d → ℝ) | p.2 ∈ leaf p.1 w} := by
  have hm : Measurable (fun p : (List Bool → Fin d × ℝ) × (Fin d → ℝ) => nodeBox p.1 w) :=
    (measurable_nodeBox w).comp measurable_fst
  simp only [leaf, Set.mem_pi, Set.mem_univ, forall_true_left, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact (measurableSet_lt ((measurable_pi_apply i).comp hm.fst)
    ((measurable_pi_apply i).comp measurable_snd)).inter
    (measurableSet_lt ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply i).comp hm.snd))

variable {ω : List Bool → Fin d × ℝ}

/-- Absolute position of the split in its chosen coordinate. -/
noncomputable def cutPoint (ω : List Bool → Fin d × ℝ) (w : List Bool) : ℝ :=
  (nodeBox ω w).1 (ω w).1 + (ω w).2 * ((nodeBox ω w).2 (ω w).1 - (nodeBox ω w).1 (ω w).1)

theorem cut_inside (hω : validTree ω) (w : List Bool) :
    (nodeBox ω w).1 (ω w).1 < cutPoint ω w ∧ cutPoint ω w < (nodeBox ω w).2 (ω w).1 := by
  have hb (u : List Bool) : ∀ j, (nodeBox ω u).1 j < (nodeBox ω u).2 j := by
    induction u with
    | nil => exact fun _ => zero_lt_one
    | cons b u ih =>
      intro j
      obtain ⟨hl,hr⟩ := hω u
      have hv := sub_pos.mpr (ih (ω u).1)
      by_cases hj : j = (ω u).1
      · subst j
        cases b <;> simp only [nodeBox, cutBox, Bool.false_eq_true, ↓reduceIte, Function.update_self]
        · linarith [mul_pos hl hv]
        · linarith [mul_lt_mul_of_pos_right hr hv]
      · cases b <;> simpa [nodeBox, cutBox, Function.update_of_ne hj] using ih j
  have hv := sub_pos.mpr (hb w (ω w).1)
  obtain ⟨hl,hr⟩ := hω w
  unfold cutPoint
  constructor <;> linarith [mul_pos hl hv, mul_lt_mul_of_pos_right hr hv]

theorem child_mem (hω : validTree ω) (w : List Bool) (b : Bool) (x : Fin d → ℝ) :
    x ∈ leaf ω (b::w) ↔ x ∈ leaf ω w ∧
      (if b then cutPoint ω w < x (ω w).1 else x (ω w).1 < cutPoint ω w) := by
  obtain ⟨hl,hr⟩ := cut_inside hω w
  have he (j) (hj : j ≠ (ω w).1) : (nodeBox ω (b::w)).1 j = (nodeBox ω w).1 j ∧
      (nodeBox ω (b::w)).2 j = (nodeBox ω w).2 j := by
    cases b <;> simp [nodeBox, cutBox, Function.update_of_ne hj]
  simp only [leaf, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioo]
  constructor
  · intro h
    have hi := h (ω w).1
    cases b <;> simp only [nodeBox, cutBox, Bool.false_eq_true, ↓reduceIte, Function.update_self,
      cutPoint] at hi ⊢
    · refine ⟨fun j => ?_, hi.2⟩
      by_cases hj : j = (ω w).1
      · subst j; exact ⟨hi.1, hi.2.trans hr⟩
      · simpa [nodeBox, cutBox, Function.update_of_ne hj] using h j
    · refine ⟨fun j => ?_, hi.1⟩
      by_cases hj : j = (ω w).1
      · subst j; exact ⟨hl.trans hi.1, hi.2⟩
      · simpa [nodeBox, cutBox, Function.update_of_ne hj] using h j
  · rintro ⟨h,ht⟩ j
    by_cases hj : j = (ω w).1
    · subst j
      cases b <;> simp only [nodeBox, cutBox, Bool.false_eq_true, ↓reduceIte, Function.update_self] at ht ⊢
      · exact ⟨(h _).1,ht⟩
      · exact ⟨ht,(h _).2⟩
    rw [(he j hj).1,(he j hj).2]
    exact h j

theorem leaf_unique (hω : validTree ω) {u w : List Bool} (hl : u.length = w.length)
    {x : Fin d → ℝ} (hu : x ∈ leaf ω u) (hw : x ∈ leaf ω w) : u = w := by
  induction u generalizing w with
  | nil => cases w <;> simp_all
  | cons b u ih =>
    cases w with
    | nil => simp at hl
    | cons c w =>
      rw [child_mem hω] at hu hw
      obtain rfl := ih (by simpa using hl : u.length = w.length) hu.1 hw.1
      cases b <;> cases c <;> simp at hu hw ⊢ <;> linarith [hu.2,hw.2]

theorem leaf_cover (hω : validTree ω) (D : ℕ) :
    ∀ᵐ x ∂cube d, ∃ w : List Bool, w.length = D ∧ x ∈ leaf ω w := by
  have ht (w : List Bool) : ∀ᵐ x ∂cube d, x (ω w).1 ≠ cutPoint ω w := by
    have := isProbabilityMeasure_unit
    have h : NullSingletonClass unitMeasure := by unfold unitMeasure; infer_instance
    have he : ∀ᵐ y ∂unitMeasure, y ≠ cutPoint ω w := by simp [ae_iff]
    exact (measurePreserving_eval (fun _ : Fin d => unitMeasure) (ω w).1).quasiMeasurePreserving.ae he
  filter_upwards [ae_all_iff.mpr ht, ae_mem_root ω] with x hx hroot
  induction D with
  | zero => exact ⟨[],rfl,hroot⟩
  | succ D ih =>
    obtain ⟨w,hw,hm⟩ := ih
    rcases (hx w).lt_or_gt with h | h
    · exact ⟨false::w, by simp [hw], (child_mem hω _ _ _).mpr ⟨hm,h⟩⟩
    · exact ⟨true::w, by simp [hw], (child_mem hω _ _ _).mpr ⟨hm,h⟩⟩

theorem leaf_index {w : List Bool} {D : ℕ} (hw : w.length = D) :
    ∃ i : Fin D → Bool, List.ofFn i = w := by
  subst D
  exact ⟨w.get, List.ofFn_get w⟩

end SpectralPhaseTransitionGeneralizedHermiteLaw
