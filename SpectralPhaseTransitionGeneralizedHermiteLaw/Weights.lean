/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Supersolution
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Resample

/-!
# Products of transfer weights along a cell
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {d : ℕ}

/-- Unit-interval coordinate inside a node, also defined off the node. -/
noncomputable def localPoint (ω : List Bool → Fin d × ℝ) (u : List Bool) (x : Fin d → ℝ) (i : Fin d) :=
  (x i - (nodeBox ω u).1 i) / ((nodeBox ω u).2 i - (nodeBox ω u).1 i)

/-- The inverse square root of cell volume times a product of one-coordinate weights. -/
noncomputable def cellWeight (w : ℝ → ℝ) (ω : List Bool → Fin d × ℝ) (u : List Bool)
    (x : Fin d → ℝ) : ℝ≥0∞ :=
  (leaf ω u).indicator (fun x => ENNReal.ofReal (√(boxVol ω u))⁻¹ *
    ∏ i, ENNReal.ofReal (w (localPoint ω u x i))) x

theorem cellWeight_measurable {w : ℝ → ℝ} (hw : Measurable w) (u : List Bool) :
    Measurable fun p : (List Bool → Fin d × ℝ) × (Fin d → ℝ) => cellWeight w p.1 u p.2 := by
  have hb : Measurable fun p : (List Bool → Fin d × ℝ) × (Fin d → ℝ) => nodeBox p.1 u :=
    (measurable_nodeBox u).comp measurable_fst
  have hv : Measurable fun p : (List Bool → Fin d × ℝ) × (Fin d → ℝ) => boxVol p.1 u :=
    Finset.measurable_fun_prod _ fun i _ =>
      ((measurable_pi_apply i).comp hb.snd).sub ((measurable_pi_apply i).comp hb.fst)
  have hp (i : Fin d) : Measurable fun p : (List Bool → Fin d × ℝ) × (Fin d → ℝ) =>
      localPoint p.1 u p.2 i :=
    (((measurable_pi_apply i).comp measurable_snd).sub ((measurable_pi_apply i).comp hb.fst)).div
      (((measurable_pi_apply i).comp hb.snd).sub ((measurable_pi_apply i).comp hb.fst))
  exact (hv.sqrt.inv.ennreal_ofReal.mul (Finset.measurable_fun_prod _ fun i _ =>
    (hw.comp (hp i)).ennreal_ofReal)).indicator (measurable_leaf_family u)

theorem child_coordinate {ω : List Bool → Fin d × ℝ} (hω : validTree ω) (u : List Bool)
    (x : Fin d → ℝ) :
    let i := (ω u).1
    let v := (ω u).2
    let y := localPoint ω u x i
    localPoint ω (false::u) x i = y/v ∧ localPoint ω (true::u) x i = (y-v)/(1-v) ∧
    (x i < cutPoint ω u ↔ y < v) ∧ (cutPoint ω u < x i ↔ v < y) := by
  have hl := sub_pos.mpr (box_bounds hω u (ω u).1).2.1
  have hv := (hω u).1
  have hr := sub_pos.mpr (hω u).2
  simp only [localPoint,nodeBox,cutBox,Function.update_self,Bool.false_eq_true,↓reduceIte,cutPoint,
    div_lt_iff₀ hl,lt_div_iff₀ hl]
  refine ⟨?_,?_,by constructor <;> intro <;> linarith,by constructor <;> intro <;> linarith⟩
  · rw [add_sub_cancel_left]
    field_simp
  · rw [show (nodeBox ω u).2 (ω u).1 - ((nodeBox ω u).1 (ω u).1 +
        (ω u).2 * ((nodeBox ω u).2 (ω u).1 - (nodeBox ω u).1 (ω u).1)) =
      (1-(ω u).2) * ((nodeBox ω u).2 (ω u).1 - (nodeBox ω u).1 (ω u).1) by ring]
    field_simp
    ring


theorem child_weight {ω : List Bool → Fin d × ℝ} (hω : validTree ω) (u : List Bool)
    (x : Fin d → ℝ) (hx : x ∈ leaf ω u) (w : ℝ → ℝ) (b : Bool) :
    let i := (ω u).1
    let v := (ω u).2
    cellWeight w ω (b::u) x =
      (ENNReal.ofReal (√(boxVol ω u))⁻¹ *
        ∏ j ∈ Finset.univ.erase i, ENNReal.ofReal (w (localPoint ω u x j))) *
      ENNReal.ofReal (if (if b then cutPoint ω u < x i else x i < cutPoint ω u) then
        (√(sideLength b v))⁻¹ * w (localPoint ω (b::u) x i) else 0) := by
  dsimp only
  have hs := (sideLength_mem b (hω u)).1
  have ho : ∏ j ∈ Finset.univ.erase (ω u).1, ENNReal.ofReal (w (localPoint ω (b::u) x j)) =
      ∏ j ∈ Finset.univ.erase (ω u).1, ENNReal.ofReal (w (localPoint ω u x j)) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hn := (Finset.mem_erase.mp hj).1
    cases b <;> simp [localPoint,nodeBox,cutBox,Function.update_of_ne hn]
  classical
  rw [cellWeight,Set.indicator_apply,child_mem hω,and_iff_right hx]
  by_cases hb : (if b then cutPoint ω u < x (ω u).1 else x (ω u).1 < cutPoint ω u)
  · rw [ite_eq_left hb,ite_eq_left hb]
    rw [boxVol_child,Real.sqrt_mul hs.le,mul_inv,ENNReal.ofReal_mul (by positivity),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (ω u).1),ho,ENNReal.ofReal_mul (by positivity)]
    ac_rfl
  · rw [ite_eq_right hb,ite_eq_right hb,ENNReal.ofReal_zero,mul_zero]

theorem weights_pair {ω : List Bool → Fin d × ℝ} (hω : validTree ω) (u : List Bool)
    (x : Fin d → ℝ) (hx : x ∈ leaf ω u) {w : ℝ → ℝ} (hw : ∀ y, 1 ≤ w y) :
    cellWeight w ω (false::u) x + cellWeight w ω (true::u) x =
      (ENNReal.ofReal (√(boxVol ω u))⁻¹ *
        ∏ j ∈ Finset.univ.erase (ω u).1, ENNReal.ofReal (w (localPoint ω u x j))) *
      ENNReal.ofReal (weightStep w (localPoint ω u x (ω u).1) (ω u).2) := by
  obtain ⟨hl,hr,he,hf⟩ := child_coordinate hω u x
  rw [child_weight hω u x hx w false,child_weight hω u x hx w true,← mul_add]
  simp only [sideLength,Bool.false_eq_true,↓reduceIte,hl,hr,he,hf,weightStep]
  have hn (z) := zero_le_one.trans (hw z)
  rw [ENNReal.ofReal_add]
  all_goals split <;> first | exact mul_nonneg (by positivity) (hn _) | exact le_rfl

end SpectralPhaseTransitionGeneralizedHermiteLaw
