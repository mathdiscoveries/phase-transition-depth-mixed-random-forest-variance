/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.PairStep

/-!
# Continuation of a pair of points through one tree split
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {d : ℕ} {ω : List Bool → Fin d × ℝ} {ν : Measure ℝ}

theorem continued_child (hω : validTree ω) (k : Fin d → ℕ) (u : List Bool)
    (x y : Fin d → ℝ) (hx : x ∈ leaf ω u) (hy : y ∈ leaf ω u) (b : Bool) :
    let i := (ω u).1
    let v := (ω u).2
    continuedCell ν k (b::u) x y ω =
      (ENNReal.ofReal (boxVol ω u)⁻¹ *
        ∏ j ∈ Finset.univ.erase i, pairDepth ν (k j) (localPoint ω u x j,localPoint ω u y j)) *
      (if (if b then cutPoint ω u < x i else x i < cutPoint ω u) ∧
          (if b then cutPoint ω u < y i else y i < cutPoint ω u) then
        ENNReal.ofReal (sideLength b v)⁻¹ *
          pairDepth ν (k i) (localPoint ω (b::u) x i,localPoint ω (b::u) y i) else 0) := by
  dsimp only
  have hs := (sideLength_mem b (hω u)).1
  have ho : ∏ j ∈ Finset.univ.erase (ω u).1, pairDepth ν (k j)
      (localPoint ω (b::u) x j,localPoint ω (b::u) y j) =
      ∏ j ∈ Finset.univ.erase (ω u).1, pairDepth ν (k j) (localPoint ω u x j,localPoint ω u y j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hn := (Finset.mem_erase.mp hj).1
    cases b <;> simp [localPoint,nodeBox,cutBox,Function.update_of_ne hn]
  classical
  simp only [continuedCell,Set.indicator_apply,Set.mem_prod,child_mem hω,
    and_iff_right hx,and_iff_right hy]
  by_cases hb : (if b then cutPoint ω u < x (ω u).1 else x (ω u).1 < cutPoint ω u) ∧
      (if b then cutPoint ω u < y (ω u).1 else y (ω u).1 < cutPoint ω u)
  · rw [ite_eq_left hb,ite_eq_left hb,boxVol_child,mul_inv,ENNReal.ofReal_mul (by positivity),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (ω u).1),ho]
    ac_rfl
  · rw [ite_eq_right hb,ite_eq_right hb,mul_zero]

theorem continued_pair (hω : validTree ω) (k : Fin d → ℕ) (u : List Bool)
    (x y : Fin d → ℝ) (hx : x ∈ leaf ω u) (hy : y ∈ leaf ω u) :
    let i := (ω u).1
    continuedCell ν k (false::u) x y ω + continuedCell ν k (true::u) x y ω =
      (ENNReal.ofReal (boxVol ω u)⁻¹ *
        ∏ j ∈ Finset.univ.erase i, pairDepth ν (k j) (localPoint ω u x j,localPoint ω u y j)) *
      pairStep (pairDepth ν (k i)) (localPoint ω u x i,localPoint ω u y i) (ω u).2 := by
  obtain ⟨hl,hr,he,hf⟩ := child_coordinate hω u x
  obtain ⟨hl',hr',he',hf'⟩ := child_coordinate hω u y
  rw [continued_child hω k u x y hx hy false,continued_child hω k u x y hx hy true,← mul_add]
  simp only [sideLength,Bool.false_eq_true,↓reduceIte,hl,hr,he,hf,hl',hr',he',hf',pairStep]

end SpectralPhaseTransitionGeneralizedHermiteLaw
