/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Forest

/-!
# Coordinate symmetry of the open-box kernel
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


variable {d : ℕ} {x y x' y' : Fin d → ℝ}

/-- Ties on a cut stay outside the two child interiors. -/
theorem cell_swap (ω : List Bool → Fin d × ℝ) (w : List Bool)
    (h : ∀ i, (x' i = x i ∧ y' i = y i) ∨ (x' i = y i ∧ y' i = x i)) :
    cellKernel ω w (x',y') = cellKernel ω w (x,y) := by
  have he : (x',y') ∈ leaf ω w ×ˢ leaf ω w ↔ (x,y) ∈ leaf ω w ×ˢ leaf ω w := by
    simp only [Set.mem_prod,leaf,Set.mem_pi,Set.mem_univ,forall_true_left,← forall_and]
    apply forall_congr'
    intro i
    rcases h i with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rw [hx,hy]
    · rw [hx,hy,and_comm]
  classical
  simp only [cellKernel,Set.indicator,he]

theorem forest_swap [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν] (D : ℕ)
    (h : ∀ i, (x' i = x i ∧ y' i = y i) ∨ (x' i = y i ∧ y' i = x i)) :
    forestKernel d ν D x' y' = forestKernel d ν D x y := by
  unfold forestKernel treeKernel
  simp_rw [cell_swap _ _ h]


end SpectralPhaseTransitionGeneralizedHermiteLaw
