/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.PairStep

/-!
# Averaging the counts of uniformly chosen coordinates
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {d : ℕ}

/-- Mean of a function of split counts after a given number of independent axis choices. -/
noncomputable def axisMean (f : (Fin d → ℕ) → ℝ≥0∞) : ℕ → (Fin d → ℕ) → ℝ≥0∞
  | 0 => f
  | D+1 => fun k => ∑ i, axisMean f D (bump k i) * (d:ℝ≥0∞)⁻¹

theorem measurable_axisMean {X : Type} [MeasurableSpace X] (f : (Fin d → ℕ) → X → ℝ≥0∞)
    (hf : ∀ k, Measurable (f k)) (D : ℕ) (k : Fin d → ℕ) :
    Measurable fun x => axisMean (fun m => f m x) D k := by
  induction D generalizing k with
  | zero => exact hf k
  | succ D ih =>
    simp only [axisMean]
    exact Finset.measurable_fun_sum _ fun i _ => (ih (bump k i)).mul measurable_const

theorem lintegral_axisMean {X : Type} [MeasurableSpace X] (μ : Measure X)
    (f : (Fin d → ℕ) → X → ℝ≥0∞) (hf : ∀ k, Measurable (f k)) (D : ℕ) (k : Fin d → ℕ) :
    ∫⁻ x, axisMean (fun m => f m x) D k ∂μ = axisMean (fun m => ∫⁻ x, f m x ∂μ) D k := by
  induction D generalizing k with
  | zero => rfl
  | succ D ih =>
    simp only [axisMean]
    rw [lintegral_finsetSum _ (f:=fun i x => axisMean (fun m => f m x) D (bump k i) * (d:ℝ≥0∞)⁻¹)
      (fun i _ => (measurable_axisMean f hf D (bump k i)).mul measurable_const)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [lintegral_mul_const _ (measurable_axisMean f hf D (bump k i)),ih]

theorem axisMean_mul (f : (Fin d → ℕ) → ℝ≥0∞) (D : ℕ) (k : Fin d → ℕ) (c : ℝ≥0∞) :
    axisMean f D k * c = axisMean (fun m => f m * c) D k := by
  induction D generalizing k with
  | zero => rfl
  | succ D ih =>
    rw [axisMean,axisMean,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_right_comm,ih]

theorem axisMean_pair (f g : (Fin d → ℕ) → ℝ≥0∞) (D E : ℕ) (k l : Fin d → ℕ) :
    axisMean f D k * axisMean g E l =
      axisMean (fun m => axisMean (fun n => f m * g n) E l) D k := by
  rw [axisMean_mul]
  congr 1
  funext m
  rw [mul_comm,axisMean_mul]
  simp only [mul_comm _ (f m)]

end SpectralPhaseTransitionGeneralizedHermiteLaw
