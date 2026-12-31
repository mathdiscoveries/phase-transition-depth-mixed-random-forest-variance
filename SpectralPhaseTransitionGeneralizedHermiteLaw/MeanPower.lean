/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.AxisMean

/-!
# Integrating an iterated coordinate average as a power
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {d : ℕ} [NeZero d] {f : (Fin d → ℕ) → ℝ≥0∞}

theorem axisMean_finite (hf : ∀ k, f k ≠ ∞) (D : ℕ) (k : Fin d → ℕ) :
    axisMean f D k ≠ ∞ := by
  induction D generalizing k with
  | zero => exact hf k
  | succ D ih =>
    rw [axisMean]
    exact ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top (ih _)
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast NeZero.ne d))

theorem axisMean_succ_complex (hf : ∀ k, f k ≠ ∞) (D : ℕ) (k : Fin d → ℕ) :
    ((axisMean f (D+1) k).toReal : ℂ) =
      (∑ i, ((axisMean f D (bump k i)).toReal : ℂ)) / (d:ℂ) := by
  rw [axisMean,ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (axisMean_finite hf D _)
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast NeZero.ne d)))]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv,Finset.sum_mul]

/-- Each increment of the count vector multiplies the integrand by an axis-specific
factor. The mean over D consecutive increments produces the D-th power of the mean factor. -/
theorem axisMean_power {X : Type} [MeasurableSpace X] {μ : Measure X}
    (F : (Fin d → ℕ) → X → ℂ) (Z : Fin d → X → ℂ) (A : X → ℂ)
    (hf : ∀ k, f k ≠ ∞) (he : ∀ k, ((f k).toReal : ℂ) = ∫ x, F k x ∂μ)
    (hm : ∀ k i x, F (bump k i) x = F k x * Z i x)
    (ha : ∀ x, A x = (∑ i, Z i x) / (d:ℂ))
    (hi : ∀ k (n : ℕ), Integrable (fun x => F k x * (A x)^n) μ) (D : ℕ) (k : Fin d → ℕ) :
    ((axisMean f D k).toReal : ℂ) = ∫ x, F k x * (A x)^D ∂μ := by
  induction D generalizing k with
  | zero => simpa [axisMean] using he k
  | succ D ih =>
    rw [axisMean_succ_complex hf]
    simp_rw [ih]
    rw [← integral_finsetSum _ (fun i _ => hi (bump k i) D),← integral_div]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [hm,← Finset.sum_mul,← Finset.mul_sum,ha x,pow_succ]
    ring

end SpectralPhaseTransitionGeneralizedHermiteLaw
