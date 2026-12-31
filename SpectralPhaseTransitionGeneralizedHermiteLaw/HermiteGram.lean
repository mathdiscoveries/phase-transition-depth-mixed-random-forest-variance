/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.HermiteNorm
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Unscale
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Price
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Triangularization of the limiting Gram matrix by generalized Hermite columns
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


/-- Real scaling of a monomial after separating the real and imaginary parities. -/
noncomputable def phaseScale (ν : Measure ℝ) (j : ℕ) : ℝ :=
  (-1) ^ (j / 2) * (√(gapConst ν)) ^ j

/-- Normalized Gaussian moments with the extra weight from the root of the fixed shift. -/
noncomputable def hermiteGram (ν : Measure ℝ) (k m : ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  Matrix.of fun i j =>
    gapConst ν ^ m / √(2 * Real.pi) * phaseScale ν i * phaseScale ν j *
      ∫ x : ℝ, x ^ (j : ℕ) * x ^ (i : ℕ) * (x ^ (2*m) * Real.exp (-x^2/2))

theorem phaseScale_sq {ν : Measure ℝ} (hc : 0 < gapConst ν) (i : ℕ) :
    phaseScale ν i ^ 2 = gapConst ν ^ i := by
  rw [phaseScale, mul_pow, pow_right_comm, pow_right_comm (√_), Real.sq_sqrt hc.le]
  norm_num

/-- Absorb the parity-dependent signs in the scaled Hermite coefficients. -/
theorem phaseScale_limitCoeff {ν : Measure ℝ} (hc : 0 < gapConst ν) (k m j : ℕ) :
    phaseScale ν j * limitCoeff ν k m j =
      phaseScale ν k * (genHermite k m).coeff j := by
  by_cases hj : k < j
  · have h := coeff_eq_zero_of_natDegree_lt ((hermite_monic k m).2.trans_lt hj)
    simp [limitCoeff, h]
  rw [limitCoeff]
  split_ifs with h
  · have h1 : k / 2 = j / 2 + (k-j) / 2 := by omega
    have h2 : (√(gapConst ν)) ^ k = (√(gapConst ν)) ^ j * gapConst ν ^ ((k-j) / 2) := by
      conv_lhs => rw [show k = j + 2 * ((k-j)/2) by omega]
      rw [pow_add, pow_mul, Real.sq_sqrt hc.le]
    rw [phaseScale, phaseScale, h1, h2, pow_add]
    ring
  · have he := hermite_expansion (k/2) (k%2) m (by omega)
    rw [show 2 * (k / 2) + k % 2 = k by omega] at he
    rw [he,finsetSum_coeff,Finset.sum_eq_zero, mul_zero,mul_zero]
    intro s _
    simp [show j ≠ 2*s+k%2 by omega]

theorem hermite_column {ν : Measure ℝ} (hc : 0 < gapConst ν)
    (k m : ℕ) (i l : Fin (k+1)) :
    (hermiteGram ν k m).mulVec (fun j => limitCoeff ν l m j) i =
      gapConst ν ^ m / √(2 * Real.pi) * phaseScale ν i * phaseScale ν l *
        ∫ x : ℝ, (genHermite l m).eval x * x ^ (i : ℕ) * (x ^ (2*m) * Real.exp (-x^2/2)) := by
  have hd : (genHermite l m).natDegree < k+1 := (hermite_monic l m).2.trans_lt l.isLt
  simp_rw [eval_eq_sum_range' hd, Finset.sum_mul]
  rw [integral_finsetSum]
  · rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    simp only [hermiteGram, Matrix.of_apply, mul_assoc, integral_const_mul]
    rw [mul_comm (∫ x : ℝ, _), ← mul_assoc (phaseScale ν j), phaseScale_limitCoeff hc]
    ring
  intro j _
  simpa only [eval_pow, eval_X, mul_assoc] using
    (integrable_poly_pair (X^j) (X^(i:ℕ)) m).const_mul ((genHermite l m).coeff j)

theorem hermite_column_lt {ν : Measure ℝ} (hc : 0 < gapConst ν)
    (k m : ℕ) (i l : Fin (k+1)) (hil : i < l) :
    (hermiteGram ν k m).mulVec (fun j => limitCoeff ν l m j) i = 0 := by
  rw [hermite_column hc, hermite_monomial _ _ _ hil, mul_zero]

theorem hermite_column_diag {ν : Measure ℝ} (hc : 0 < gapConst ν)
    (k m : ℕ) (l : Fin (k+1)) :
    (hermiteGram ν k m).mulVec (fun j => limitCoeff ν l m j) l =
      hermiteConst l m * gapConst ν ^ ((l:ℕ) + m) := by
  rw [hermite_column hc, hermite_top_moment, mul_assoc (_ / _), ← sq,
    phaseScale_sq hc, pow_add]
  field_simp

/-- Invertibility follows from all the lower-degree orthogonality identities at once. -/
theorem hermiteGram_det {ν : Measure ℝ} (hc : 0 < gapConst ν) (k m : ℕ) :
    (hermiteGram ν k m).det ≠ 0 := by
  let L : Matrix (Fin (k+1)) (Fin (k+1)) ℝ := Matrix.of fun j l => limitCoeff ν l m j
  have ht : (hermiteGram ν k m * L).IsLowerTriangular :=
    fun i l h => hermite_column_lt hc k m i l h
  have hn : (hermiteGram ν k m * L).det ≠ 0 := by
    apply ht.det_ne_zero_iff.mpr
    intro l
    change (hermiteGram ν k m).mulVec (fun j => limitCoeff ν l m j) l ≠ 0
    rw [hermite_column_diag hc]
    exact (mul_pos (hermiteConst_pos _ _) (pow_pos hc _)).ne'
  rw [Matrix.det_mul] at hn
  exact left_ne_zero_of_mul hn

end SpectralPhaseTransitionGeneralizedHermiteLaw
