/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.RootFactor

/-!
# Unique coordinates in the rescaled root basis
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem affine_expansion {t u : ℝ} (ht : t ≠ 0) (hu : u ≠ 0) (A : ℝ)
    {k : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ k) :
    ∃! a : Fin (k+1) → ℝ, q =
      C u * ∑ j : Fin (k+1), C (a j) * (C t * (X-C A)) ^ (j : ℕ) := by
  let Y := C t * (X-C A)
  let Z := C t⁻¹ * X + C A
  have hy : Y.comp Z = X := by
    simp only [Y,Z,C_mul_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,
      ← mul_assoc,← map_mul,mul_inv_cancel₀ ht,map_one,one_mul]
  have hz : Z.comp Y = X := by
    simp only [Y,Z,add_comp,C_mul_comp,X_comp,C_comp,← mul_assoc,← map_mul,
      inv_mul_cancel₀ ht,map_one,one_mul,sub_add_cancel]
  let p := C u⁻¹ * q.comp Z
  have hd : p.natDegree < k+1 := by
    have hdZ : Z.natDegree ≤ 1 := by
      unfold Z
      exact natDegree_add_le _ _ |>.trans (max_le
        ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
    apply Nat.lt_succ_of_le
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_comp]
    simpa using Nat.mul_le_mul hq hdZ
  refine ⟨fun i => p.coeff i,?_,?_⟩
  · have he : p.comp Y = ∑ j : Fin (k+1), C (p.coeff j) * Y ^ (j : ℕ) := by
      rw [comp_eq_sum_left,← Polynomial.sum_fin _ (by simp) (degree_le_natDegree.trans_lt
        (by exact_mod_cast hd))]
    change q = C u * ∑ j : Fin (k+1), C (p.coeff j) * Y ^ (j : ℕ)
    rw [← he,show p = C u⁻¹ * q.comp Z from rfl,C_mul_comp,comp_assoc,hz,comp_X,← mul_assoc,
      ← map_mul,mul_inv_cancel₀ hu,map_one,one_mul]
  · intro b hb
    have he : p = ∑ j : Fin (k+1), C (b j) * X ^ (j : ℕ) := by
      unfold p
      change q = C u * ∑ j : Fin (k+1), C (b j) * Y ^ (j : ℕ) at hb
      simp only [hb,C_mul_comp,Polynomial.sum_comp,pow_comp,hy,← mul_assoc,← map_mul,
        inv_mul_cancel₀ hu,map_one,one_mul]
    funext i
    rw [he,finsetSum_coeff]
    simp [Fin.val_inj]

/-- The change of coordinates in Theorem 1(2)(b) applies to every polynomial
within the degree bound, independently of how its coefficients were selected. -/
theorem root_expansion {A : ℝ} (ha : 1 < A) {k D : ℕ} (hD : 1 ≤ D)
    {q : ℝ[X]} (hq : q.natDegree ≤ k) :
    ∃! a : Fin (k+1) → ℝ, q = C ((D : ℝ) ^ (-(k : ℝ) / 2)) *
      ∑ j : Fin (k+1), C (a j) * (C √D * rootFactor A) ^ (j : ℕ) := by
  have hp : 0 < (D : ℝ) := by exact_mod_cast hD
  rw [rootFactor,← mul_assoc (C √D), ← map_mul]
  exact affine_expansion (mul_ne_zero (by positivity) (inv_ne_zero (sub_ne_zero.mpr ha.ne)))
    (by positivity) A hq

end SpectralPhaseTransitionGeneralizedHermiteLaw
