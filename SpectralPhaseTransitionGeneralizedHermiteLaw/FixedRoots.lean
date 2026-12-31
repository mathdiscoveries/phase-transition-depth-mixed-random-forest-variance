/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.RootFactor
public import SpectralPhaseTransitionGeneralizedHermiteLaw.ForestZero

/-!
# Multiplicity and the unique admissible polynomial of maximal vanishing order
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


theorem root_power_admissible {A : ℝ} (hA : 1 < A) (k : ℕ) :
    (rootFactor A ^ k).natDegree = k ∧ (rootFactor A ^ k).eval 1 = 1 := by
  have ha := sub_ne_zero.mpr hA.ne
  rw [natDegree_pow, rootFactor, natDegree_C_mul (inv_ne_zero ha)]
  simp [inv_mul_cancel₀ ha]

/-- The rigidity step for fixed weights in Theorem 1(2)(c). -/
theorem maximal_vanishing {A : ℝ} (hA : 1 < A) {k : ℕ} {q : ℝ[X]} (hq : q ∈ admissible k)
    (hk : k ≤ q.rootMultiplicity A) : q = rootFactor A ^ k := by
  obtain ⟨hn,he⟩ := hq
  obtain ⟨r,hr,_,_⟩ := leadValue_factorization hA he rfl
  have hp := root_power_admissible hA (q.rootMultiplicity A)
  have hne : rootFactor A ^ q.rootMultiplicity A * r ≠ 0 := by
    rw [← hr]
    intro h
    simp [h] at he
  have hdeg := congrArg natDegree hr
  rw [natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), hp.1] at hdeg
  have hd : r.natDegree = 0 := by omega
  have h1 : r.eval 1 = 1 := by rw [hr, eval_mul, hp.2, one_mul] at he; exact he
  have hmem : r ∈ admissible 0 := ⟨hd.le, h1⟩
  rw [admissible_zero, Set.mem_singleton_iff] at hmem
  rw [hr, hmem, mul_one, show q.rootMultiplicity A = k by omega]

/-- Adding normalized root factors does not change the value of the residual polynomial. -/
theorem leadValue_mul_root_power {A : ℝ} (hA : 1 < A) {H : ℝ[X]} (hH : H.eval 1 = 1)
    (k : ℕ) : (H * rootFactor A ^ k).rootMultiplicity A = k + H.rootMultiplicity A ∧
      leadValue A (H * rootFactor A ^ k) = leadValue A H := by
  have he : (H * rootFactor A ^ k).eval 1 = 1 := by
    rw [eval_mul, hH, (root_power_admissible hA k).2, one_mul]
  have hn : H * rootFactor A ^ k ≠ 0 := by intro h; simp [h] at he
  have hm : (H * rootFactor A ^ k).rootMultiplicity A = k + H.rootMultiplicity A := by
    rw [rootMultiplicity_mul hn, add_comm]
    congr 1
    have hne := right_ne_zero_of_mul hn
    rw [rootFactor, mul_pow, ← map_pow] at hne ⊢
    rw [rootMultiplicity_mul hne, rootMultiplicity_C, rootMultiplicity_X_sub_C_pow, zero_add]
  refine ⟨hm, ?_⟩
  obtain ⟨u,hu,hu',_⟩ := leadValue_factorization hA he hm
  obtain ⟨v,hv,hv',_⟩ := leadValue_factorization hA hH rfl
  have hz : rootFactor A ^ (k + H.rootMultiplicity A) ≠ 0 := by
    intro h
    rw [hu, h, zero_mul] at hn
    exact hn rfl
  have huv : u = v := by
    apply mul_left_cancel₀ hz
    rw [← hu, pow_add, mul_assoc, ← hv, mul_comm]
  rw [← hu', ← hv', huv]

end SpectralPhaseTransitionGeneralizedHermiteLaw
