/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.GapTests

/-!
# Separation moments of the partition kernel
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {d : ℕ} {ω : List Bool → Fin d × ℝ}

/-- Volume computed from the side lengths. -/
noncomputable def boxVol (ω : List Bool → Fin d × ℝ) (w : List Bool) : ℝ :=
  ∏ i, ((nodeBox ω w).2 i - (nodeBox ω w).1 i)

theorem box_bounds (hω : validTree ω) (w : List Bool) (i : Fin d) :
    0 ≤ (nodeBox ω w).1 i ∧ (nodeBox ω w).1 i < (nodeBox ω w).2 i ∧ (nodeBox ω w).2 i ≤ 1 := by
  induction w with
  | nil => exact ⟨le_rfl, zero_lt_one, le_rfl⟩
  | cons b w ih =>
    by_cases hi : i = (ω w).1
    · subst i
      obtain ⟨hl,hr⟩ := cut_inside hω w
      unfold cutPoint at hl hr
      cases b <;> simp [nodeBox, cutBox] <;> exact ⟨by linarith,by linarith,by linarith⟩
    · cases b <;> simpa [nodeBox,cutBox,Function.update_of_ne hi] using ih

theorem boxVol_pos (hω : validTree ω) (w : List Bool) : 0 < boxVol ω w :=
  Finset.prod_pos fun i _ => sub_pos.mpr (box_bounds hω w i).2.1

theorem leaf_volume (hω : validTree ω) (w : List Bool) :
    (cube d).real (leaf ω w) = boxVol ω w := by
  rw [Measure.real, cube, leaf, Measure.pi_pi, ENNReal.toReal_prod, boxVol]
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨ha,hab,hb⟩ := box_bounds hω w i
  rw [unitMeasure, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo ha hb), Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]

theorem leaf_moment (hω : validTree ω) (w : List Bool) (n : ℕ) :
    (∫ x in leaf ω w, ∫ y in leaf ω w, gapTest n (x,y) ∂cube d ∂cube d) =
      boxVol ω w ^ (n+2) * unitGap n ^ d := by
  let I := fun i => Set.Ioo ((nodeBox ω w).1 i) ((nodeBox ω w).2 i)
  let μ := fun i => unitMeasure.restrict (I i)
  have he : (cube d).restrict (leaf ω w) = Measure.pi μ := Measure.restrict_pi_pi _ _
  have hinner (x : Fin d → ℝ) : (∫ y in leaf ω w, gapTest n (x,y) ∂cube d) =
      ∏ i, ∫ y, |x i-y|^n ∂μ i := by
    rw [he]
    exact integral_fintype_prod_eq_prod (μ := μ) fun i y => |x i-y|^n
  simp_rw [hinner]
  rw [he, integral_fintype_prod_eq_prod (μ := μ) (fun i x => ∫ y, |x-y|^n ∂μ i)]
  have hi (i) : (∫ x, ∫ y, |x-y|^n ∂μ i ∂μ i) =
      ((nodeBox ω w).2 i - (nodeBox ω w).1 i)^(n+2) * unitGap n := by
    obtain ⟨ha,hab,hb⟩ := box_bounds hω w i
    exact interval_moment ha hb hab n
  simp_rw [hi, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rfl

variable [NeZero d]

theorem cell_moment (hω : validTree ω) (w : List Bool) (n : ℕ) :
    (∫ p, cellKernel ω w p * gapTest n p ∂(cube d).prod (cube d)) =
      boxVol ω w ^ (n+1) * unitGap n ^ d := by
  have he (p) : cellKernel ω w p * gapTest n p =
      (leaf ω w ×ˢ leaf ω w).indicator (fun q => (boxVol ω w)⁻¹ * gapTest n q) p := by
    by_cases hp : p ∈ leaf ω w ×ˢ leaf ω w <;> simp [cellKernel, leaf_volume hω,hp]
  simp_rw [he]
  rw [integral_indicator ((measurable_leaf ω w).prod (measurable_leaf ω w)),
    integral_const_mul, ← Measure.prod_restrict, integral_prod (gapTest n) (by
      rw [Measure.prod_restrict]
      exact ((gapTest_memLp n).integrable one_le_two).integrableOn), leaf_moment hω]
  have hp := boxVol_pos hω w
  rw [pow_succ _ (n+1)]
  field_simp

theorem tree_moment (hω : validTree ω) (D n : ℕ) :
    (∫ p, treeKernel D ω p * gapTest n p ∂(cube d).prod (cube d)) =
      (∑ i : Fin D → Bool, boxVol ω (List.ofFn i) ^ (n+1)) * unitGap n ^ d := by
  simp_rw [treeKernel, Finset.sum_mul]
  rw [integral_finsetSum]
  exact Finset.sum_congr rfl fun i _ => cell_moment hω _ n
  exact fun i _ => (cellKernel_memLp ω (List.ofFn i)).integrable_mul (gapTest_memLp n)

end SpectralPhaseTransitionGeneralizedHermiteLaw
