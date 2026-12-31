/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.SquareBranch
public import SpectralPhaseTransitionGeneralizedHermiteLaw.TensorOverlap

/-!
# Nested one-dimensional overlaps for an arbitrary interior cut
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {a : ℝ}

theorem pairStep_mass (ha : a ∈ Set.Ioo (0:ℝ) 1) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, pairStep f p a ∂unitMeasure.prod unitMeasure) =
      ∫⁻ p, f p ∂unitMeasure.prod unitMeasure := by
  have hl := ha.1
  have hr := sub_pos.mpr ha.2
  have hc (l : ℝ) (hp : 0 < l) : ENNReal.ofReal l * ENNReal.ofReal l⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hp.le,mul_inv_cancel₀ hp.ne',ENNReal.ofReal_one]
  have hs : ENNReal.ofReal a + ENNReal.ofReal (1-a) = 1 := by
    rw [← ENNReal.ofReal_add hl.le hr.le,show a+(1-a) = 1 by ring,ENNReal.ofReal_one]
  refine (square_sum ha hf (ENNReal.ofReal a) (ENNReal.ofReal (1-a)) ?_).trans (by rw [hs,one_mul])
  intro x hx y hy
  simp only [pairStep,squareBranch,Set.mem_Ioo,zero_add,sub_zero,hx.1,hy.1,hx.2,hy.2,
    show a+(1-a) = 1 by ring, true_and,and_true]
  congr 1
  · by_cases h : x < a <;> by_cases h' : y < a <;>
      simp [h,h',← mul_assoc,hc a hl]
  · by_cases h : a < x <;> by_cases h' : a < y <;>
      simp [h,h',← mul_assoc,hc (1-a) hr]

theorem pairStep_inner (ha : a ∈ Set.Ioo (0:ℝ) 1)
    {f g : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ p, pairStep f p a * pairStep g p a ∂unitMeasure.prod unitMeasure) =
      2 * ∫⁻ p, f p * g p ∂unitMeasure.prod unitMeasure := by
  refine (square_sum ha (f:=fun z => f z * g z) (hf.mul hg) 1 1 ?_).trans (by rw [one_add_one_eq_two])
  intro x hx y hy
  simp only [pairStep,squareBranch,Set.mem_Ioo,zero_add,sub_zero,hx.1,hy.1,hx.2,hy.2,
    show a+(1-a) = 1 by ring,true_and,and_true,one_mul]
  rcases lt_trichotomy x a with h|h|h
  · simp only [h,not_lt.mpr h.le,false_and,true_and,ite_false,ite_true,add_zero]
    by_cases hy' : y < a <;> simp [hy']; ac_rfl
  · subst x; simp
  · simp only [h,not_lt.mpr h.le,false_and,true_and,ite_false,ite_true,zero_add]
    by_cases hy' : a < y <;> simp [hy']; ac_rfl

theorem pairDepth_dirac (a : ℝ) (m : ℕ) (p : ℝ × ℝ) :
    pairDepth (Measure.dirac a) (m+1) p = pairStep (pairDepth (Measure.dirac a) m) p a := by
  simp only [pairDepth,lintegral_dirac]

theorem atom_mass (ha : a ∈ Set.Ioo (0:ℝ) 1) (m : ℕ) :
    (∫⁻ p, pairDepth (Measure.dirac a) m p ∂unitMeasure.prod unitMeasure) = 1 := by
  induction m with
  | zero => simp [pairDepth]
  | succ m ih =>
    simp_rw [pairDepth_dirac]
    exact (pairStep_mass ha (measurable_pairDepth _ _)).trans ih

theorem atom_overlap (ha : a ∈ Set.Ioo (0:ℝ) 1) (m n : ℕ) :
    pairOverlap (Measure.dirac a) m n = 2 ^ min m n := by
  induction m generalizing n with
  | zero => simp [pairOverlap,pairDepth,atom_mass ha]
  | succ m ih =>
    cases n with
    | zero =>
      simp only [pairOverlap,pairDepth.eq_1,mul_one,Nat.min_zero,pow_zero]
      exact atom_mass ha _
    | succ n =>
      rw [Nat.succ_min_succ,pow_succ',← ih]
      unfold pairOverlap
      simp_rw [pairDepth_dirac]
      exact pairStep_inner ha (measurable_pairDepth _ _) (measurable_pairDepth _ _)

theorem dirac_forest_overlap (d : ℕ) [NeZero d] (ha : a ∈ Set.Ioo (0:ℝ) 1) (D E : ℕ) :
    hsInner (forestOp d (Measure.dirac a) D) (forestOp d (Measure.dirac a) E) =
      (axisMean (fun k => axisMean (fun l => ∏ i : Fin d,
        (2:ℝ≥0∞) ^ min (k i) (l i)) E 0) D 0).toReal := by
  have h : ∀ᵐ v ∂Measure.dirac a, v ∈ Set.Ioo (0:ℝ) 1 := (ae_dirac_iff measurableSet_Ioo).mpr ha
  rw [← ENNReal.toReal_ofReal (forest_overlap_nonneg h D E),forest_overlap h]
  simp_rw [atom_overlap ha]

/-- The finite-depth assertion of Theorem 3(1), including unequal depths. -/
theorem pure_atom_independence (d : ℕ) [NeZero d] (ha : a ∈ Set.Ioo (0:ℝ) 1)
    {b : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) 1) (D E : ℕ) :
    hsInner (forestOp d (Measure.dirac a) D) (forestOp d (Measure.dirac a) E) =
      hsInner (forestOp d (Measure.dirac b) D) (forestOp d (Measure.dirac b) E) :=
  (dirac_forest_overlap d ha D E).trans (dirac_forest_overlap d hb D E).symm

end SpectralPhaseTransitionGeneralizedHermiteLaw
