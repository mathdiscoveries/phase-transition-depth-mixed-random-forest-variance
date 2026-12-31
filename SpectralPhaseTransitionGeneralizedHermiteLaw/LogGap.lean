/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.AtomOverlap
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Congr

/-!
# Change of variables for overlaps of symmetric pair kernels
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem pairDepth_symm (ν : Measure ℝ) (n : ℕ) (z : ℝ × ℝ) :
    pairDepth ν n z.swap = pairDepth ν n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [pairDepth]
    refine lintegral_congr fun v => ?_
    simp only [Prod.swap, pairStep, and_comm (a:=z.2 < v), and_comm (a:=v < z.2)]
    erw [ih (z.1/v,z.2/v),ih ((z.1-v)/(1-v),(z.2-v)/(1-v))]

theorem triangle_integral {F : ℝ × ℝ → ℝ≥0∞} (hf : Measurable F)
    (hs : ∀ p, F p.swap = F p) :
    ∫⁻ p, F p ∂unitMeasure.prod unitMeasure =
      2 * ∫⁻ x, ∫⁻ y in Set.Ioo x 1, F (x,y) ∂volume ∂unitMeasure := by
  let μ := unitMeasure.prod unitMeasure
  let G := {p : ℝ × ℝ | p.1 < p.2}.indicator F
  have hg : Measurable G := hf.indicator (measurableSet_lt measurable_fst measurable_snd)
  have hn : ∀ᵐ p ∂μ, p.2 ≠ p.1 := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd measurable_fst).compl).2
      (Eventually.of_forall fun x => ?_)
    exact (volume.ae_ne x).filter_mono (ae_mono Measure.restrict_le_self)
  calc
    _ = ∫⁻ p, G p + G p.swap ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hn] with p hp
      rcases lt_or_gt_of_ne hp with h|h <;>
        simp [G,hs,h,not_lt.mpr h.le]
    _ = 2 * ∫⁻ p, G p ∂μ := by
      rw [lintegral_add_left hg,lintegral_prod_swap,two_mul]
    _ = _ := by
      rw [lintegral_prod G hg.aemeasurable]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_unit_mem] with x hx
      change ∫⁻ y in Set.Ioo (0:ℝ) 1, (Set.Ioi x).indicator (fun y => F (x,y)) y =
        ∫⁻ y in Set.Ioo x 1, F (x,y)
      rw [setLIntegral_indicator measurableSet_Ioi]
      congr 2
      ext y
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hx.1.trans h.1,h.2⟩⟩

/-- Half-density for the map from log gap to the upper triangle. -/
noncomputable def gapWeight (s : ℝ) := √2 * Real.exp (-s/2)

/-- Lift the upper-triangle restriction, counting the two orientations. -/
noncomputable def gapLift (F : ℝ × ℝ → ℝ≥0∞) (p : ℝ × ℝ) :=
  if p.1 + Real.exp (-p.2) < 1 then
    ENNReal.ofReal (gapWeight p.2) * F (p.1,p.1 + Real.exp (-p.2)) else 0

theorem measurable_gapLift {F : ℝ × ℝ → ℝ≥0∞} (hf : Measurable F) : Measurable (gapLift F) := by
  unfold gapLift gapWeight
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
    (Measurable.mul (by fun_prop) (hf.comp (by fun_prop))) measurable_const

theorem log_subst (F : ℝ → ℝ≥0∞) (x : ℝ) :
    ∫⁻ y in Set.Ioo x 1, F y =
      ∫⁻ s, if x + Real.exp (-s) < 1 then ENNReal.ofReal (Real.exp (-s)) *
        F (x + Real.exp (-s)) else 0 := by
  let f := fun s : ℝ => x + Real.exp (-s)
  let S := {s : ℝ | f s < 1}
  have hm : MeasurableSet S := measurableSet_lt (show Measurable f by unfold f; fun_prop) measurable_const
  have hi : f '' S = Set.Ioo x 1 := by
    ext y
    constructor
    · rintro ⟨s,h,rfl⟩
      exact ⟨lt_add_of_pos_right _ (Real.exp_pos _),h⟩
    · intro h
      have he : f (-Real.log (y-x)) = y := by
        simp [f,Real.exp_log (sub_pos.mpr h.1)]
      exact ⟨_,show f _ < 1 by rw [he]; exact h.2,he⟩
  have hd : ∀ s ∈ S, HasDerivWithinAt f (-Real.exp (-s)) S s := fun s _ => by
    simpa [f] using ((hasDerivAt_id s).neg.exp.const_add x).hasDerivWithinAt (s:=S)
  have hj : Set.InjOn f S := fun s _ t _ h =>
    neg_injective (Real.exp_injective (add_left_cancel h))
  rw [← hi,lintegral_image_eq_lintegral_abs_deriv_mul hm hd hj,← lintegral_indicator hm]
  simp only [S,Set.indicator_apply,Set.mem_ofPred_eq,f,abs_neg,abs_of_pos (Real.exp_pos _)]

theorem gapWeight_sq (s : ℝ) : ENNReal.ofReal (gapWeight s) ^ 2 =
    2 * ENNReal.ofReal (Real.exp (-s)) := by
  rw [gapWeight,← ENNReal.ofReal_pow (by positivity),mul_pow,Real.sq_sqrt (by norm_num),
    ← Real.exp_nat_mul,ENNReal.ofReal_mul (by norm_num)]
  norm_num [show 2 * (-s/2) = -s by ring]

theorem lifted_overlap (ν : Measure ℝ) [IsProbabilityMeasure ν] (m n : ℕ) :
    pairOverlap ν m n = ∫⁻ p, gapLift (pairDepth ν m) p * gapLift (pairDepth ν n) p ∂stripMeasure := by
  have hm := measurable_pairDepth ν m
  have hn := measurable_pairDepth ν n
  rw [pairOverlap,triangle_integral (F:=fun z => pairDepth ν m z * pairDepth ν n z) (hm.mul hn) (fun p => by simp only [pairDepth_symm]),
    stripMeasure,lintegral_prod (fun p => gapLift (pairDepth ν m) p * gapLift (pairDepth ν n) p) ((measurable_gapLift hm).mul (measurable_gapLift hn)).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_congr fun x => ?_
  rw [log_subst (fun y => pairDepth ν m (x,y) * pairDepth ν n (x,y)),
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_congr fun s => ?_
  simp only [gapLift]
  split_ifs
  · rw [← mul_assoc,← gapWeight_sq,sq]
    ac_rfl
  · simp

end SpectralPhaseTransitionGeneralizedHermiteLaw
