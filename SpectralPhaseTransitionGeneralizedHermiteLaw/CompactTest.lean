/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import SpectralPhaseTransitionGeneralizedHermiteLaw.MirrorBound

/-!
# Compactness through bounded evaluation functionals
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem weak_subsequence {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] (f : ℕ → E) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∃ h : E, ‖h‖ ≤ 1 ∧ ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ L : E →L[ℂ] ℂ, Tendsto (fun n => L (f (j n))) atTop (𝓝 (L h)) := by
  let D := InnerProductSpace.toDual ℂ E
  let g := fun n => StrongDual.toWeakDual (D (f n))
  have hg (n) : g n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) 1 := by
    change D (f n) ∈ Metric.closedBall (0 : StrongDual ℂ E) 1
    simpa using hf n
  obtain ⟨l,hl,j,hj,ht⟩ := WeakDual.isSeqCompact_closedBall ℂ E 0 1 hg
  obtain ⟨h,he⟩ := D.surjective (WeakDual.toStrongDual l)
  change WeakDual.toStrongDual l ∈ Metric.closedBall (0 : StrongDual ℂ E) 1 at hl
  rw [← he] at hl
  refine ⟨h,by simpa using hl,j,hj,?_⟩
  intro L
  obtain ⟨y,rfl⟩ := D.surjective L
  have hu := ((WeakDual.eval_continuous y).tendsto l).comp ht
  change Tendsto (fun n => inner ℂ (f (j n)) y) atTop (𝓝 (WeakDual.toStrongDual l y)) at hu
  rw [← he] at hu
  change Tendsto (fun n => inner ℂ (f (j n)) y) atTop (𝓝 (inner ℂ h y)) at hu
  change Tendsto (fun n => inner ℂ y (f (j n))) atTop (𝓝 (inner ℂ y h))
  simpa [Function.comp_def] using hu.star

theorem bounded_ae_limit {f : ℕ → Lp ℂ 2 unitMeasure} {g : Lp ℂ 2 unitMeasure}
    {C : ℝ} (hb : ∀ᵐ x ∂unitMeasure, ∀ n, ‖f n x - g x‖ ≤ C)
    (ht : ∀ᵐ x ∂unitMeasure, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto f atTop (𝓝 g) := by
  let F := fun n x => ‖(f n - g : Lp ℂ 2 unitMeasure) x‖ₑ ^ 2
  have hh : ∀ᵐ x ∂unitMeasure, ∀ n, (f n - g : Lp ℂ 2 unitMeasure) x = f n x - g x :=
    ae_all_iff.mpr fun n => Lp.coeFn_sub (f n) g
  have hi : Tendsto (fun n => ∫⁻ x, F n x ∂unitMeasure) atTop
      (𝓝 (∫⁻ _x, (0:ℝ≥0∞) ∂unitMeasure)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal C ^ 2)
      (fun n => (Lp.stronglyMeasurable _).measurable.enorm.pow_const _) ?_ ?_ ?_
    · intro n
      filter_upwards [hb,hh] with x hx he
      unfold F
      rw [he,← ofReal_norm]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hx n)) 2
    · rw [lintegral_const]; finiteness
    · filter_upwards [hh,ht] with x hx hxt
      unfold F
      simp_rw [hx,← ofReal_norm]
      simp_rw [← ENNReal.ofReal_pow (norm_nonneg _)]
      simpa using ENNReal.tendsto_ofReal ((tendsto_iff_norm_sub_tendsto_zero.mp hxt).pow 2)
  simp only [F,lintegral_norm_sq,lintegral_zero] at hi
  have hh' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hi
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Function.comp_def] using hh'.sqrt

theorem compact_of_evaluations {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (K : E →L[ℂ] Lp ℂ 2 unitMeasure) (L : ℝ → E →L[ℂ] ℂ) (C : ℝ)
    (hb : ∀ᵐ x ∂unitMeasure, ∀ h, ‖L x h‖ ≤ C * ‖h‖)
    (he : ∀ h, K h =ᵐ[unitMeasure] fun x => L x h) : IsCompactOperator K := by
  apply (isCompactOperator_iff_image_closedBall_subset_compact K.toLinearMap zero_lt_one).mpr
  refine ⟨_, isCompact_iff_isSeqCompact.mpr ?_, Set.Subset.rfl⟩
  intro u hu
  choose f hf heq using hu
  obtain ⟨h,hh,j,hj,hj'⟩ := weak_subsequence f (by simpa using hf)
  refine ⟨K h,⟨h,by simpa using hh,rfl⟩,j,hj,?_⟩
  have ha : ∀ᵐ x ∂unitMeasure, ∀ n, u (j n) x = L x (f (j n)) := by
    apply ae_all_iff.mpr
    intro n
    rw [← heq]
    exact he _
  apply bounded_ae_limit (C := |C| *2)
  · filter_upwards [ha,he h,hb] with x hx hy hz n
    rw [Function.comp_apply,hx,hy,← map_sub]
    refine (hz _).trans (mul_le_mul (le_abs_self _) ?_ (norm_nonneg _) (abs_nonneg _))
    exact (norm_sub_le _ _).trans (by linarith [show ‖f (j n)‖ ≤ 1 by simpa using hf (j n)])
  · filter_upwards [ha,he h] with x hx hy
    simp only [Function.comp_apply,hx,hy]
    exact hj' _

end SpectralPhaseTransitionGeneralizedHermiteLaw
