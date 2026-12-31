/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.FormEstimate

/-!
# Convergence of minima and their coefficient vectors
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {E U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {F : ℝ[X] →ₗ[ℝ] E} {G : ℕ → ℝ[X] →ₗ[ℝ] U} {b : ℕ → ℝ}

/-- Projection onto the limiting affine space turns the objective error into a
squared distance. This avoids inversion of a sequence of Gram matrices. -/
theorem projection_limit (hi : Function.Injective F)
    (h : ∀ p, Tendsto (fun n => b n * ‖G n p‖^2) atTop (𝓝 (‖F p‖^2))) {k : ℕ}
    {p : ℝ[X]} (hp : p ∈ admissible k)
    (he : ∀ u ∈ admissible k, ‖F u‖^2 = ‖F p‖^2 + ‖F (u-p)‖^2)
    (q : ℕ → ℝ[X]) (hq : ∀ n, q n ∈ admissible k)
    (hm : ∀ᶠ n in atTop, b n * ‖G n (q n)‖^2 ≤ b n * ‖G n p‖^2) :
    Tendsto (fun n => b n * ‖G n (q n)‖^2) atTop (𝓝 (‖F p‖^2)) ∧
    ∀ j, Tendsto (fun n => (q n).coeff j) atTop (𝓝 (p.coeff j)) := by
  obtain ⟨e,ht,hb⟩ := relative_estimate hi h k
  have hs : Tendsto (fun n => 1 - e n) atTop (𝓝 1) := by simpa using ht.const_sub 1
  have ha := hs.eventually (lt_mem_nhds zero_lt_one)
  have hlow (n) : (1-e n) * ‖F (q n)‖^2 ≤ b n * ‖G n (q n)‖^2 := by
    linarith [(abs_le.mp (hb n _ (hq n).1)).1]
  have hopt (n) : ‖F p‖^2 ≤ ‖F (q n)‖^2 :=
    by rw [he _ (hq n)]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hmin : Tendsto (fun n => b n * ‖G n (q n)‖^2) atTop (𝓝 (‖F p‖^2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun n => (1-e n)*‖F p‖^2) atTop (𝓝 (‖F p‖^2)) by
        simpa using hs.mul_const (‖F p‖^2)) (h p) ?_ hm
    filter_upwards [ha] with n hn
    exact (mul_le_mul_of_nonneg_left (hopt n) hn.le).trans (hlow n)
  have hval : Tendsto (fun n => ‖F (q n)‖^2) atTop (𝓝 (‖F p‖^2)) := by
    have hu := hmin.div hs one_ne_zero
    rw [div_one] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall hopt) ?_
    filter_upwards [ha] with n hn
    exact (le_div_iff₀' hn).mpr (hlow n)
  have hd : Tendsto (fun n => ‖F (q n - p)‖) atTop (𝓝 0) := by
    have hd' : Tendsto (fun n => ‖F (q n - p)‖^2) atTop (𝓝 0) := by
      have ht0 := hval.sub_const (‖F p‖^2)
      rw [sub_self] at ht0
      exact ht0.congr' (Eventually.of_forall fun n => by dsimp only; rw [he _ (hq n)]; ring)
    simpa using hd'.sqrt
  refine ⟨hmin,fun j => ?_⟩
  obtain ⟨C,_,hC⟩ := coeff_control hi k j
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht' := hd.const_mul C
  rw [mul_zero] at ht'
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht'
  rw [Real.norm_eq_abs,← coeff_sub]
  exact hC _ ((natDegree_sub_le _ _).trans (max_le (hq n).1 hp.1))

end SpectralPhaseTransitionGeneralizedHermiteLaw
