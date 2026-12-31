/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.ShiftEnergy

/-!
# Wandering-subspace coefficients of the pure strip shift
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

section Isometry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {V : E →L[ℂ] E} (hv : ∀ x, ‖V x‖ = ‖x‖)

omit [CompleteSpace E] in
include hv in
theorem power_norm (n : ℕ) (x : E) : ‖(V ^ n) x‖ = ‖x‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    exact (hv _).trans ih

include hv in
/-- Distance to the range projection, used both for a single step and for arbitrary tails. -/
theorem range_residual (n : ℕ) (x : E) :
    ‖x - (V ^ n) ((V.adjoint ^ n) x)‖ ^ 2 = ‖x‖ ^ 2 - ‖(V.adjoint ^ n) x‖ ^ 2 := by
  have hinner (y : E) : inner ℂ x ((V ^ n) y) = inner ℂ ((V.adjoint ^ n) x) y := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ, mul_apply_eq_comp, mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_left, ih]
  rw [norm_sub_sq (𝕜 := ℂ), power_norm hv, hinner, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]
  ring

include hv in
/-- The projections onto the nested ranges converge strongly by the Pythagorean identity.
Purity identifies the limit without any mixed-norm assumption on the input. -/
theorem adjoint_decay (hp : ∀ x : E, (∀ n : ℕ, ∃ u, (V ^ n) u = x) → x = 0) (x : E) :
    Tendsto (fun n : ℕ => ‖(V.adjoint ^ n) x‖ ^ 2) atTop (𝓝 0) := by
  let P : ℕ → E := fun n => (V ^ n) ((V.adjoint ^ n) x)
  let f : ℕ → ℝ := fun n => ‖(V.adjoint ^ n) x‖ ^ 2
  have hdiff (n m : ℕ) (hnm : n ≤ m) : dist (P n) (P m) ^ 2 = f n - f m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    dsimp only [P, f]
    rw [dist_eq_norm, pow_add, show V.adjoint ^ (n+k) = V.adjoint ^ k * V.adjoint ^ n by
      rw [add_comm, pow_add], mul_apply_eq_comp, mul_apply_eq_comp, ← map_sub,
      power_norm hv, range_residual hv]
  have hanti : Antitone f := fun n m hnm => sub_nonneg.mp ((hdiff n m hnm) ▸
    sq_nonneg (dist (P n) (P m)))
  have hb : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨n, rfl⟩; exact sq_nonneg _⟩
  have hc : CauchySeq P := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N,hN⟩ := ((tendsto_atTop_ciInf hanti hb).eventually
      (gt_mem_nhds (show (⨅ n, f n) < (⨅ n, f n) + ε ^ 2 from
        lt_add_of_pos_right _ (sq_pos_of_pos hε)))).exists
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_comm]
    nlinarith [hdiff N n hn, ciInf_le hb n]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  have hy0 : y = 0 := by
    apply hp
    intro n
    have hi : Isometry (V ^ n : E →L[ℂ] E) :=
      (AddMonoidHomClass.isometry_iff_norm _).mpr (power_norm hv n)
    apply hi.isClosedEmbedding.isClosed_range.mem_of_tendsto hy
    filter_upwards [eventually_ge_atTop n] with m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact ⟨(V ^ k) ((V.adjoint ^ (n+k)) x), by unfold P; rw [pow_add V, mul_apply_eq_comp]⟩
  rw [hy0] at hy
  simpa only [P, power_norm hv, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] using hy.norm.pow 2

end Isometry

/-- The shift is pure at every non-midpoint cut in the open interval. The Wold coefficients
belong to the wandering subspace and recover the full squared norm. -/
theorem shift_is_pure (a : ℝ) (ha : a ∈ Set.Ioo 0 1) (ha' : a ≠ 1 / 2) :
    (shiftV a).adjoint * shiftV a = 1 ∧
    (∀ h : Lp ℂ 2 stripMeasure, (∀ n : ℕ, ∃ u, (shiftV a ^ n) u = h) → h = 0) ∧
    (∀ (r : ℕ) (h : Lp ℂ 2 stripMeasure), (shiftV a).adjoint (woldCoeff a r h) = 0) ∧
    ∀ h : Lp ℂ 2 stripMeasure, HasSum (fun r : ℕ => ‖woldCoeff a r h‖ ^ 2) (‖h‖ ^ 2) := by
  have hv := shift_norm ha
  have hi : (shiftV a).adjoint * shiftV a = 1 :=
    (shiftV a).norm_map_iff_adjoint_comp_self.mp hv
  have hp := shift_range_zero ha ha'
  refine ⟨hi, hp, ?_, ?_⟩
  · intro r h
    have he : (shiftV a).adjoint * (1 - shiftV a * (shiftV a).adjoint) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, hi, one_mul, sub_self]
    exact DFunLike.congr_fun he (((shiftV a).adjoint ^ r) h)
  intro h
  let f := fun n : ℕ => ‖((shiftV a).adjoint ^ n) h‖ ^ 2
  have he (n : ℕ) : ‖woldCoeff a n h‖ ^ 2 = f n - f (n + 1) := by
    unfold f woldCoeff
    rw [pow_succ' (shiftV a).adjoint, sub_apply]
    simpa only [pow_one, mul_apply_eq_comp, one_apply_eq_self] using range_residual hv 1 (((shiftV a).adjoint ^ n) h)
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => sq_nonneg _) _]
  simp_rw [he, Finset.sum_range_sub']
  simpa [f] using (tendsto_const_nhds (x := ‖h‖ ^ 2)).sub (adjoint_decay hv hp h)

end SpectralPhaseTransitionGeneralizedHermiteLaw
