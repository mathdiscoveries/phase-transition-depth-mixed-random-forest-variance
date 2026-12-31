/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.RingTheory.Polynomial.Basic
public import SpectralPhaseTransitionGeneralizedHermiteLaw.ForestZero

/-!
# Minimization of a strictly positive polynomial energy on the affine constraint
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- Orthogonal projection onto the image of the perturbations vanishing at one
gives the optimizer together with an exact residual identity. -/
theorem polynomial_projection {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : ℝ[X] →ₗ[ℝ] E) (k : ℕ) :
    ∃ q ∈ admissible k, ∀ p ∈ admissible k,
      ‖F p‖^2 = ‖F q‖^2 + ‖F (p-q)‖^2 := by
  classical
  let e : ℝ[X] →ₗ[ℝ] ℝ := (aeval (1:ℝ)).toLinearMap
  have he (p) : e p = p.eval 1 := by simp [e]
  let S := degreeLE ℝ k ⊓ LinearMap.ker e
  let V := S.map F
  have : FiniteDimensional ℝ (degreeLE ℝ k) := by
    rw [degreeLE_eq_span_X_pow]
    infer_instance
  have : FiniteDimensional ℝ S := by unfold S; infer_instance
  have : FiniteDimensional ℝ V := by unfold V; infer_instance
  have hv : V.starProjection (F 1) ∈ V := V.starProjection_apply_mem _
  obtain ⟨r,hr,her⟩ := hv
  have h1 : (1:ℝ[X]) ∈ degreeLE ℝ k := mem_degreeLE.mpr (by simp)
  have hz : r.eval 1 = 0 := (he r).symm.trans hr.2
  have hq : 1-r ∈ admissible k :=
    ⟨natDegree_le_of_degree_le (mem_degreeLE.mp ((degreeLE ℝ k).sub_mem h1 hr.1)), by simp [hz]⟩
  refine ⟨1-r,hq,fun p hp => ?_⟩
  have hmem : p-(1-r) ∈ S := by
    refine ⟨(degreeLE ℝ k).sub_mem (mem_degreeLE.mpr (degree_le_of_natDegree_le hp.1))
      (mem_degreeLE.mpr (degree_le_of_natDegree_le hq.1)), ?_⟩
    change e (p - (1-r)) = 0
    rw [he,eval_sub,hp.2,hq.2,sub_self]
  have ht : F (1-r) ∈ Vᗮ := by
    rw [map_sub,her]
    exact V.sub_starProjection_mem_orthogonal _
  have ho := (V.mem_orthogonal' _).mp ht (F (p-(1-r))) (Submodule.mem_map_of_mem hmem)
  rw [sq, sq, sq, ← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho,
    ← map_add, add_sub_cancel]

theorem polynomial_minimum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : ℝ[X] →ₗ[ℝ] E} (hi : Function.Injective F) {Q : ℝ[X] → ℝ} {H : ℝ[X]}
    (he : ∀ p, Q (H*p) = ‖F p‖^2) (k : ℕ) :
    0 < mixMin Q H k ∧ ∃ q, IsMixMinimizer Q H k q ∧ Q (H*q) = mixMin Q H k ∧
      ∀ p, IsMixMinimizer Q H k p → p = q := by
  obtain ⟨q,hq,hr⟩ := polynomial_projection F k
  have hm : IsMixMinimizer Q H k q := by
    refine ⟨hq,fun p hp => ?_⟩
    rw [he,he,hr p hp]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hmin : Q (H*q) = mixMin Q H k := by
    symm
    apply IsLeast.csInf_eq
    refine ⟨⟨q,hq,rfl⟩,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact hm.2 p hp
  refine ⟨?_,q,hm,hmin,?_⟩
  · rw [← hmin,he]
    have hn : q ≠ 0 := fun h => by have := hq.2; simp [h] at this
    exact pow_pos (norm_pos_iff.mpr (fun h => hn (hi (h.trans (map_zero F).symm)))) _
  intro p hp
  have h := hp.2 q hq
  rw [he, he, hr p hp.1] at h
  have hz : ‖F (p-q)‖ = 0 := by nlinarith
  exact sub_eq_zero.mp (hi ((norm_eq_zero.mp hz).trans (map_zero F).symm))

end SpectralPhaseTransitionGeneralizedHermiteLaw
