/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Minimization
public import SpectralPhaseTransitionGeneralizedHermiteLaw.GapScale
public import SpectralPhaseTransitionGeneralizedHermiteLaw.RootExpansion

/-!
# Normal equations for the scaled root coordinates at finite depth
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


theorem projection_normal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : ℝ[X] →ₗ[ℝ] E) {k : ℕ} {q : ℝ[X]} (hq : q ∈ admissible k)
    (hmin : ∀ r ∈ admissible k, ‖F q‖^2 ≤ ‖F r‖^2)
    (p : ℝ[X]) (hp : p.natDegree ≤ k) :
    inner ℝ (F p) (F q) = ‖F q‖^2 * p.eval 1 := by
  obtain ⟨r, hr, he⟩ := polynomial_projection F k
  have h := hmin r hr
  rw [he q hq] at h
  have hqr : F q = F r := by
    have hz : ‖F (q-r)‖ = 0 := by nlinarith
    rw [map_sub] at hz
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  rw [hqr]
  let z := p - p.eval 1 • r
  have hz : z + r ∈ admissible k := by
    refine ⟨natDegree_add_le _ _ |>.trans (max_le ?_ hr.1), ?_⟩
    · exact (natDegree_sub_le _ _).trans (max_le hp ((natDegree_smul_le _ _).trans hr.1))
    · simp [z, hr.2]
  have hh := he _ hz
  rw [add_sub_cancel_right, map_add, norm_add_sq_real] at hh
  have ho : inner ℝ (F z) (F r) = 0 := by linarith
  unfold z at ho
  rw [map_sub, map_smul, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at ho
  exact (sub_eq_zero.mp ho).trans (mul_comm _ _)

/-- The rescaled monomials including the common normalization of the polynomial. -/
noncomputable def scaledRoot (ν : Measure ℝ) (k D j : ℕ) : ℝ[X] :=
  C ((D : ℝ) ^ (-(k : ℝ) / 2)) * (C √D * rootFactor (growthFactor ν)) ^ j

/-- Evaluation at one in the scaled basis. -/
noncomputable def rootConstraint (k D : ℕ) (i : Fin (k+1)) : ℝ :=
  (D : ℝ) ^ (-(k : ℝ) / 2) * (√D) ^ (i : ℕ)

theorem scaledRoot_eval {ν : Measure ℝ} (hA : 1 < growthFactor ν)
    (k D : ℕ) (i : Fin (k+1)) :
    (scaledRoot ν k D i).eval 1 = rootConstraint k D i := by
  have he := (root_power_admissible hA 1).2
  rw [pow_one] at he
  simp [scaledRoot, rootConstraint, he]

theorem scaledRoot_degree {ν : Measure ℝ} (hA : 1 < growthFactor ν)
    (k D : ℕ) (i : Fin (k+1)) :
    (scaledRoot ν k D i).natDegree ≤ k := by
  rw [scaledRoot, mul_pow, ← map_pow]
  exact (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans
    ((root_power_admissible hA i).1.trans_le (Nat.le_of_lt_succ i.isLt)))

variable {d : ℕ} [NeZero d] {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- The denominator includes the extra depth power from both normalized basis vectors. -/
noncomputable def gapDenom (d : ℕ) [NeZero d] (ν : Measure ℝ) (k m : ℕ) (H : ℝ[X]) (D : ℕ) : ℝ :=
  gapBase d ν * leadValue (growthFactor ν) H ^ 2 * gapScale d ν (k+m) D

/-- Gram matrix of the shifted kernels in scaled root coordinates. -/
noncomputable def depthGram (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (k m : ℕ) (H : ℝ[X]) (D : ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  Matrix.of fun i j => inner ℝ (kernelMap d ν D (H * scaledRoot ν k D i))
    (kernelMap d ν D (H * scaledRoot ν k D j)) / gapDenom d ν k m H D

theorem depth_normal (hν : ν (Set.Ioo 0 1) = 1) (hA : 1 < growthFactor ν)
    (k m D : ℕ) (H : ℝ[X]) (hH : H.eval 1 = 1)
    (q : ℝ[X]) (hq : IsMixMinimizer (forestVar d ν D) H k q)
    (a : Fin (k+1) → ℝ) (he : q = C ((D : ℝ) ^ (-(k : ℝ) / 2)) *
        ∑ j : Fin (k + 1), C (a j) * (C √D * rootFactor (growthFactor ν)) ^ (j : ℕ)) :
    (depthGram d ν k m H D).mulVec a =
        (depthVar d ν D k H / gapDenom d ν k m H D) • rootConstraint k D ∧
      dotProduct (rootConstraint k D) a = 1 := by
  let F := (kernelMap d ν D).comp (LinearMap.mulLeft ℝ H)
  have hf (p : ℝ[X]) : forestVar d ν D (H * p) = ‖F p‖^2 :=
    forestVar_eq_sq (ae_unit_of_prob hν) D _
  have hmin (r) (hr : r ∈ admissible k) : ‖F q‖^2 ≤ ‖F r‖^2 := by
    rw [← hf, ← hf]
    exact hq.2 r hr
  have hv : depthVar d ν D k H = ‖F q‖^2 := by
    obtain ⟨u,_,hu,hu'⟩ := (optimal_mixture_unique d ν hν D k H hH).2
    rw [← hu, hu' q hq, hf]
  have hex : q = ∑ j : Fin (k+1), a j • scaledRoot ν k D j := by
    rw [he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_C_mul, scaledRoot, mul_left_comm]
  constructor
  · funext i
    change (∑ j : Fin (k+1), inner ℝ (F (scaledRoot ν k D i)) (F (scaledRoot ν k D j)) /
      gapDenom d ν k m H D * a j) = depthVar d ν D k H / gapDenom d ν k m H D * rootConstraint k D i
    have hh := projection_normal F hq.1 hmin _ (scaledRoot_degree hA k D i)
    rw [scaledRoot_eval hA, ← hv, hex, map_sum, inner_sum] at hh
    simp only [map_smul, real_inner_smul_right] at hh
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ← hh]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · have hx := hq.1.2
    rw [hex, eval_finsetSum] at hx
    simp only [smul_eq_C_mul, eval_mul, eval_C, scaledRoot_eval hA] at hx
    exact (Finset.sum_congr rfl fun i _ => mul_comm (rootConstraint k D i) (a i)).trans hx

end SpectralPhaseTransitionGeneralizedHermiteLaw
