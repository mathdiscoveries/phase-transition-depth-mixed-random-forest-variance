/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.FormLimit
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Minimization
public import SpectralPhaseTransitionGeneralizedHermiteLaw.PlainAtom

/-!
# Asymptotic minimization for positive definite limiting forms
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- Apply convergence on fixed polynomials to the depth-dependent optimizers.
A nonnegative normalization can vanish at the initial depths. -/
theorem forest_minimum_limit {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Ioo 0 1) = 1)
    (H : ℝ[X]) (hH : H.eval 1 = 1) (k : ℕ) (Q : ℝ[X] → ℝ)
    (F : ℝ[X] →ₗ[ℝ] E) (hi : Function.Injective F) (hF : ∀ p, Q (H*p) = ‖F p‖^2)
    (s : ℕ → ℝ) (hs : ∀ n, 0 ≤ s n)
    (ht : ∀ P, Tendsto (fun n => forestVar d ν n P / s n) atTop (𝓝 (dimConst d * Q P))) :
    0 < mixMin Q H k ∧
    Tendsto (fun n => depthVar d ν n k H / s n) atTop (𝓝 (dimConst d * mixMin Q H k)) ∧
    ∃ p, IsMixMinimizer Q H k p ∧ Q (H*p) = mixMin Q H k ∧
      (∀ u, IsMixMinimizer Q H k u → u = p) ∧
      ∀ q : ℕ → ℝ[X], (∀ n, IsMixMinimizer (forestVar d ν n) H k (q n)) →
        ∀ j, Tendsto (fun n => (q n).coeff j) atTop (𝓝 (p.coeff j)) := by
  let G := fun n => (kernelMap d ν n).comp (LinearMap.mulLeft ℝ H)
  let b := fun n => (s n)⁻¹ * (dimConst d)⁻¹
  have hg (n p) : b n * ‖G n p‖ ^ 2 = forestVar d ν n (H*p) / s n / dimConst d := by
    rw [forestVar_eq_sq (ae_unit_of_prob hν)]
    simp only [G,b,LinearMap.comp_apply,LinearMap.mulLeft_apply,div_eq_mul_inv]
    ring
  have hv (p) : Tendsto (fun n => b n * ‖G n p‖^2) atTop (𝓝 (‖F p‖^2)) := by
    simp_rw [hg]
    have h := (ht (H*p)).div_const (dimConst d)
    rwa [mul_div_cancel_left₀ _ (dimConst_pos d).ne',hF] at h
  obtain ⟨hpos,p,hp,hmin,hu⟩ := polynomial_minimum hi hF k
  obtain ⟨u,ha,he⟩ := polynomial_projection F k
  have heq : u = p := by
    apply hu
    refine ⟨ha,fun v hv => ?_⟩
    rw [hF,hF,he v hv]
    exact le_add_of_nonneg_right (sq_nonneg _)
  subst u
  have hv' (q : ℕ → ℝ[X]) (hq : ∀ n, IsMixMinimizer (forestVar d ν n) H k (q n)) :=
    projection_limit hi hv hp.1 he q (fun n => (hq n).1)
      (Eventually.of_forall fun n => by
        rw [hg,hg]
        exact div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right ((hq n).2 p hp.1) (hs n)) (dimConst_pos d).le)
  refine ⟨hpos,?_,p,hp,hmin,hu,fun q hq => (hv' q hq).2⟩
  choose q hq heq _ using fun n => (optimal_mixture_unique d ν hν n k H hH).2
  have hx := (hv' q hq).1.const_mul (dimConst d)
  simp_rw [hg,heq,mul_div_cancel₀ _ (dimConst_pos d).ne',← hF,hmin] at hx
  exact hx

end SpectralPhaseTransitionGeneralizedHermiteLaw
