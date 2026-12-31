/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Minimum

/-!
# Pointwise convergence and control on a fixed polynomial space
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {E U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {F : ℝ[X] →ₗ[ℝ] E} {G : ℕ → ℝ[X] →ₗ[ℝ] U} {b : ℕ → ℝ}

/-- Only the image of the bounded-degree subspace needs a continuous inverse. -/
theorem coeff_control (hi : Function.Injective F) (k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ[X], p.natDegree ≤ k → |p.coeff j| ≤ C * ‖F p‖ := by
  obtain ⟨g,hg⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let V := (degreeLE ℝ k).map F
  have : FiniteDimensional ℝ (degreeLE ℝ k) := by
    rw [degreeLE_eq_span_X_pow]
    infer_instance
  have : FiniteDimensional ℝ V := by unfold V; infer_instance
  let L : V →L[ℝ] ℝ := (((lcoeff ℝ j).comp g).comp V.subtype).toContinuousLinearMap
  refine ⟨‖L‖,L.opNorm_nonneg,fun p hp => ?_⟩
  have hv : F p ∈ V := Submodule.mem_map_of_mem (mem_degreeLE.mpr (degree_le_of_natDegree_le hp))
  have h := L.le_opNorm ⟨F p,hv⟩
  change ‖(g (F p)).coeff j‖ ≤ ‖L‖ * ‖F p‖ at h
  rwa [show g (F p) = p from DFunLike.congr_fun hg p,Real.norm_eq_abs] at h

theorem gram_tendsto (h : ∀ p, Tendsto (fun n => b n * ‖G n p‖^2) atTop (𝓝 (‖F p‖^2)))
    (p q : ℝ[X]) :
    Tendsto (fun n => b n * inner ℝ (G n p) (G n q)) atTop (𝓝 (inner ℝ (F p) (F q))) := by
  have ht := (((h (p+q)).sub (h p)).sub (h q)).div_const 2
  rw [map_add,norm_add_sq_real,show ∀ a b c : ℝ, (a + 2*b + c - a - c)/2 = b by intros; ring] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [map_add,norm_add_sq_real]
  ring

theorem gram_formula (F : ℝ[X] →ₗ[ℝ] E) (p : ℝ[X]) (k : ℕ) (hp : p.natDegree ≤ k) :
    ‖F p‖^2 = ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1),
      p.coeff i * (p.coeff j * inner ℝ (F (X^i)) (F (X^j))) := by
  have he : F p = ∑ i ∈ Finset.range (k+1), p.coeff i • F (X^i) := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
    simp only [← smul_eq_C_mul,map_sum,map_smul]
  rw [← real_inner_self_eq_norm_sq,he]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Polarization gives convergence on pairs of monomials. Coefficient control
turns the resulting finite sum into a relative error bound at every polynomial. -/
theorem relative_estimate (hi : Function.Injective F)
    (h : ∀ p, Tendsto (fun n => b n * ‖G n p‖^2) atTop (𝓝 (‖F p‖^2))) (k : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n (p : ℝ[X]), p.natDegree ≤ k →
      |b n * ‖G n p‖^2 - ‖F p‖^2| ≤ e n * ‖F p‖^2 := by
  choose c hc hb using coeff_control hi k
  let a := fun (i j n : ℕ) =>
    b n * inner ℝ (G n (X^i)) (G n (X^j)) - inner ℝ (F (X^i)) (F (X^j))
  let s := Finset.range (k+1)
  refine ⟨fun n => ∑ i ∈ s, ∑ j ∈ s, c i * c j * |a i j n|,?_,fun n p hp => ?_⟩
  · have ha (i j) : Tendsto (fun n => c i * c j * |a i j n|) atTop (𝓝 0) := by
      simpa [a] using (((gram_tendsto h (X^i) (X^j)).sub_const
        (inner ℝ (F (X^i)) (F (X^j)))).abs.const_mul (c i * c j))
    simpa using (tendsto_finsetSum s fun i _ => tendsto_finsetSum s fun j _ => ha i j)
  conv_lhs =>
    rw [gram_formula (G n) p k hp,gram_formula F p k hp]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul (hb i p hp) (hb j p hp) (abs_nonneg _) (mul_nonneg (hc i) (norm_nonneg _)))
    (abs_nonneg (a i j n))
  rw [show b n * (p.coeff i * (p.coeff j * inner ℝ (G n (X^i)) (G n (X^j)))) -
      p.coeff i * (p.coeff j * inner ℝ (F (X^i)) (F (X^j))) =
      p.coeff i * p.coeff j * a i j n by unfold a; ring,abs_mul,abs_mul]
  exact hh.trans_eq (by ring)

end SpectralPhaseTransitionGeneralizedHermiteLaw
