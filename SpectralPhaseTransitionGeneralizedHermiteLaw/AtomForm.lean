/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Defs
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Poisson reproduction and positivity of the pure-atom circle form
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

open Real (pi)

theorem atom_denom_pos (θ : ℝ) : 0 < 3 - 2 * √2 * Real.cos θ := by
  have h : √2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  nlinarith [Real.cos_le_one θ, Real.sqrt_nonneg 2]

theorem atom_distance (θ : ℝ) :
    ‖circleMap 0 √2 θ - 1‖ ^ 2 = 3 - 2 * √2 * Real.cos θ ∧
    ‖2 - circleMap 0 √2 θ‖ ^ 2 = 2 * (3 - 2 * √2 * Real.cos θ) := by
  have h : ‖circleMap 0 √2 θ‖ ^ 2 = 2 := by simp [circleMap]
  constructor <;> rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub] <;>
    norm_num [Complex.normSq_eq_norm_sq, h, circleMap_zero_re] <;> ring

theorem atom_weight (θ : ℝ) :
    poissonKernel 0 1 (circleMap 0 √2 θ) = (3 - 2 * √2 * Real.cos θ)⁻¹ := by
  have h : ‖circleMap 0 √2 θ‖ ^ 2 = 2 := by simp [circleMap]
  rw [poissonKernel_def, sub_zero, sub_zero, h, (atom_distance θ).1]
  norm_num

theorem poisson_mean {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 √2)) :
    (2 * pi)⁻¹ * ∫ θ in (-pi)..pi,
      (3 - 2 * √2 * Real.cos θ)⁻¹ * (f (circleMap 0 √2 θ)).re = (f 1).re := by
  have hp := InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul
    (f := fun z => (f z).re) (c := 0) (R := √2) (w := 1)
    (fun x hx => (hf x hx).harmonicAt_re) (by simp [Real.lt_sqrt])
  have hper : Function.Periodic (fun θ =>
      (3 - 2 * √2 * Real.cos θ)⁻¹ * (f (circleMap 0 √2 θ)).re) (2*pi) :=
    fun θ => by dsimp only; rw [Real.cos_add_two_pi, periodic_circleMap 0 √2 θ]
  have he := hper.intervalIntegral_add_eq (-pi) 0
  rw [show -pi + 2*pi = pi by ring, zero_add] at he
  rw [he]
  simpa only [Real.circleAverage, Pi.smul_apply', smul_eq_mul, atom_weight] using hp

theorem atomForm_eq (d : ℕ) (q : ℝ[X]) :
    atomForm d q = (2*pi)⁻¹ * ∫ θ in (-pi)..pi,
      ‖aeval (circleMap 0 √2 θ) q‖ ^ 2 * ((3 - 2 * √2 * Real.cos θ) ^ d)⁻¹ := by
  simp only [atomForm, circleForm, circleMap_zero]

theorem atomForm_continuous (d : ℕ) (q : ℝ[X]) :
    Continuous fun θ => ‖aeval (circleMap 0 √2 θ) q‖ ^ 2 * ((3 - 2 * √2 * Real.cos θ) ^ d)⁻¹ := by
  have hc : Continuous fun z : ℂ => aeval z q := q.differentiable_aeval.continuous
  exact ((hc.comp (by unfold circleMap; fun_prop)).norm.pow 2).mul
    (Continuous.inv₀ (by fun_prop) fun θ => (pow_pos (atom_denom_pos θ) _).ne')

theorem atomForm_nonneg (d : ℕ) (q : ℝ[X]) : 0 ≤ atomForm d q := by
  rw [atomForm_eq]
  apply mul_nonneg (by positivity)
  exact intervalIntegral.integral_nonneg_of_forall (by linarith [Real.pi_pos])
    fun θ => mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (pow_pos (atom_denom_pos θ) _).le)

theorem atomForm_pos (d : ℕ) {q : ℝ[X]} (hq : q ≠ 0) : 0 < atomForm d q := by
  have hπ : -pi < pi := by linarith [Real.pi_pos]
  rw [atomForm_eq]
  apply mul_pos (by positivity)
  refine intervalIntegral.integral_pos hπ (atomForm_continuous d q).continuousOn
    (fun θ _ => mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (pow_pos (atom_denom_pos θ) _).le)) ?_
  by_contra! he
  apply hq
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ ((Set.Ico_infinite hπ).image
    (injOn_circleMap_of_abs_sub_le' (c := 0) (R := √2) (by positivity) (by linarith)))
  rintro _ ⟨θ, hθ, rfl⟩
  have hh := he θ (Set.Ico_subset_Icc_self hθ)
  simp only [Set.mem_ofPred_eq, Polynomial.map_zero, eval_zero, eval_map, ← aeval_def]
  by_contra hn
  exact (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hn)) (inv_pos.mpr
    (pow_pos (atom_denom_pos θ) d))).not_ge hh

end SpectralPhaseTransitionGeneralizedHermiteLaw
