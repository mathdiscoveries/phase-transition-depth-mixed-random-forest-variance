/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.AtomForm
public import SpectralPhaseTransitionGeneralizedHermiteLaw.ForestZero

/-!
# Exact minimum of the limiting pure-atom form for all degrees at least d − 1
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

open Real (pi)

theorem norm_difference_ratio (u v : ℂ) (hv : v ≠ 0) :
    ‖u‖ ^ 2 - ‖u - v‖ ^ 2 = ‖v‖ ^ 2 * (2 * (u / v) - 1).re := by
  have h (z : ℂ) : ‖z‖ ^ 2 - ‖z - 1‖ ^ 2 = (2 * z - 1).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    norm_num
    ring
  rw [← h, show u / v - 1 = (u-v) / v by rw [sub_div, div_self hv], norm_div, norm_div]
  have := norm_ne_zero_iff.mpr hv
  field_simp

theorem atom_eval_one {q : ℝ[X]} (hq : q.eval 1 = 1) : aeval (1 : ℂ) q = 1 := by
  simpa [hq] using aeval_algebraMap_apply ℂ (1 : ℝ) q

/-- The pole at two is outside the closed disk of integration. -/
theorem atom_analytic (q : ℝ[X]) (n : ℕ) :
    AnalyticOnNhd ℂ (fun z : ℂ => 2 * (aeval z q / (2 - z)^n) - 1) (Metric.closedBall 0 √2) := by
  intro z hz
  have hn : 2 - z ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he, Metric.mem_closedBall, dist_zero_right] at hz
    norm_num at hz
  have hq : AnalyticAt ℂ (fun w : ℂ => aeval w q) z := q.differentiable_aeval.analyticAt z
  exact (analyticAt_const.mul (hq.div ((analyticAt_const.sub analyticAt_id).pow n)
    (pow_ne_zero n hn))).sub analyticAt_const

/-- Poisson reproduction at one makes the excess over the candidate exactly the
energy of the polynomial difference. -/
theorem atom_excess (n : ℕ) {q : ℝ[X]} (hq : q.eval 1 = 1) :
    atomForm (n+1) q - atomForm (n+1) (q - (2-X)^n) = 2^n := by
  let f := fun z : ℂ => 2 * (aeval z q / (2-z)^n) - 1
  have hp := poisson_mean (atom_analytic q n)
  have hf : f 1 = 1 := by simp [f, atom_eval_one hq, show (2:ℂ) - 1 = 1 by norm_num]
  change _ = (f 1).re at hp
  rw [hf, Complex.one_re] at hp
  rw [atomForm_eq, atomForm_eq, ← mul_sub, ← intervalIntegral.integral_sub
    ((atomForm_continuous _ _).intervalIntegrable _ _)
    ((atomForm_continuous _ _).intervalIntegrable _ _)]
  calc
    _ = (2*pi)⁻¹ * ∫ θ in (-pi)..pi, 2^n *
        ((3 - 2 * √2 * Real.cos θ)⁻¹ * (f (circleMap 0 √2 θ)).re) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      have hh := atom_denom_pos θ
      have hn : 2 - circleMap 0 √2 θ ≠ 0 := by
        intro h
        have he := (atom_distance θ).2
        rw [h, norm_zero] at he
        linarith
      simp only [map_sub, map_pow, map_ofNat, aeval_X, ← sub_mul]
      rw [norm_difference_ratio _ _ (pow_ne_zero n hn), norm_pow, ← pow_mul, mul_comm n 2,
        pow_mul, (atom_distance θ).2, mul_pow, pow_succ]
      unfold f
      field_simp
    _ = 2^n := by rw [intervalIntegral.integral_const_mul, mul_left_comm, hp, mul_one]

theorem atom_candidate (n : ℕ) : atomForm (n+1) ((2-X)^n) = 2^n := by
  have he := atom_excess n (q := (2-X)^n) (by simp [show (2:ℝ) - 1 = 1 by norm_num])
  simpa [atomForm, circleForm] using he

theorem atom_strict {q : ℝ[X]} (hq : q.eval 1 = 1) (n : ℕ) (hne : q ≠ (2-X)^n) :
    2^n < atomForm (n+1) q := by
  linarith [atom_excess n hq, atomForm_pos (n+1) (sub_ne_zero.mpr hne)]

theorem atom_candidate_degree (n : ℕ) : ((2-X : ℝ[X])^n).natDegree = n := by
  rw [natDegree_pow, ← natDegree_neg, neg_sub, show (2 : ℝ[X]) = C 2 by rw [map_ofNat],
    natDegree_sub_C, natDegree_X, mul_one]

/-- Finite-degree saturation of the limiting form, including equality and uniqueness. -/
theorem atom_limit_saturation (d k : ℕ) [NeZero d] (hk : d - 1 ≤ k) :
    mixMin (atomForm d) 1 k = 2 ^ (d - 1) ∧
    IsMixMinimizer (atomForm d) 1 k ((2 - X) ^ (d - 1)) ∧
    ∀ p, IsMixMinimizer (atomForm d) 1 k p → p = (2-X)^(d-1) := by
  cases d with
  | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
  | succ n =>
    simp only [Nat.add_sub_cancel] at hk ⊢
    have hq : (2-X)^n ∈ admissible k :=
      ⟨(atom_candidate_degree n).trans_le hk, by simp [show (2:ℝ) - 1 = 1 by norm_num]⟩
    have hmin : IsMixMinimizer (atomForm (n+1)) 1 k ((2-X)^n) := by
      refine ⟨hq, fun p hp => ?_⟩
      rw [one_mul, one_mul, atom_candidate]
      by_cases hn : p = (2-X)^n
      · rw [hn, atom_candidate]
      exact (atom_strict hp.2 n hn).le
    refine ⟨?_, hmin, ?_⟩
    · rw [mixMin, ← atom_candidate n]
      apply IsLeast.csInf_eq
      exact ⟨⟨_, hq, by simp⟩, by
        rintro _ ⟨p, hp, rfl⟩
        simpa only [one_mul] using hmin.2 p hp⟩
    · intro p hp
      by_contra hn
      have h := hp.2 _ hq
      rw [one_mul, one_mul, atom_candidate] at h
      exact (atom_strict hp.1.2 n hn).not_ge h

theorem atom_strict_improvement (d : ℕ) (hd : 2 ≤ d) : (2 : ℝ) ^ (d-1) < atomForm d 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  apply atom_strict (by simp)
  intro he
  have h := congrArg natDegree he
  rw [natDegree_one, atom_candidate_degree] at h
  omega

end SpectralPhaseTransitionGeneralizedHermiteLaw
