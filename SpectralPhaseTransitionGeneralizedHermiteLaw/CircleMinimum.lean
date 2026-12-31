/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Minimum
public import SpectralPhaseTransitionGeneralizedHermiteLaw.CircleRecurrence

/-!
# Finite-degree minimizers of the limiting circle form
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

open Real (pi)

noncomputable section

/-- Weighted circle evaluation, with normalization for Lebesgue measure. -/
def circleEval (R : ℝ) (w : ℝ → ℝ) (P : ℝ[X]) (θ : ℝ) : ℂ :=
  (√((2*pi)⁻¹ * w θ) : ℝ) • aeval ((R : ℂ) * Complex.exp (θ * Complex.I)) P

/-- Measure used for the interval integral in the circle form. -/
def angleMeasure : Measure ℝ := volume.restrict (Set.Ioc (-pi) pi)

theorem circleEval_memLp (R : ℝ) {w : ℝ → ℝ} (hw : Continuous w) (P : ℝ[X]) :
    MemLp (circleEval R w P) 2 angleMeasure := by
  have hc : Continuous (circleEval R w P) := by
    have hp : Continuous fun z : ℂ => aeval z P := P.differentiable_aeval.continuous
    exact (Continuous.sqrt (continuous_const.mul hw)).smul (hp.comp (by fun_prop))
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  exact (hc.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

/-- Linear realization of the weighted circle form in a real Hilbert space. -/
def circleMapLp (R : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    ℝ[X] →ₗ[ℝ] Lp ℂ 2 angleMeasure where
  toFun P := (circleEval_memLp R hw P).toLp (circleEval R w P)
  map_add' P Q := by
    apply Lp.ext
    filter_upwards [(circleEval_memLp R hw (P+Q)).coeFn_toLp,
      (circleEval_memLp R hw P).coeFn_toLp, (circleEval_memLp R hw Q).coeFn_toLp,
      Lp.coeFn_add ((circleEval_memLp R hw P).toLp _) ((circleEval_memLp R hw Q).toLp _)]
      with θ h hp hq ha
    rw [h, ha, Pi.add_apply,hp,hq]
    simp [circleEval,smul_add]
  map_smul' c P := by
    apply Lp.ext
    filter_upwards [(circleEval_memLp R hw (c • P)).coeFn_toLp,
      (circleEval_memLp R hw P).coeFn_toLp,Lp.coeFn_smul c ((circleEval_memLp R hw P).toLp _)]
      with θ h hp ha
    rw [h,RingHom.id_apply,ha,Pi.smul_apply,hp]
    simp only [circleEval,map_smul]
    exact smul_comm _ _ _

theorem circleForm_norm (R : ℝ) {w : ℝ → ℝ} (hw : Continuous w) (hn : ∀ x, 0 ≤ w x)
    (P : ℝ[X]) : circleForm R w P = ‖circleMapLp R hw P‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,circleForm,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← integral_const_mul]
  apply integral_congr_ae
  have he : circleMapLp R hw P =ᵐ[angleMeasure] circleEval R w P := (circleEval_memLp R hw P).coeFn_toLp
  filter_upwards [he] with θ hθ
  rw [hθ, real_inner_self_eq_norm_sq, circleEval, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) (hn _))]
  ring

theorem atom_minimum (d k : ℕ) :
    0 < mixMin (atomForm d) 1 k ∧
    ∃ q, IsMixMinimizer (atomForm d) 1 k q ∧ atomForm d q = mixMin (atomForm d) 1 k ∧
      ∀ p, IsMixMinimizer (atomForm d) 1 k p → p = q := by
  let F := circleMapLp √2 (continuous_circleDensity d)
  have he (p : ℝ[X]) : atomForm d p = ‖F p‖^2 :=
    circleForm_norm _ _ (fun x => inv_nonneg.mpr (pow_pos (atom_denom_pos x) _).le) p
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    by_contra hn
    have h := atomForm_pos d hn
    rw [he,hp,norm_zero] at h
    norm_num at h
  simpa only [one_mul] using polynomial_minimum (Q := atomForm d) (H := 1)
    hi (fun p => by rw [one_mul,he]) k

end

end SpectralPhaseTransitionGeneralizedHermiteLaw
