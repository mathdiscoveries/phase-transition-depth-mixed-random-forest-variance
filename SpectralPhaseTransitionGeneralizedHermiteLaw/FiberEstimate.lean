/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.FourierPair
public import SpectralPhaseTransitionGeneralizedHermiteLaw.GapProduct
public import SpectralPhaseTransitionGeneralizedHermiteLaw.AwayPowers

/-!
# Approximating the normalized spatial vectors by the local projection
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat Classical


local notation "E" => Lp ℂ 2 unitMeasure

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {v : ℝ → E}

noncomputable section

/-- Remove the exponential rate from each one-axis vector. -/
def normalizedFiber (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) (t : ℝ) : E :=
  ((growthFactor ν : ℂ)⁻¹)^n • fiberVector ν n t

/-- Local projection truncated to the closed frequency interval. -/
def leadingFiber (ν : Measure ℝ) (v : ℝ → E) (δ : ℝ) (n : ℕ) (t : ℝ) : E :=
  if t ∈ Metric.closedBall (0:ℝ) δ then
    charFun (logLengthLaw ν) t ^ n • (spatialMass (seed_frequency_mem t).toLp • v t)
  else 0

theorem norm_scaled_power {A R C : ℝ} (hA : 0 < A) {T : E →L[ℂ] E}
    (n : ℕ) (ht : ‖T^n‖ ≤ C * R^n) (x : E) :
    ‖((A:ℂ)⁻¹)^n • (T^n) x‖ ≤ C * (R/A)^n * ‖x‖ := by
  rw [norm_smul,norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg hA.le]
  refine (mul_le_mul_of_nonneg_left (((T^n).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ht (norm_nonneg x))) (by positivity : 0 ≤ (A⁻¹)^n)).trans_eq ?_
  rw [div_pow,inv_pow,div_eq_mul_inv]
  ring

theorem fiber_estimate (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν))
    (hv : Continuous v) (he : v =ᶠ[𝓝 0] localVector ν)
    (hout : ∀ δ : ℝ, 0 < δ → ∃ R C : ℝ, 1 < R ∧ R < growthFactor ν ∧ 1 ≤ C ∧
      ∀ t ∉ Metric.closedBall (0:ℝ) δ, ∀ n : ℕ, ‖transferOp t ν ^ n‖ ≤ C * R^n) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ q L : ℝ, q ∈ Set.Ioo (0:ℝ) 1 ∧ 0 ≤ L ∧
      ∀ n t, ‖normalizedFiber ν n t - leadingFiber ν v δ n t‖ ≤
        L * q^n * ‖(seed_frequency_mem t).toLp‖ := by
  have ha := one_lt_growthFactor hν
  have hA := zero_lt_one.trans ha
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt (ENNReal.one_lt_ofReal.mpr ha) hs)
  have er := ENNReal.ofReal_toReal (hr'.trans_le le_top).ne
  rw [← er] at hr hr'
  obtain ⟨hr1,hr2⟩ := max_lt_iff.mp hr
  have hR := ENNReal.one_lt_ofReal.mp hr1
  obtain ⟨s,hs',hu⟩ := Metric.mem_nhds_iff.mp ((vector_region hν hs).and he)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs')] with δ hδ hd
  have hd' : 0 < δ := hδ
  let U := Metric.closedBall (0:ℝ) δ
  have hc : IsCompact U := isCompact_closedBall _ _
  obtain ⟨C,hC,hp⟩ := compact_remainder hν hc hR hr2
  obtain ⟨R,B,hb,hb',hB,ho⟩ := hout δ hd'
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hv.continuousOn
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self hd'.le))
  let J := 1 + ‖spatialMass‖ * M
  have hj : 0 ≤ J := by unfold J; positivity
  have hC' := zero_le_one.trans hC
  have hB' := zero_le_one.trans hB
  let q := max (r.toReal / growthFactor ν) (R / growthFactor ν)
  have hq : q ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨lt_max_of_lt_left (div_pos (by linarith) hA),
      max_lt ((div_lt_one hA).mpr ((ENNReal.ofReal_lt_ofReal_iff hA).mp hr'))
        ((div_lt_one hA).mpr hb')⟩
  refine ⟨q,C*J+B,hq,by positivity,fun n t => ?_⟩
  let f := (seed_frequency_mem t).toLp
  by_cases ht : t ∈ U
  · obtain ⟨⟨hz,hrv⟩,heq⟩ := hu (Metric.closedBall_subset_ball (show δ < s from hd) ht)
    have hu' : ‖f - spatialMass f • v t‖ ≤ J * ‖f‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul]
      refine (add_le_add le_rfl (mul_le_mul (spatialMass.le_opNorm f) (hM t ht)
        (norm_nonneg _) (by positivity))).trans_eq ?_
      unfold J
      ring
    rw [normalizedFiber,fiberVector,leadingFiber,ite_eq_left ht,transfer_decompose hν t hz hrv,
      ← heq,smul_add,massFactor_charFun hν,mul_pow,← smul_smul,add_sub_cancel_left]
    refine (norm_scaled_power hA n (hp t ht n) _).trans ?_
    have hr0 : 0 < r.toReal := by linarith
    refine (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ C * (r.toReal/growthFactor ν)^n)).trans ?_
    rw [show C * (r.toReal/growthFactor ν)^n * (J * ‖f‖) =
      C*J * (r.toReal/growthFactor ν)^n * ‖f‖ by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_right hB')
      (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _) (by positivity) (by positivity))
        (norm_nonneg _)
  · rw [leadingFiber,ite_eq_right ht,sub_zero]
    refine (norm_scaled_power hA n (ho t ht n) f).trans ?_
    have hR' : 0 < R := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_left (mul_nonneg hC' hj))
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (by positivity) (by positivity))
        (norm_nonneg _)

end


end SpectralPhaseTransitionGeneralizedHermiteLaw
