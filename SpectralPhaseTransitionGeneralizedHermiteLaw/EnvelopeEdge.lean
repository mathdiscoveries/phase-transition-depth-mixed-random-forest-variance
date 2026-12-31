/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Envelope
public import SpectralPhaseTransitionGeneralizedHermiteLaw.StationaryTest

/-!
# Uniform control of the endpoint weights for all scalar iterates
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem edge_integral {e : ℝ} (he : 0 < e) : ∫ x, edgeWeight e x ∂unitMeasure ≤ 2 := by
  have hi : Integrable (fun x : ℝ => x ^ (-(1/2):ℝ)) unitMeasure :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  have hj : Integrable (edgeWeight e) unitMeasure := by
    refine Integrable.of_bound (C:=(√e)⁻¹) (by unfold edgeWeight; fun_prop) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (edgeWeight_nonneg _ _),edgeWeight]
    exact inv_anti₀ (Real.sqrt_pos.mpr he) (Real.sqrt_le_sqrt (le_max_left _ _))
  refine (integral_mono_ae hj hi ?_).trans_eq ?_
  · filter_upwards [ae_unit_mem] with x hx
    rw [Real.rpow_neg hx.1.le,← Real.sqrt_eq_rpow,edgeWeight]
    exact inv_anti₀ (Real.sqrt_pos.mpr hx.1) (Real.sqrt_le_sqrt (le_max_right _ _))
  · rw [unitMeasure,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by norm_num))]
    norm_num

theorem endpoint_integral {e : ℝ} (he : 0 < e) : ∫ x, endpointTest e x ∂unitMeasure ≤ 4 := by
  have hc : Continuous (edgeWeight e) := by
    unfold edgeWeight
    exact (continuous_const.max continuous_id).sqrt.inv₀
      fun x => (Real.sqrt_pos.mpr (he.trans_le (le_max_left _ _))).ne'
  have h := edge_integral he
  rw [unitMeasure,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one] at h
  unfold endpointTest unitMeasure
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      ((show Continuous fun x => edgeWeight e (1-x) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left (f:=edgeWeight e),sub_self,sub_zero]
  linarith

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem envelope_edge_step (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) {δ e : ℝ}
    (hδ : 0 < δ) (he : 0 < e) (n : ℕ) :
    ∫ x, endpointTest e x * (envelope ν (n+1) x).re ∂unitMeasure ≤
      (∫ v, edgeCharge δ v ∂ν) * (∫ x, endpointTest e x * (envelope ν n x).re ∂unitMeasure) +
        2*(√δ)⁻¹ * growthFactor ν ^ n := by
  let b := ∫ v, edgeCharge δ v ∂ν
  have hm := measurable_endpointTest e
  have ht := endpointTest_bound he
  have hj := integrable_test_re (envelope ν n) hm ht
  have hk : Integrable (fun x => (envelope ν n x).re) unitMeasure := ((Lp.memLp (envelope ν n)).integrable one_le_two).re
  have hp := integrable_test_re (envelope ν n) (measurable_pullTest hm)
    (pullTest_bound hν ht)
  rw [envelope_succ,transfer_test hν _ hm ht,← envelope_mass hν n,← integral_const_mul,
    ← integral_const_mul,← integral_add (hj.const_mul b) (hk.const_mul _)]
  apply integral_mono_ae hp ((hj.const_mul b).add (hk.const_mul _))
  filter_upwards [ae_unit_mem,envelope_pos hν n] with x hx hn
  simp only [Pi.add_apply,← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ ((norm_nonneg _).trans hn)
  have hv := (integrable_edgeCharge ν δ).mul_const (endpointTest e x)
  refine (integral_mono_ae (integrable_cutTest hν hm ht x)
    (hv.add (integrable_const (2*(√δ)⁻¹))) (hν.mono fun v h =>
      edgeCharge_bound he hδ ⟨hx.1.le,hx.2.le⟩ h)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hv (integrable_const _),integral_mul_const,integral_const,probReal_univ,one_smul]

/-- Uniformity in the truncation permits removal of the cutoff in the dual estimate. -/
theorem envelope_edge (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ e : ℝ, 0 < e →
      ∫ x, endpointTest e x * (envelope ν n x).re ∂unitMeasure ≤ K * growthFactor ν ^ n := by
  obtain ⟨δ,hδ,hd⟩ := exists_edgeCharge hν
  let b := ∫ v, edgeCharge δ v ∂ν
  let K := max 4 (2*(√δ)⁻¹ / (growthFactor ν - b))
  have hb : 0 ≤ b := integral_nonneg fun v => by unfold edgeCharge; split <;> norm_num
  have hK : 4 ≤ K := le_max_left _ _
  have hs : b*K + 2*(√δ)⁻¹ ≤ K * growthFactor ν := by
    have := (div_le_iff₀ (sub_pos.mpr hd)).mp (show 2*(√δ)⁻¹ / (growthFactor ν - b) ≤ K from
      le_max_right _ _)
    change 2*(√δ)⁻¹ ≤ K * (growthFactor ν - b) at this
    linarith
  have ha := one_lt_growthFactor hν
  refine ⟨K,by linarith,fun n e he => ?_⟩
  induction n with
  | zero =>
    rw [pow_zero,mul_one]
    refine le_trans (le_of_eq ?_) ((endpoint_integral he).trans hK)
    apply integral_congr_ae
    filter_upwards [envelope_zero (ν:=ν)] with x hx
    simp [hx]
  | succ n ih =>
    refine (envelope_edge_step hν hδ he n).trans
      ((add_le_add_left (mul_le_mul_of_nonneg_left ih hb) _).trans ?_)
    rw [← mul_assoc,← add_mul,pow_succ',← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (pow_nonneg (by linarith) _)

end SpectralPhaseTransitionGeneralizedHermiteLaw
