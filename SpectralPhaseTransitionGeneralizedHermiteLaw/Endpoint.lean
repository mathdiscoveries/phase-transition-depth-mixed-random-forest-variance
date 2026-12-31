/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Pull

/-!
# Truncated inverse square roots near the two endpoints
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- An inverse square root truncated at length `e`. -/
noncomputable def edgeWeight (e x : ℝ) := (√(max e x))⁻¹

/-- Sum of the two endpoint weights. -/
noncomputable def endpointTest (e x : ℝ) := edgeWeight e x + edgeWeight e (1-x)

/-- For a cut outside the central interval charge both branches to the input. -/
noncomputable def edgeCharge (δ v : ℝ) : ℝ := if v ∈ Set.Icc δ (1-δ) then 1 else 2

theorem measurable_endpointTest (e : ℝ) : Measurable (endpointTest e) := by
  unfold endpointTest edgeWeight
  fun_prop

theorem edgeWeight_nonneg (e x : ℝ) : 0 ≤ edgeWeight e x := by
  unfold edgeWeight
  positivity

theorem endpointTest_bound {e : ℝ} (he : 0 < e) (x : ℝ) :
    |endpointTest e x| ≤ 2 * (√e)⁻¹ := by
  rw [endpointTest,abs_of_nonneg (add_nonneg (edgeWeight_nonneg ..) (edgeWeight_nonneg ..)),two_mul]
  unfold edgeWeight
  gcongr <;> exact le_max_left ..

theorem edgeWeight_scale {e a b x : ℝ} (he : 0 < e) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hb : 0 ≤ b) : √a * edgeWeight e (b+a*x) ≤ edgeWeight e x := by
  have h : a * max e x ≤ max e (b+a*x) := by
    rw [mul_max_of_nonneg _ _ ha.1.le]
    exact max_le ((mul_le_of_le_one_left he.le ha.2.le).trans (le_max_left ..))
      ((le_add_of_nonneg_left hb).trans (le_max_right ..))
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul ha.1.le] at hs
  unfold edgeWeight
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀
    (Real.sqrt_pos.mpr (lt_max_of_lt_left he)) (Real.sqrt_pos.mpr (lt_max_of_lt_left he)), one_mul]
  exact hs

theorem edgeWeight_away {e a b x δ : ℝ} (hδ : 0 < δ) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hb : δ ≤ b) (hx : 0 ≤ x) :
    √a * edgeWeight e (b+a*x) ≤ (√δ)⁻¹ := by
  refine (mul_le_of_le_one_left (edgeWeight_nonneg ..) (Real.sqrt_le_one.mpr ha.2.le)).trans ?_
  unfold edgeWeight
  have h : δ ≤ max e (b+a*x) :=
    (hb.trans (le_add_of_nonneg_right (mul_nonneg ha.1.le hx))).trans (le_max_right ..)
  gcongr

theorem edgeCharge_bound {e δ x v : ℝ} (he : 0 < e) (hδ : 0 < δ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    cutTest (endpointTest e) x v ≤ edgeCharge δ v * endpointTest e x + 2 * (√δ)⁻¹ := by
  have hw : 1-v ∈ Set.Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hv.2, sub_lt_self _ hv.1⟩
  have hl := edgeWeight_scale (x := x) he hv (le_refl 0)
  have hr := edgeWeight_scale (x := 1-x) he hw (le_refl 0)
  rw [zero_add] at hl hr
  unfold cutTest endpointTest edgeCharge
  rw [show 1 - (v+(1-v)*x) = (1-v)*(1-x) by ring,
    show 1 - v*x = 1-v+v*(1-x) by ring]
  split_ifs with h
  · have h₁ := edgeWeight_away (x := x) (e := e) hδ hw h.1 hx.1
    have h₂ := edgeWeight_away (x := 1-x) (e := e) hδ hv
      (show δ ≤ 1-v by linarith [h.2]) (sub_nonneg.mpr hx.2)
    linarith
  · have h₁ := edgeWeight_scale (x := x) he hw hv.1.le
    have h₂ := edgeWeight_scale (x := 1-x) he hv hw.1.le
    linarith [show 0 ≤ (√δ)⁻¹ by positivity]

theorem integrable_edgeCharge (ν : Measure ℝ) [IsFiniteMeasure ν] (δ : ℝ) :
    Integrable (edgeCharge δ) ν := by
  apply Integrable.of_bound (C := 2)
  · exact (Measurable.ite measurableSet_Icc measurable_const measurable_const).aestronglyMeasurable
  · filter_upwards with x
    unfold edgeCharge
    split <;> norm_num

theorem exists_edgeCharge {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∫ v, edgeCharge δ v ∂ν < growthFactor ν := by
  let δ := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun n => ∫ v, edgeCharge (δ n) v ∂ν) atTop (𝓝 (∫ _v, (1:ℝ) ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 2)
      (fun n => (integrable_edgeCharge ν _).aestronglyMeasurable) (integrable_const _)
    · intro n
      filter_upwards with x
      unfold edgeCharge
      split <;> norm_num
    · filter_upwards [hν] with v hv
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hd.eventually (gt_mem_nhds hv.1),
        hd.eventually (gt_mem_nhds (sub_pos.mpr hv.2))] with n hn hn'
      exact (ite_eq_left (show v ∈ Set.Icc (δ n) (1-δ n) from ⟨hn.le, by linarith⟩)).symm
  simp only [integral_const,probReal_univ,one_smul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (one_lt_growthFactor hν))).exists
  exact ⟨δ n, by unfold δ; positivity, hn⟩

/-- Stationarity absorbs the large endpoint weights because the mean charge is below `A`. -/
theorem stationary_endpoint_bound {ν μ : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (hμ : IsStationary ν μ) :
    ∃ K : ℝ, 0 < K ∧ ∀ e : ℝ, 0 < e → ∫ x, endpointTest e x ∂μ ≤ K := by
  have := hμ.1
  obtain ⟨δ,hδ,hd⟩ := exists_edgeCharge hν
  let b := ∫ v, edgeCharge δ v ∂ν
  have hb : 0 < growthFactor ν - b := sub_pos.mpr hd
  refine ⟨2*(√δ)⁻¹ / (growthFactor ν - b), by positivity, fun e he => ?_⟩
  have hm := measurable_endpointTest e
  have ht := endpointTest_bound he
  have hi : Integrable (endpointTest e) μ :=
    Integrable.of_bound (C := 2*(√e)⁻¹) hm.aestronglyMeasurable (Eventually.of_forall ht)
  have hj : ∀ᵐ x ∂μ, x ∈ Set.Icc (0:ℝ) 1 :=
    ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Icc).mpr hμ.2.1)
  have ha : ∀ᵐ x ∂μ, pullTest ν (endpointTest e) x ≤ b * endpointTest e x + 2*(√δ)⁻¹ := by
    filter_upwards [hj] with x hx
    have hv := (integrable_edgeCharge ν δ).mul_const (endpointTest e x)
    refine (integral_mono_ae (integrable_cutTest hν hm ht x)
      (hv.add (integrable_const (2*(√δ)⁻¹))) (hν.mono fun v h => edgeCharge_bound he hδ hx h)).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add hv (integrable_const _),integral_mul_const,integral_const,probReal_univ,one_smul]
  have h := integral_mono_ae (integrable_pullTest hν hm ht)
    ((hi.const_mul b).add (integrable_const _)) ha
  simp only [Pi.add_apply] at h
  rw [← stationary_test hν hμ hm ht, integral_add (hi.const_mul b) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul] at h
  rw [le_div_iff₀ hb]
  linarith

end SpectralPhaseTransitionGeneralizedHermiteLaw
