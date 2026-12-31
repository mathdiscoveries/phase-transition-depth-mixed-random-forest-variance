/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.MixedMoment

/-!
# Endpoint integrability and exponential growth of higher vertical moments
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {a ε : ℝ} {g : ℝ → ℝ} {p : ℝ≥0∞}

/-- The choice of exponent leaves an integrable inverse square root at either endpoint. -/
theorem split_moment (hg : IsUnitDensity g) (hp : 1 < p) (hgp : MemLp g p unitMeasure) :
    ∃ q : ℝ, 1 < q ∧
      (∫⁻ v, ENNReal.ofReal (v^(1-q)+(1-v)^(1-q)) ∂densityLaw g) < ⊤ := by
  obtain ⟨t,ht,hi⟩ := density_moment hp hgp
  let r := Real.conjExponent (t+1)
  have hr : (t+1).HolderConjugate r := Real.HolderConjugate.conjExponent (by linarith)
  have hrp := hr.symm.pos
  let q := 1 + (1/2)/r
  have he : (1-q)*r = -(1/2) := by unfold q; field_simp; ring
  have hj : Integrable (fun x : ℝ => x ^ (-(1/2):ℝ)) unitMeasure :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  have hk : Integrable (fun x : ℝ => (1-x) ^ (-(1/2):ℝ)) unitMeasure := by
    have hu := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hj
    have hv := hu.comp_sub_left 1
    simp only [sub_self, sub_zero] at hv
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hv.symm
  have hl (f : ℝ → ℝ) (hf : Measurable f) (hf' : ∀ᵐ x ∂unitMeasure, 0 < f x)
      (hfi : Integrable (fun x => f x ^ (-(1/2):ℝ)) unitMeasure) :
      (∫⁻ x, ENNReal.ofReal (f x ^ (1-q)) ∂densityLaw g) < ⊤ := by
    rw [densityLaw,lintegral_withDensity_eq_lintegral_mul₀ hg.1.aemeasurable.ennreal_ofReal (by fun_prop)]
    refine lt_of_le_of_lt (ENNReal.lintegral_mul_le_Lp_mul_Lq unitMeasure hr
      hg.1.aemeasurable.ennreal_ofReal (by fun_prop)) ?_
    apply ENNReal.mul_lt_top
    · apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
      refine ne_of_eq_of_ne ?_ ((lintegral_ofReal_ne_top_iff_integrable hi.1 (by filter_upwards with x; simp only [Pi.zero_apply]; positivity)).mpr hi)
      apply lintegral_congr_ae
      filter_upwards [hg.2.1] with x hx
      rw [Real.norm_of_nonneg hx,ENNReal.ofReal_rpow_of_nonneg hx (by positivity)]
    · apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
      refine ne_of_eq_of_ne ?_ ((lintegral_ofReal_ne_top_iff_integrable hfi.1 (by filter_upwards [hf'] with x hx; exact (Real.rpow_pos_of_pos hx _).le)).mpr hfi)
      apply lintegral_congr_ae
      filter_upwards [hf'] with x hx
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hx _),← Real.rpow_mul hx.le,he]
  refine ⟨q,by unfold q; exact lt_add_of_pos_right _ (by positivity),?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_add_le) ?_
  rw [lintegral_add_left (by fun_prop)]
  exact ENNReal.add_lt_top.mpr ⟨hl id measurable_id (ae_unit_mem.mono fun _ h => h.1) hj,
    hl (fun x => 1-x) (by fun_prop) (ae_unit_mem.mono fun _ h => sub_pos.mpr h.2) hk⟩

theorem seed_moment {q : ℝ} (hq : 0 < q) :
    vMoment q gapSeed ≤ (2:ℝ≥0∞)^q := by
  refine (show vMoment q gapSeed ≤ ∫⁻ _ : ℝ, (2:ℝ≥0∞)^q ∂unitMeasure from ?_).trans_eq (by simp)
  apply lintegral_mono_ae
  filter_upwards [seed_section] with x hx
  exact ENNReal.rpow_le_rpow hx hq.le

/-- Iterate the averaging bound through the normalized powers and the last density step. -/
theorem scatter_moments (ha : a ∈ Set.Ioo (0:ℝ) 1) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (hg : IsUnitDensity g) (hp : 1 < p) (hgp : MemLp g p unitMeasure) :
    ∃ q : ℝ, 1 < q ∧ ∃ K R : ℝ≥0∞, K ≠ ⊤ ∧ R ≠ ⊤ ∧
      ∀ n, vMoment q (scatterTerm a ε g n) ≤ K * R^n := by
  obtain ⟨q,hq,ht⟩ := split_moment hg hp hgp
  have hq' := zero_lt_one.trans hq
  let ν := mixLaw ε (Measure.dirac a) g
  have : IsProbabilityMeasure ν := mixLaw_prob hε hg
  have := densityLaw_prob hg
  let c := (((√2 * ε)⁻¹ : ℝ) : ℂ)
  let b := (((1-ε)/(√2 * ε) : ℝ) : ℂ)
  let F := fun v : ℝ => ENNReal.ofReal (v^(1-q)+(1-v)^(1-q))
  let R := (‖c‖ₑ^2)^q * ∫⁻ v, F v ∂ν
  let K := (‖b‖ₑ^2)^q * ∫⁻ v, F v ∂densityLaw g
  have hR : (∫⁻ v, F v ∂ν) < ⊤ := by
    unfold ν mixLaw
    rw [lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,lintegral_dirac]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ENNReal.ofReal_lt_top,ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht⟩
  have hu (n : ℕ) : vMoment q (orbit ν ε n) ≤ (2:ℝ≥0∞)^q * R^n := by
    induction n with
    | zero => simpa [orbit] using seed_moment hq'
    | succ n ih =>
      rw [orbit,pow_succ',mul_apply_eq_comp,smul_apply,← orbit,vMoment_smul q hq']
      refine (mul_le_mul_right (moment_average (mixed_atom_ae ha ε g) _ hq) _).trans ?_
      rw [← mul_assoc]
      exact (mul_le_mul_right ih R).trans_eq (by rw [pow_succ, mul_comm R, mul_assoc])
  refine ⟨q,hq,K * (2:ℝ≥0∞)^q,R,?_,?_,fun n => ?_⟩
  · exact (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hq'.le (by finiteness)) ht)
      (ENNReal.rpow_lt_top_of_nonneg hq'.le (by finiteness))).ne
  · exact (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq'.le (by finiteness)) hR).ne
  · change vMoment q (b • stripOp (densityLaw g) (orbit ν ε n)) ≤ _
    rw [vMoment_smul q hq']
    refine (mul_le_mul_right (moment_average (densityLaw_ae g) _ hq) _).trans ?_
    rw [← mul_assoc, mul_assoc K]
    exact mul_le_mul_right (hu n) K

end SpectralPhaseTransitionGeneralizedHermiteLaw
