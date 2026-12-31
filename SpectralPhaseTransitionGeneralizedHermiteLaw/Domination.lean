/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import SpectralPhaseTransitionGeneralizedHermiteLaw.SpectralLower
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Congr

/-!
# Pointwise comparison, powers and spectral lower bounds
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem branch_domination (t : ℝ) {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) (x : ℝ)
    {h g : ℝ → ℂ} (he : ∀ z, ‖h z‖ ≤ (g z).re) :
    ‖branchValue t h x v‖ ≤ (branchValue 0 g x v).re := by
  have hb (a : ℝ) (ha : 0 < a) (z : ℝ) :
      ‖(a:ℂ)^(-(1/2)+Complex.I*t:ℂ) * h z‖ ≤
        ((a:ℂ)^(-(1/2)+Complex.I*(0:ℝ):ℂ) * g z).re := by
    have heq : (a:ℂ)^(-(1/2)+Complex.I*(0:ℝ):ℂ) = ↑(a ^ (-(1/2):ℝ)) := by
      rw [Complex.ofReal_cpow ha.le]
      push_cast
      simp
    rw [heq, Complex.re_ofReal_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha]
    have hik : (-(1/2)+Complex.I*t:ℂ).re = -(1/2) := by simp
    rw [hik]
    exact mul_le_mul_of_nonneg_left (he z) (Real.rpow_nonneg ha.le _)
  rcases lt_trichotomy x v with hx | rfl | hx
  · simp only [branchValue,hx,hx.not_gt,↓reduceIte,add_zero]
    exact hb v hv.1 _
  · simp [branchValue]
  · simp only [branchValue,hx,hx.not_gt,↓reduceIte,zero_add]
    exact hb (1-v) (sub_pos.mpr hv.2) _

variable {m ν : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure ν]

theorem transfer_domination (hm : m ≤ ν) (hν : ν (Set.Ioo 0 1)ᶜ = 0)
    (t : ℝ) {h g : Lp ℂ 2 unitMeasure} (he : ∀ᵐ x ∂unitMeasure, ‖h x‖ ≤ (g x).re) :
    ∀ᵐ x ∂unitMeasure, ‖transferOp t m h x‖ ≤ (transferOp 0 ν g x).re := by
  let G := fun x => if ‖h x‖ ≤ (g x).re then g x else (‖h x‖:ℂ)
  have hh := (Lp.stronglyMeasurable h).measurable
  have hg := (Lp.stronglyMeasurable g).measurable
  have hG : Measurable G := Measurable.ite (measurableSet_le hh.norm (Complex.continuous_re.measurable.comp hg)) hg (by fun_prop)
  have hge : ∀ x, ‖h x‖ ≤ (G x).re := by
    intro x
    unfold G
    split <;> simp_all only [Complex.ofReal_re, le_refl]
  have heq : g =ᵐ[unitMeasure] G := he.mono fun x hx => (ite_eq_left hx).symm
  have hm' : m (Set.Ioo 0 1)ᶜ = 0 := nonpos_iff_eq_zero.mp ((hm _).trans_eq hν)
  obtain ⟨hi,hr⟩ := transferOp_spec hm' t h
  obtain ⟨hj,hs⟩ := transferOp_spec hν 0 g
  filter_upwards [hi, hr, hj, hs, branchValue_congr hν 0 hg hG heq] with x hix hrx hjx hsx hcx
  have hd : ∀ᵐ a ∂ν, ‖branchValue t h x a‖ ≤ (branchValue 0 g x a).re := by
    filter_upwards [hcx,ae_mem_unit hν] with a ha hv
    rw [ha]
    exact branch_domination t hv x hge
  rw [hrx, hsx]
  have hir : Integrable (fun a => (branchValue 0 g x a).re) ν := hjx.re
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hix.norm (hir.mono_measure hm) (hd.filter_mono (ae_mono hm))).trans ?_)
  refine (integral_mono_measure hm (hd.mono fun a ha => (norm_nonneg _).trans ha) hir).trans_eq ?_
  exact integral_re hjx

theorem power_domination (hm : m ≤ ν) (hν : ν (Set.Ioo 0 1)ᶜ = 0) (t : ℝ)
    {h g : Lp ℂ 2 unitMeasure} (he : ∀ᵐ x ∂unitMeasure, ‖h x‖ ≤ (g x).re) (n : ℕ) :
    ∀ᵐ x ∂unitMeasure, ‖(transferOp t m ^ n) h x‖ ≤ ((transferOp 0 ν ^ n) g x).re := by
  induction n with
  | zero => simpa only [pow_zero, one_apply_eq_self] using he
  | succ n ih =>
    rw [pow_succ',pow_succ' (transferOp 0 ν), mul_apply_eq_comp, mul_apply_eq_comp]
    exact transfer_domination hm hν t ih

theorem power_norm_le (hm : m ≤ ν) (hν : ν (Set.Ioo 0 1)ᶜ = 0) (t : ℝ) (n : ℕ) :
    ‖transferOp t m ^ n‖ ≤ ‖transferOp 0 ν ^ n‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro h
  let G := fun x => (‖h x‖:ℂ)
  have hg : MemLp G 2 unitMeasure := by
    have hh := (Lp.stronglyMeasurable h).measurable
    apply (Lp.memLp h).mono (by unfold G; fun_prop)
    exact Eventually.of_forall fun x => by simp [G]
  let g := hg.toLp G
  have he : ∀ᵐ x ∂unitMeasure, ‖h x‖ ≤ (g x).re := by
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [show g x = G x from hx, Complex.ofReal_re]
  have hn : ‖g‖ ≤ ‖h‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [show g x = G x from hx]
    simp [G]
  refine le_trans (b := ‖(transferOp 0 ν ^ n) g‖) ?_
    (((transferOp 0 ν ^ n).le_opNorm g).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
  exact Lp.norm_le_norm_of_ae_le ((power_domination hm hν t he n).mono fun _ hx =>
    hx.trans (Complex.re_le_norm _))

theorem radius_domination (hm : m ≤ ν) (hν : ν (Set.Ioo 0 1)ᶜ = 0) (t : ℝ) :
    spectralRadius ℂ (transferOp t m) ≤ spectralRadius ℂ (transferOp 0 ν) := by
  apply le_of_tendsto_of_tendsto (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius _)
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius _)
  exact Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (norm_nonneg _) (power_norm_le hm hν t n) (by positivity))

/-- Both lower bounds of Theorem 1(1), and reduction of the frequency upper bound
to the zero-frequency problem. -/
theorem spectral_comparisons (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Ioo 0 1) = 1) :
    max (ENNReal.ofReal (growthFactor μ)) (singularRadius μ) ≤ spectralRadius ℂ (transferOp 0 μ) ∧
    ∀ t, spectralRadius ℂ (transferOp t μ) ≤ spectralRadius ℂ (transferOp 0 μ) := by
  have ha := ae_unit_of_prob hμ
  have hc : μ (Set.Ioo 0 1)ᶜ = 0 := ae_iff.mp ha
  exact ⟨max_le (growth_le_radius ha) (radius_domination (μ.singularPart_le volume) hc 0),
    radius_domination le_rfl hc⟩

end SpectralPhaseTransitionGeneralizedHermiteLaw
