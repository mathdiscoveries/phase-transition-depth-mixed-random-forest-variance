/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Fredholm

/-!
# Spectral identity and essential-radius bound for all split laws
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- The mass functional gives the point-spectrum bound after taking absolute values. -/
theorem eigenvalue_le_growth (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) {z : ℂ}
    {h : Lp ℂ 2 unitMeasure} (hn : h ≠ 0) (he : transferOp t ν h = z • h) :
    ‖z‖ ≤ growthFactor ν := by
  let G := fun x => (‖h x‖:ℂ)
  have hg : MemLp G 2 unitMeasure := by
    have hh := (Lp.stronglyMeasurable h).measurable
    apply (Lp.memLp h).mono (by unfold G; fun_prop)
    exact Eventually.of_forall fun x => by simp [G]
  let g := hg.toLp G
  have hd : ∀ᵐ x ∂unitMeasure, ‖h x‖ ≤ (g x).re := by
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [show g x = G x from hx, Complex.ofReal_re]
  have hh := transfer_domination (m := ν) le_rfl (ae_iff.mp hν) t hd
  rw [he] at hh
  have hi := ((Lp.memLp h).integrable one_le_two).norm
  have hp : 0 < ∫ x, ‖h x‖ ∂unitMeasure := by
    refine lt_of_le_of_ne (integral_nonneg fun _ => norm_nonneg _) ?_
    intro hx
    have hz := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x => norm_nonneg (h x)) hi).mp hx.symm
    apply hn
    apply Lp.ext
    filter_upwards [hz,Lp.coeFn_zero ℂ 2 unitMeasure] with x hx' hy
    rw [hy]
    exact norm_eq_zero.mp hx'
  apply le_of_mul_le_mul_right _ hp
  rw [← integral_const_mul]
  have hj := (Lp.memLp (transferOp 0 ν g)).integrable one_le_two
  refine (integral_mono_ae (hi.const_mul _) hj.re ?_).trans_eq ?_
  · filter_upwards [hh,Lp.coeFn_smul z h] with x hx hy
    rwa [hy,Pi.smul_apply,norm_smul] at hx
  · rw [integral_re hj,transfer_mass hν,integral_congr_ae (show g =ᵐ[unitMeasure] G from
      hg.coeFn_toLp)]
    unfold G
    rw [integral_complex_ofReal,← Complex.ofReal_mul]
    rfl

theorem essential_radius_bound (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) :
    essRadius (transferOp t ν) ≤ max 1 (singularRadius ν) := by
  apply iSup₂_le
  intro z hz
  by_contra! hn
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
  have h : 1 < ‖z‖ := by
    change 1 < ‖z‖ₑ at h₁
    rwa [← ofReal_norm,ENNReal.one_lt_ofReal] at h₁
  obtain ⟨U,K,he,hu,hk⟩ := transfer_fredholm hν t h h₂
  apply hz
  rw [he]
  exact inverse_mod_compact U K hu hk

theorem spectral_radius_bound (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) :
    spectralRadius ℂ (transferOp t ν) ≤ max (ENNReal.ofReal (growthFactor ν)) (singularRadius ν) := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun z hz => ?_
  by_contra! hn
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
  have h : growthFactor ν < ‖z‖ := by
    change _ < ‖z‖ₑ at h₁
    rw [← ofReal_norm] at h₁
    exact lt_of_not_ge fun e => h₁.not_ge (ENNReal.ofReal_le_ofReal e)
  obtain ⟨U,K,he,hu,hk⟩ := transfer_fredholm hν t ((one_lt_growthFactor hν).trans h) h₂
  apply spectrum.mem_iff.mp hz
  change IsUnit (z • 1 - transferOp t ν)
  rw [he]
  apply unit_sub_compact U K hu hk
  intro f hf
  rw [← he,sub_apply,smul_apply,one_apply_eq_self,sub_eq_zero] at hf
  by_contra hne
  exact h.not_ge (eigenvalue_le_growth hν t hne hf.symm)

/-- The operator statements of Theorem 1(1), without the forest growth estimate. -/
theorem spectral_identity (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1) = 1) :
    spectralRadius ℂ (transferOp 0 ν) =
        max (ENNReal.ofReal (growthFactor ν)) (singularRadius ν) ∧
    (∀ t : ℝ, essRadius (transferOp t ν) ≤ max 1 (singularRadius ν)) ∧
    (∀ t : ℝ, spectralRadius ℂ (transferOp t ν) ≤
        max (ENNReal.ofReal (growthFactor ν)) (singularRadius ν)) := by
  have ha := ae_unit_of_prob hν
  exact ⟨le_antisymm (spectral_radius_bound ha 0) (spectral_comparisons ν hν).1,
    essential_radius_bound ha,spectral_radius_bound ha⟩

end SpectralPhaseTransitionGeneralizedHermiteLaw
