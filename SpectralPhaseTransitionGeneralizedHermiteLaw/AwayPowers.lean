/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.PhaseStrict
public import SpectralPhaseTransitionGeneralizedHermiteLaw.UniformPowers

/-!
# Strict spectral bound and uniform decay relative to growth on compact sets away from zero
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- Outside the Fredholm disk a spectral value has to be the mass multiplier. -/
theorem frequency_radius_bound (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) :
    spectralRadius ℂ (transferOp t ν) ≤ max (max 1 (singularRadius ν)) ‖massFactor ν t‖ₑ := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun z hz => ?_
  by_contra! hn
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
  obtain ⟨h₃,h₄⟩ := max_lt_iff.mp h₁
  have h : 1 < ‖z‖ := by
    change 1 < ‖z‖ₑ at h₃
    rwa [← ofReal_norm,ENNReal.one_lt_ofReal] at h₃
  obtain ⟨U,K,he,hu,hk⟩ := transfer_fredholm hν t h h₄
  apply spectrum.mem_iff.mp hz
  change IsUnit (z • 1 - transferOp t ν)
  rw [he]
  apply unit_sub_compact U K hu hk
  intro f hf
  rw [← he,sub_apply,smul_apply,one_apply_eq_self,sub_eq_zero] at hf
  apply mass_detects hν t h hf.symm
  have hm := congrArg spatialMass hf
  rw [map_smul,smul_eq_mul,spatialMass_transfer hν] at hm
  by_contra hm'
  have heq := mul_right_cancel₀ (show spatialMass f ≠ 0 from by rwa [spatialMass_apply]) hm
  exact h₂.ne (congrArg (fun x : ℂ => ‖x‖ₑ) heq.symm)

theorem strict_frequency_radius (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (hf : 0 < acMass ν) (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν))
    {t : ℝ} (ht : t ≠ 0) :
    spectralRadius ℂ (transferOp t ν) < ENNReal.ofReal (growthFactor ν) := by
  have ha := one_lt_growthFactor hν
  apply (frequency_radius_bound hν t).trans_lt
  refine max_lt (max_lt (ENNReal.one_lt_ofReal.mpr ha) hs) ?_
  rw [← ofReal_norm,ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans ha)]
  exact massFactor_strict hν hf ht

theorem compact_away (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (hf : 0 < acMass ν) (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν))
    {s : Set ℝ} (hc : IsCompact s) (hz : 0 ∉ s) :
    ∃ R C : ℝ, 1 < R ∧ R < growthFactor ν ∧ 1 ≤ C ∧
      ∀ t ∈ s, ∀ n : ℕ, ‖transferOp t ν ^ n‖ ≤ C * R^n := by
  have ha := one_lt_growthFactor hν
  rcases s.eq_empty_or_nonempty with he|hne
  · obtain ⟨R,hR,hR'⟩ := exists_between ha
    exact ⟨R,1,hR,hR',le_rfl,by simp [he]⟩
  obtain ⟨t,ht,hmax⟩ := hc.exists_isMaxOn hne (massFactor_continuous hν).norm.continuousOn
  have hm : ‖massFactor ν t‖ₑ < ENNReal.ofReal (growthFactor ν) := by
    rw [← ofReal_norm,ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans ha)]
    exact massFactor_strict hν hf (fun h => hz (h ▸ ht))
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt (max_lt (ENNReal.one_lt_ofReal.mpr ha) hs) hm)
  have he := ENNReal.ofReal_toReal (hr'.trans_le le_top).ne
  rw [← he] at hr hr'
  have hR := ENNReal.one_lt_ofReal.mp (lt_of_le_of_lt
    ((le_max_left _ _).trans (le_max_left _ _)) hr)
  have hR' := (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans ha)).mp hr'
  obtain ⟨C,hC,h⟩ := compact_powers (transfer_continuous (ae_iff.mp hν)) hc hR.le
    (fun x hx => (frequency_radius_bound hν x).trans_lt
      (lt_of_le_of_lt (max_le_max le_rfl (by
        rw [← ofReal_norm,← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hmax hx))) hr))
  exact ⟨_,C,hR,hR',hC,h⟩


end SpectralPhaseTransitionGeneralizedHermiteLaw
