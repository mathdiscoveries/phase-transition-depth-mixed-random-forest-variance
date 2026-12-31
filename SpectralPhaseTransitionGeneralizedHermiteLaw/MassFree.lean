/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.LipschitzTest
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Spectrum
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Continuity
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Congr

/-!
# A rank-one subtraction and a uniform bound on the remaining spectral radius
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


local notation "E" => Lp ℂ 2 unitMeasure


/-- Integration on the spatial Hilbert space. -/
noncomputable def spatialMass : E →L[ℂ] ℂ := innerSL ℂ unitOne

theorem spatialMass_apply (h : E) : spatialMass h = ∫ x, h x ∂unitMeasure := by
  change inner ℂ unitOne h = _
  rw [L2.inner_def]
  apply integral_congr_ae
  have hu : unitOne =ᵐ[unitMeasure] fun _ => (1:ℂ) := coeFn_classOf (memLp_const _)
  filter_upwards [hu] with x hx
  simp [hx]

theorem spatialMass_unit : spatialMass unitOne = 1 := by
  have hu : unitOne =ᵐ[unitMeasure] fun _ => (1:ℂ) := coeFn_classOf (memLp_const _)
  rw [spatialMass_apply, integral_congr_ae hu,integral_const,probReal_univ,one_smul]

/-- Subtract the constant vector with the same integral as the transfer output. -/
noncomputable def massFree (ν : Measure ℝ) (t : ℝ) : E →L[ℂ] E :=
  transferOp t ν - massFactor ν t • spatialMass.smulRight unitOne

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem spatialMass_transfer (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) (h : E) :
    spatialMass (transferOp t ν h) = massFactor ν t * spatialMass h := by
  rw [spatialMass_apply,frequency_mass hν,spatialMass_apply]

theorem massFactor_continuous (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1) :
    Continuous (massFactor ν) := by
  have he : massFactor ν = fun t => spatialMass (transferOp t ν unitOne) := by
    funext t
    rw [spatialMass_transfer hν,spatialMass_unit,mul_one]
  rw [he]
  exact spatialMass.continuous.comp ((transfer_continuous (ae_iff.mp hν)).clm_apply continuous_const)

theorem massFree_continuous (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1) :
    Continuous (massFree ν) :=
  (transfer_continuous (ae_iff.mp hν)).sub ((massFactor_continuous hν).smul continuous_const)

theorem spatialMass_free (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) (h : E) :
    spatialMass (massFree ν t h) = 0 := by
  simp [massFree, spatialMass_transfer hν, spatialMass_unit]

omit [IsProbabilityMeasure ν] in
theorem massFree_apply_zero (t : ℝ) (h : E) (hm : spatialMass h = 0) :
    massFree ν t h = transferOp t ν h := by
  simp [massFree,hm]

theorem massFree_unit (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1) (t : ℝ)
    {z : ℂ} (hz : 1 < ‖z‖) (hs : singularRadius ν < ‖z‖ₑ) :
    IsUnit (z • 1 - massFree ν t) := by
  obtain ⟨U,K,he,hu,hk⟩ := transfer_fredholm hν t hz hs
  let P := massFactor ν t • spatialMass.smulRight unitOne
  have hp : IsCompactOperator P :=
    (isCompactOperator_of_locallyCompactSpace_dom spatialMass).continuous_comp
      (g := fun x : ℂ => massFactor ν t • x • unitOne) (by fun_prop)
  have hx : z • 1 - massFree ν t = U - (K - P) := by
    rw [sub_sub_eq_add_sub,add_sub_right_comm,← he]
    unfold massFree P
    abel
  rw [hx]
  apply unit_sub_compact U _ hu (hk.sub hp)
  intro f hf
  rw [← hx,sub_apply,smul_apply,one_apply_eq_self,sub_eq_zero] at hf
  have hm := spatialMass_free hν t f
  rw [← hf,map_smul,smul_eq_mul] at hm
  have hn : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have hm' := (mul_eq_zero.mp hm).resolve_left hn
  rw [massFree_apply_zero t f hm'] at hf
  exact mass_detects hν t hz hf.symm ((spatialMass_apply f).symm.trans hm')

/-- The same bound works at all frequencies, including zero. -/
theorem massFree_radius (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) :
    spectralRadius ℂ (massFree ν t) ≤ max 1 (singularRadius ν) := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun z hz => ?_
  by_contra! hn
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
  have h : 1 < ‖z‖ := by
    change 1 < ‖z‖ₑ at h₁
    rwa [← ofReal_norm,ENNReal.one_lt_ofReal] at h₁
  exact spectrum.mem_iff.mp hz (massFree_unit hν t h h₂)


end SpectralPhaseTransitionGeneralizedHermiteLaw
