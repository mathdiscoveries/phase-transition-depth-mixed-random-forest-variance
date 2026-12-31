/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.MassFree

/-!
# Continuous mass-normalized eigenvectors and the exact remainder in the transfer powers
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


local notation "E" => Lp ℂ 2 unitMeasure

/-- Resolvent formula for the eigenvector near the origin. -/
noncomputable def localVector (ν : Measure ℝ) (t : ℝ) : E :=
  Ring.inverse (massFactor ν t • 1 - massFree ν t) (massFactor ν t • unitOne)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem vector_equations (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1) (t : ℝ)
    (hz : 1 < ‖massFactor ν t‖) (hs : singularRadius ν < ‖massFactor ν t‖ₑ) :
    spatialMass (localVector ν t) = 1 ∧
      transferOp t ν (localVector ν t) = massFactor ν t • localVector ν t := by
  have hu := massFree_unit hν t hz hs
  have he : massFactor ν t • localVector ν t - massFree ν t (localVector ν t) =
      massFactor ν t • unitOne :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) (massFactor ν t • unitOne)
  have hm := congrArg spatialMass he
  rw [map_sub, spatialMass_free hν,sub_zero,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hm
  have hn := norm_pos_iff.mp (zero_lt_one.trans hz)
  have h1 := (mul_left_cancel₀ hn hm).trans spatialMass_unit
  refine ⟨h1,?_⟩
  rw [massFree,sub_apply,smul_apply,ContinuousLinearMap.smulRight_apply,h1,one_smul] at he
  exact sub_eq_zero.mp (by rw [sub_eq_iff_eq_add.mp he]; abel)

theorem vector_region (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν)) :
    ∀ᶠ t in 𝓝 (0:ℝ), 1 < ‖massFactor ν t‖ ∧ singularRadius ν < ‖massFactor ν t‖ₑ := by
  have hA := one_lt_growthFactor hν
  have ha : ‖massFactor ν 0‖ = growthFactor ν := by
    rw [massFactor_zero hν,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  have hc := (massFactor_continuous hν).norm.tendsto 0
  rw [ha] at hc
  filter_upwards [hc.eventually (lt_mem_nhds hA),
    (ENNReal.tendsto_ofReal hc).eventually (lt_mem_nhds hs)] with t ht ht'
  exact ⟨ht,by rw [← ofReal_norm]; exact ht'⟩

theorem localVector_continuousAt (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν)) :
    ContinuousAt (localVector ν) 0 := by
  obtain ⟨hz,hs'⟩ := (vector_region hν hs).self_of_nhds
  have hu := massFree_unit hν 0 hz hs'
  have hc : Continuous (fun t => massFactor ν t • 1 - massFree ν t) :=
    ((massFactor_continuous hν).smul continuous_const).sub (massFree_continuous hν)
  have hi : ContinuousAt Ring.inverse (massFactor ν 0 • 1 - massFree ν 0) := by
    obtain ⟨u,he⟩ := hu
    rw [← he]
    exact NormedRing.inverse_continuousAt u
  have hI : ContinuousAt (fun t => Ring.inverse (massFactor ν t • 1 - massFree ν t)) 0 :=
    hi.comp (f := fun t => massFactor ν t • 1 - massFree ν t) hc.continuousAt
  exact hI.clm_apply
    ((massFactor_continuous hν).continuousAt.smul continuousAt_const)

theorem transfer_massFree_pow (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1)
    (t : ℝ) (h : E) (hm : spatialMass h = 0) (n : ℕ) :
    (transferOp t ν ^ n) h = (massFree ν t ^ n) h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ,pow_succ,mul_apply_eq_comp,mul_apply_eq_comp,massFree_apply_zero t h hm]
    exact ih _ (by rw [spatialMass_transfer hν,hm,mul_zero])

/-- The initial input need not itself be an eigenvector. -/
theorem transfer_decompose (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1) (t : ℝ)
    (hz : 1 < ‖massFactor ν t‖) (hs : singularRadius ν < ‖massFactor ν t‖ₑ)
    (h : E) (n : ℕ) :
    (transferOp t ν ^ n) h = massFactor ν t ^ n • (spatialMass h • localVector ν t) +
      (massFree ν t ^ n) (h - spatialMass h • localVector ν t) := by
  obtain ⟨h1,he⟩ := vector_equations hν t hz hs
  have hm : spatialMass (h - spatialMass h • localVector ν t) = 0 := by
    rw [map_sub,map_smul,h1,smul_eq_mul,mul_one,sub_self]
  have hp : (transferOp t ν ^ n) (localVector ν t) = massFactor ν t ^ n • localVector ν t := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,mul_apply_eq_comp,he,map_smul,ih,pow_succ',mul_smul]
  rw [← transfer_massFree_pow hν _ _ hm,map_sub,map_smul,hp,smul_comm (spatialMass h)]
  abel


end SpectralPhaseTransitionGeneralizedHermiteLaw
