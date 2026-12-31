/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.StripPlancherel
public import SpectralPhaseTransitionGeneralizedHermiteLaw.LiftIterate

/-!
# Fourier representation of each one-axis depth overlap
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


local notation "E" => Lp ℂ 2 unitMeasure
local notation "π" => Real.pi

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- The spatial vector in one axis at depth n and frequency t. -/
noncomputable def fiberVector (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) (t : ℝ) : E :=
  ((transferOp t ν)^n) (seed_frequency_mem t).toLp

/-- Spatial inner product at one frequency, with angular Fourier normalization. -/
noncomputable def fiberPair (ν : Measure ℝ) [IsProbabilityMeasure ν] (m n : ℕ) (t : ℝ) : ℂ :=
  (2*π)⁻¹ • inner ℂ (fiberVector ν m t) (fiberVector ν n t)

theorem fiberPair_integral (hν : ∀ᵐ x ∂ν, x ∈ Set.Ioo (0:ℝ) 1) (m n : ℕ) :
    Integrable (fiberPair ν m n) ∧
    (∫ t, fiberPair ν m n t) = ((pairOverlap ν m n).toReal : ℂ) := by
  let g := ((stripOp ν)^m) gapSeed
  let h := ((stripOp ν)^n) gapSeed
  have hg := iterate_integrable hν m
  have hh := iterate_integrable hν n
  let F := fun p : ℝ × ℝ => inner ℂ (stripFourier g p.2 p.1) (stripFourier h p.2 p.1)
  have hi : Integrable F (unitMeasure.prod (volume : Measure ℝ)) := stripFourier_inner hg hh
  have e : fiberPair ν m n = fun t : ℝ => (2*π)⁻¹ • (∫ x, F (x,t) ∂unitMeasure) := by
    funext t
    rw [fiberPair,L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [iterate_transform hν t m,iterate_transform hν t n] with x hx hy
    exact congrArg₂ (inner ℂ) hx.symm hy.symm
  rw [e,integral_smul]
  refine ⟨hi.integral_prod_right.smul ((2*π)⁻¹ : ℝ),(strip_plancherel hg hh).symm.trans ?_⟩
  obtain ⟨ha,hb⟩ := strip_overlap hν m n
  rw [← hb,toReal_enorm]
  exact ha


end SpectralPhaseTransitionGeneralizedHermiteLaw
