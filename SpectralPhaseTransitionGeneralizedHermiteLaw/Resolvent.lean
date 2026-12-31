/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Cutoff

/-!
# A resolvent decomposition at the growth factor
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- The shifted zero-frequency operator used to solve the density equation. -/
noncomputable def shiftedTransfer (A : ℝ) (m : Measure ℝ) :=
  algebraMap ℂ (Lp ℂ 2 unitMeasure →L[ℂ] Lp ℂ 2 unitMeasure) (A : ℂ) - transferOp 0 m

theorem singular_invertible {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν)) :
    IsUnit (shiftedTransfer (growthFactor ν) (ν.singularPart volume)) := by
  by_contra h
  have hx : (growthFactor ν : ℂ) ∈ spectrum ℂ (transferOp 0 (ν.singularPart volume)) :=
    spectrum.mem_iff.mpr h
  have hA := one_lt_growthFactor hν
  apply hs.not_ge
  rw [singularRadius,spectralRadius_eq_of_unital]
  refine le_iSup₂_of_le _ hx ?_
  change _ ≤ ‖(growthFactor ν:ℂ)‖ₑ
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

theorem cutoff_resolvent_at {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) (z : ℂ)
    (hs : IsUnit (z • 1 - transferOp t (ν.singularPart volume))) :
    ∃ m g : Measure ℝ, ν = m+g ∧ IsUnit (z • 1 - transferOp t m) ∧
      ∃ M : ℝ, 0 ≤ M ∧ g ≤ ENNReal.ofReal M • unitMeasure := by
  let s := ν.singularPart volume
  let u := volume.withDensity (ν.rnDeriv volume)
  let S := fun n : ℕ => {x | ν.rnDeriv volume x ≤ n}
  let w := fun n => u.restrict (S n)ᶜ
  have hu : ∀ᵐ v ∂u, v ∈ Set.Ioo (0:ℝ) 1 := hν.filter_mono (ae_mono (ν.withDensity_rnDeriv_le volume))
  have hw (n) : ∀ᵐ v ∂w n, v ∈ Set.Ioo (0:ℝ) 1 := ae_restrict_of_ae hu
  have hs' : ∀ᵐ v ∂s, v ∈ Set.Ioo (0:ℝ) 1 := hν.filter_mono (ae_mono (ν.singularPart_le volume))
  have ht : Tendsto (fun n => transferOp t (w n)) atTop (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (cutoff_tail ν)
    have hr : Tendsto (fun n => √2 * (w n Set.univ).toReal) atTop (𝓝 0) := by
      simpa [w,u,S, Function.comp_def] using ht.const_mul (√2)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      transfer_norm_le (ν := w n) (ae_iff.mp (hw n)) t) hr
  have hc : Tendsto (fun n => (z • 1 - transferOp t (s + w n))) atTop
      (𝓝 ((z • 1 - transferOp t s))) := by
    have he (n) : (z • 1 - transferOp t (s + w n)) =
        (z • 1 - transferOp t s) - transferOp t (w n) := by
      rw [transfer_add hs' (hw n),sub_add_eq_sub_sub]
    simp_rw [he]
    simpa using (tendsto_const_nhds (x := (z • 1 - transferOp t s))).sub ht
  obtain ⟨n,hn⟩ := (hc.eventually (Units.isOpen.mem_nhds hs)).exists
  refine ⟨s+w n,u.restrict (S n),?_,hn,n,by positivity,cutoff_domination hν n⟩
  have hm : MeasurableSet (S n) := measurableSet_le (ν.measurable_rnDeriv volume) measurable_const
  rw [add_assoc,add_comm (w n),show u.restrict (S n) + w n = u from
    Measure.restrict_add_restrict_compl hm]
  exact ν.haveLebesgueDecomposition_add volume

theorem cutoff_resolvent {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν)) :
    ∃ m g : Measure ℝ, ν = m+g ∧ IsUnit (shiftedTransfer (growthFactor ν) m) ∧
      ∃ M : ℝ, 0 ≤ M ∧ g ≤ ENNReal.ofReal M • unitMeasure := by
  exact cutoff_resolvent_at hν 0 (growthFactor ν : ℂ) (singular_invertible hν hs)

end SpectralPhaseTransitionGeneralizedHermiteLaw
