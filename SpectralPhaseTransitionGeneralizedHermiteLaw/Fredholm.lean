/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.CentralCompact
public import SpectralPhaseTransitionGeneralizedHermiteLaw.CornerResolvent

/-!
# Invertibility modulo compact operators and the Fredholm alternative
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem unit_reverse (P R : E →L[ℂ] E) (hn : ‖P * R‖ < 1) : IsUnit (1 - R * P) := by
  have hu : IsUnit (1 - P * R) := (Units.oneSub (P * R) hn).isUnit
  have hh := spectrum.unit_mem_mul_comm (a := R) (b := P) (r := (1 : ℂˣ))
  simp only [Units.val_one,spectrum.mem_iff,map_one,not_iff_not] at hh
  exact hh.mpr hu

omit [CompleteSpace E] in
theorem inverse_mod_compact (U K : E →L[ℂ] E) (hu : IsUnit U) (hk : IsCompactOperator K) :
    ∃ S : E →L[ℂ] E, IsCompactOperator (S * (U-K) - 1 : E →L[ℂ] E) ∧
      IsCompactOperator ((U-K) * S - 1 : E →L[ℂ] E) := by
  obtain ⟨u,rfl⟩ := hu
  refine ⟨↑u⁻¹,?_,?_⟩
  · rw [mul_sub,u.inv_mul,sub_right_comm,sub_self,zero_sub]
    exact (hk.clm_comp (↑u⁻¹ : E →L[ℂ] E)).neg
  · rw [sub_mul,u.mul_inv,sub_right_comm,sub_self,zero_sub]
    exact (hk.comp_clm (↑u⁻¹ : E →L[ℂ] E)).neg

/-- Outside the essential disk the explicit decomposition has index zero. -/
theorem unit_sub_compact (U K : E →L[ℂ] E) (hu : IsUnit U) (hk : IsCompactOperator K)
    (hin : ∀ h, (U-K) h = 0 → h = 0) : IsUnit (U-K) := by
  obtain ⟨u,rfl⟩ := hu
  let L : E →L[ℂ] E := ↑u⁻¹ * K
  have hl : IsCompactOperator L := hk.clm_comp (↑u⁻¹ : E →L[ℂ] E)
  have he : (↑u : E →L[ℂ] E) - K = ↑u * (1 - L) := by
    unfold L
    rw [mul_sub,mul_one,← mul_assoc,u.mul_inv,one_mul]
  rcases hl.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1:ℂ) ≠ 0) with hs | hs
  · obtain ⟨v,hv⟩ := hs.exists_hasEigenvector
    have hx : L v = v := by simpa using hv.apply_eq_smul
    exfalso
    apply hv.2
    apply hin
    rw [he,mul_apply_eq_comp,sub_apply,one_apply_eq_self,hx,sub_self,map_zero]
  · rw [he]
    apply u.isUnit.mul
    simpa only [spectrum.mem_resolventSet_iff,map_one] using hs

end

/-- Split off a compact central contribution for every frequency and every point
outside the disk of radius `max 1 (singularRadius ν)`. -/
theorem transfer_fredholm {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) {z : ℂ} (hz : 1 < ‖z‖)
    (hs : singularRadius ν < ‖z‖ₑ) :
    ∃ U K : Lp ℂ 2 unitMeasure →L[ℂ] Lp ℂ 2 unitMeasure,
      z • 1 - transferOp t ν = U-K ∧ IsUnit U ∧ IsCompactOperator K := by
  have hsa := hν.filter_mono (ae_mono (ν.singularPart_le volume))
  have hsi : IsUnit (z • 1 - transferOp t (ν.singularPart volume)) := by
    by_contra hn
    have he : z ∈ spectrum ℂ (transferOp t (ν.singularPart volume)) := spectrum.mem_iff.mpr hn
    apply hs.not_ge
    refine le_trans ?_ (radius_domination (m := ν.singularPart volume)
      (ν := ν.singularPart volume) le_rfl (ae_iff.mp hsa) t)
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le z he le_rfl
  obtain ⟨m,g,hmg,hu,M,_,hM⟩ := cutoff_resolvent_at hν t z hsi
  have hm' : m ≤ ν := by rw [hmg]; intro s; rw [Measure.add_apply]; exact le_self_add
  have hg' : g ≤ ν := by rw [hmg]; intro s; rw [Measure.add_apply]; exact le_add_self
  have := isFiniteMeasure_of_le ν hm'
  have := isFiniteMeasure_of_le ν hg'
  have hm := hν.filter_mono (ae_mono hm')
  have hg := hν.filter_mono (ae_mono hg')
  have hmass : m.real Set.univ + g.real Set.univ = 1 := by
    rw [measureReal_def,measureReal_def,← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← Measure.add_apply,← hmg,measure_univ,ENNReal.toReal_one]
  obtain ⟨u,he⟩ := hu
  let R := (↑u⁻¹ : Lp ℂ 2 unitMeasure →L[ℂ] Lp ℂ 2 unitMeasure) * transferOp t g
  have hR : (z • 1 - transferOp t m) * R = transferOp t g := by
    rw [← he,show (↑u : Lp ℂ 2 unitMeasure →L[ℂ] Lp ℂ 2 unitMeasure) * R = _ from
      by unfold R; rw [← mul_assoc,u.mul_inv,one_mul]]
  obtain ⟨c,hc,hn⟩ := corner_contraction hm hg t hz hmass R hR
  refine ⟨(z • 1 - transferOp t m) * (1 - R * corners c),transferOp t g * (1-corners c),
    ?_,(he ▸ u.isUnit : IsUnit (z • 1 - transferOp t m)).mul (unit_reverse _ _ hn),
    central_compact hM hg hc t⟩
  rw [hmg,transfer_add hm hg,mul_sub,mul_one,← mul_assoc,hR,mul_sub,mul_one]
  abel

end SpectralPhaseTransitionGeneralizedHermiteLaw
