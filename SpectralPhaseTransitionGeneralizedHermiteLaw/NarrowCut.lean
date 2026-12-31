/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.CutMultiplier
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Cutoff
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Localizing positive density mass to a narrow interval
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


local notation "E" => Lp ℂ 2 unitMeasure
local notation "Op" => (E →L[ℂ] E)

theorem nonzero_central_mass {h : E} (hh : spatialMass h = 1) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ spatialMass ((1 - corners c : Op) h) ≠ 0 := by
  have ht : Tendsto (fun c => ∫ x, (Set.Icc c (1-c)).indicator h x ∂unitMeasure)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x, h x ∂unitMeasure)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖h x‖)
    · exact Eventually.of_forall fun c =>
        ((Lp.stronglyMeasurable h).measurable.indicator measurableSet_Icc).aestronglyMeasurable
    · refine Eventually.of_forall fun c => Eventually.of_forall fun x => ?_
      by_cases ha : x ∈ Set.Icc c (1-c) <;> simp [ha]
    · exact ((Lp.memLp h).integrable one_le_two).norm
    · filter_upwards [ae_unit_mem] with x hx
      apply tendsto_const_nhds.congr'
      have ha : ∀ᶠ c in 𝓝[>] (0:ℝ), c < min x (1-x) :=
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min hx.1 (sub_pos.mpr hx.2)))
      filter_upwards [ha] with c hc
      exact (Set.indicator_of_mem (show x ∈ Set.Icc c (1-c) from
        ⟨(lt_min_iff.mp hc).1.le,by linarith [(lt_min_iff.mp hc).2]⟩) _).symm
  rw [← spatialMass_apply,hh] at ht
  have ha : ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c := self_mem_nhdsWithin
  have hb : ∀ᶠ c in 𝓝[>] (0:ℝ), c < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨c,hc,hc',hn⟩ := (ha.and (hb.and (ht.eventually (isOpen_ne.mem_nhds one_ne_zero)))).exists
  exact ⟨c,hc,hc',by rw [spatialMass_apply,integral_congr_ae (central_rep c h)]; exact hn⟩

theorem density_piece {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (hf : 0 < acMass ν) :
    ∃ m : Measure ℝ, m ≤ ν ∧ 0 < m (Set.Ioo (0:ℝ) 1) ∧
      ∃ M : ℝ, m ≤ ENNReal.ofReal M • unitMeasure := by
  let u := volume.withDensity (ν.rnDeriv volume)
  let S := fun n : ℕ => {x | ν.rnDeriv volume x ≤ n}
  obtain ⟨n,hn⟩ := ((cutoff_tail ν).eventually (gt_mem_nhds hf)).exists
  have hm := (Measure.restrict_le_self (μ:=u) (s:=S n)).trans (ν.withDensity_rnDeriv_le volume)
  refine ⟨u.restrict (S n),hm,?_,n,cutoff_domination hν n⟩
  rw [measure_congr (ae_eq_univ.mpr (show Set.Ioo (0:ℝ) 1 ∈ ae (u.restrict (S n)) from
    hν.filter_mono (ae_mono hm))),Measure.restrict_apply_univ]
  have hu : u Set.univ = acMass ν := by simp [u,withDensity_apply,acMass]
  have hs : MeasurableSet (S n) := measurableSet_le (ν.measurable_rnDeriv volume) measurable_const
  have he := measure_add_measure_compl (μ:=u) hs
  rw [hu] at he
  by_contra! h
  rw [nonpos_iff_eq_zero.mp h,zero_add] at he
  exact hn.ne he

/-- Choose the interval and the second input cutoff together so the first
right image stays central and the next left image lies below the cuts. -/
theorem narrow_cut {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (hf : 0 < acMass ν)
    {c : ℝ} (hc : 0 < c) :
    ∃ (m : Measure ℝ) (a b e M : ℝ), m ≤ ν ∧ m ≠ 0 ∧ m ≤ ENNReal.ofReal M • unitMeasure ∧
      (∀ᵐ v ∂m, v ∈ Set.Ioo a b) ∧ 0 < a ∧ b < 1 ∧ 0 < e ∧ e < a ∧
      e < (1-b)*c ∧ b*(1-e) < a ∧ b < a+(1-a)*c := by
  obtain ⟨u,hu,hp,M,hm⟩ := density_piece hν hf
  obtain ⟨x,hx,hx'⟩ := Measure.nonempty_inter_support_of_pos hp
  obtain ⟨e,he,he'⟩ := exists_between (lt_min hx.1 (mul_pos (sub_pos.mpr hx.2) hc))
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he'
  let a := fun r : ℝ => x-r
  let b := fun r : ℝ => x+r
  have h : ∀ᶠ r in 𝓝 (0:ℝ), e < a r ∧ b r < 1 ∧ e < (1-b r)*c ∧
      b r*(1-e) < a r ∧ b r < a r+(1-a r)*c := by
    have ha : Continuous a := by unfold a; fun_prop
    have hb : Continuous b := by unfold b; fun_prop
    refine Eventually.and (continuous_const.continuousAt.eventually_lt ha.continuousAt ?_)
      (Eventually.and (hb.continuousAt.eventually_lt continuous_const.continuousAt ?_)
      (Eventually.and (continuous_const.continuousAt.eventually_lt
        (show Continuous (fun r => (1-b r)*c) by fun_prop).continuousAt ?_)
      (Eventually.and ((show Continuous (fun r => b r*(1-e)) by fun_prop).continuousAt.eventually_lt ha.continuousAt ?_)
        (hb.continuousAt.eventually_lt
          (show Continuous (fun r => a r+(1-a r)*c) by fun_prop).continuousAt ?_))))
    all_goals simp only [a,b,sub_zero,add_zero]; nlinarith [hx.1,hx.2,mul_pos hx.1 he]
  have hr : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr',h₁,h₂,h₃,h₄,h₅⟩ := (hr.and (h.filter_mono nhdsWithin_le_nhds)).exists
  let s := Set.Ioo (a r) (b r)
  have hs : 0 < u s := (Measure.mem_support_iff_forall x).mp hx' s
    (Ioo_mem_nhds (by unfold a; linarith) (by unfold b; linarith))
  refine ⟨u.restrict s,a r,b r,e,M,Measure.restrict_le_self.trans hu,?_,
    Measure.restrict_le_self.trans hm,ae_restrict_mem measurableSet_Ioo,he.trans h₁,h₂,he,h₁,h₃,h₄,h₅⟩
  intro hz
  exact hs.ne' (by rw [← Measure.restrict_apply_univ,hz]; rfl)


end SpectralPhaseTransitionGeneralizedHermiteLaw
