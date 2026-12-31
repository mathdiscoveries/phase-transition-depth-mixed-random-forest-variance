/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Interior

/-!
# Cut-variable estimates on the central input interval
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- Branch kernel restricted in the input variable, with the cut as integration variable. -/
noncomputable def centralBranch (c t x : ℝ) (f : ℝ → ℂ) (v : ℝ) :=
  branchValue t ((Set.Icc c (1-c)).indicator f) x v

theorem central_measurable (c t x : ℝ) {f : ℝ → ℂ} (hf : Measurable f) :
    Measurable (centralBranch c t x f) := by
  have hi := hf.indicator (measurableSet_Icc (a := c) (b := 1-c))
  unfold centralBranch branchValue
  exact (Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (by fun_prop) measurable_const).add (Measurable.ite
      (measurableSet_lt measurable_id measurable_const) (by fun_prop) measurable_const)

theorem central_energy {m : Measure ℝ} {M c x : ℝ} (hm : m ≤ ENNReal.ofReal M • unitMeasure)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (hc : 0 < c) (t : ℝ) (f : ℝ → ℂ) (hf : Measurable f) :
    ∫⁻ v, ‖centralBranch c t x f v‖ₑ ^ 2 ∂m ≤
      ENNReal.ofReal M * (2 * ENNReal.ofReal c⁻¹) * ∫⁻ y, ‖f y‖ₑ^2 ∂unitMeasure := by
  refine (lintegral_mono' hm le_rfl).trans ?_
  rw [lintegral_smul_measure,smul_eq_mul,mul_assoc]
  apply mul_le_mul_right
  let F := (Set.Icc c (1-c)).indicator f
  let G := fun v : ℝ => ‖(v:ℂ)^(-(1/2)+Complex.I*t:ℂ) * F (x/v)‖ₑ ^ 2
  let H := fun v : ℝ => ‖((1-v:ℝ):ℂ)^(-(1/2)+Complex.I*t:ℂ) * F ((x-v)/(1-v))‖ₑ ^ 2
  have he : (fun v => ‖centralBranch c t x f v‖ₑ ^ 2) =ᵐ[unitMeasure] fun v =>
      (Set.Ioo x 1).indicator G v + (Set.Ioo 0 x).indicator H v := by
    filter_upwards [ae_unit_mem] with v hv
    rcases lt_trichotomy x v with h | rfl | h
    · simp [centralBranch,branchValue,F,G,H,hv.2,h,h.not_gt]
    · simp [centralBranch,branchValue]
    · simp [centralBranch,branchValue,F,G,H,hv.1,h,h.not_gt]
  have hl : Set.Ioo x 1 ⊆ Set.Ioo 0 1 := fun _ h => ⟨hx.1.trans h.1,h.2⟩
  have hr : Set.Ioo 0 x ⊆ Set.Ioo 0 1 := fun _ h => ⟨h.1,h.2.trans hx.2⟩
  rw [lintegral_congr_ae he]
  have hF : Measurable F := hf.indicator measurableSet_Icc
  have hG : Measurable G := by unfold G; fun_prop
  rw [lintegral_add_left (hG.indicator measurableSet_Ioo)]
  rw [unitMeasure, setLIntegral_indicator measurableSet_Ioo, setLIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_left.mpr hl, Set.inter_eq_left.mpr hr, two_mul, add_mul]
  exact add_le_add (central_left hx hc f t) (central_right hx hc f t)

theorem central_congr {m : Measure ℝ} {M c x : ℝ} (hm : m ≤ ENNReal.ofReal M • unitMeasure)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (hc : 0 < c) (t : ℝ) {f g : ℝ → ℂ}
    (hf : Measurable f) (hg : Measurable g) (he : f =ᵐ[unitMeasure] g) :
    centralBranch c t x f =ᵐ[m] centralBranch c t x g := by
  have h := central_energy hm hx hc t (f-g) (hf.sub hg)
  have hz : ∫⁻ y, ‖(f-g) y‖ₑ^2 ∂unitMeasure = 0 := by
    rw [lintegral_eq_zero_iff' ((hf.sub hg).enorm.pow_const 2).aemeasurable]
    filter_upwards [he] with y hy
    simp [hy]
  rw [hz,mul_zero,nonpos_iff_eq_zero,lintegral_eq_zero_iff'
    ((central_measurable c t x (hf.sub hg)).enorm.pow_const 2).aemeasurable] at h
  filter_upwards [h] with v hv
  have hd : centralBranch c t x (f-g) v = centralBranch c t x f v - centralBranch c t x g v := by
    unfold centralBranch branchValue Set.indicator
    simp only [Pi.sub_apply]
    split_ifs <;> ring
  rw [hd] at hv
  simpa [sub_eq_zero] using hv

end SpectralPhaseTransitionGeneralizedHermiteLaw
