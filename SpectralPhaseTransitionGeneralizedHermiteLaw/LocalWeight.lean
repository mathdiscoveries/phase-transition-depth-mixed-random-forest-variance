/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Weights

/-!
# One-node expectation of the product weight
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {d : ℕ} {ω : List Bool → Fin d × ℝ}

/-- The null set in the one-coordinate inequality remains null in every fixed parent box. -/
theorem localPoint_ae (hω : validTree ω) (u : List Bool) {P : ℝ → Prop}
    (hp : ∀ᵐ y ∂unitMeasure, P y) :
    ∀ᵐ x ∂cube d, x ∈ leaf ω u → ∀ i, P (localPoint ω u x i) := by
  have ha : ∀ᵐ y : ℝ, y ∈ Set.Ioo (0:ℝ) 1 → P y := (ae_restrict_iff' measurableSet_Ioo).mp hp
  have hf (i : Fin d) : ∀ᵐ x ∂cube d, x ∈ leaf ω u → P (localPoint ω u x i) := by
    let a := (nodeBox ω u).1 i
    let b := (nodeBox ω u).2 i
    have hl : 0 < b-a := sub_pos.mpr (box_bounds hω u i).2.1
    have hm := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hl.ne')).comp
      (measurePreserving_sub_right (volume : Measure ℝ) a).quasiMeasurePreserving
    have hg : ∀ᵐ x ∂unitMeasure, (x-a)/(b-a) ∈ Set.Ioo (0:ℝ) 1 → P ((x-a)/(b-a)) := by
      apply ae_restrict_of_ae
      simpa only [Function.comp_apply, smul_eq_mul, inv_mul_eq_div] using hm.ae ha
    have hh := (Measure.quasiMeasurePreserving_eval (fun _ : Fin d => unitMeasure) i).ae hg
    filter_upwards [hh] with x hx hxl
    apply hx
    have hxx : x i ∈ Set.Ioo a b := hxl i (Set.mem_univ _)
    exact ⟨div_pos (sub_pos.mpr hxx.1) hl,(div_lt_one hl).mpr (by change x i - a < b-a; linarith [hxx.2])⟩
  filter_upwards [ae_all_iff.mpr hf] with x hx hx' i
  exact hx i hx'

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {w : ℝ → ℝ} {R : ℝ}

theorem weights_one_coordinate (hω : validTree ω) (u : List Bool) (x : Fin d → ℝ) (i : Fin d)
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (hw : ∀ y, 1 ≤ w y)
    (hx : x ∈ leaf ω u → ∫⁻ v, ENNReal.ofReal (weightStep w (localPoint ω u x i) v) ∂ν ≤
      ENNReal.ofReal R * ENNReal.ofReal (w (localPoint ω u x i))) :
    ∫⁻ v, (cellWeight w (Function.update ω u (i,v)) (false::u) x +
      cellWeight w (Function.update ω u (i,v)) (true::u) x) ∂ν ≤
        ENNReal.ofReal R * cellWeight w ω u x := by
  let B := ENNReal.ofReal (√(boxVol ω u))⁻¹ *
        ∏ j ∈ Finset.univ.erase i, ENNReal.ofReal (w (localPoint ω u x j))
  have he (a : Fin d × ℝ) : leaf (Function.update ω u a) u = leaf ω u := by
    unfold leaf; rw [nodeBox_update ω u u a le_rfl]
  by_cases hg : x ∈ leaf ω u
  · have hh : ∀ᵐ v ∂ν, cellWeight w (Function.update ω u (i,v)) (false::u) x +
        cellWeight w (Function.update ω u (i,v)) (true::u) x =
        B * ENNReal.ofReal (weightStep w (localPoint ω u x i) v) := by
      filter_upwards [hν] with v hv
      have hω' := valid_update hω u (a := (i,v)) hv
      rw [weights_pair hω' u x (by rwa [he]) hw]
      simp only [B,Function.update_self,boxVol,localPoint,nodeBox_update ω u u _ le_rfl]
    have hb : B ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
    rw [lintegral_congr_ae hh,lintegral_const_mul' _ _ hb]
    refine (mul_le_mul_right (hx hg) B).trans_eq ?_
    rw [cellWeight,Set.indicator_of_mem hg,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    unfold B
    ac_rfl
  · have hh (b : Bool) (v : ℝ) (hv : v ∈ Set.Ioo (0:ℝ) 1) :
        cellWeight w (Function.update ω u (i,v)) (b::u) x = 0 := by
      apply Set.indicator_of_notMem
      rw [child_mem (valid_update hω u (a := (i,v)) hv), he]
      exact fun h => hg h.1
    refine le_trans (b := ∫⁻ _v, (0:ℝ≥0∞) ∂ν) (lintegral_mono_ae ?_) (by simp)
    filter_upwards [hν] with v hv
    rw [hh false v hv,hh true v hv,add_zero]

end SpectralPhaseTransitionGeneralizedHermiteLaw
