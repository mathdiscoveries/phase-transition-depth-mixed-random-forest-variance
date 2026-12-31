/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.LogitDecay
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Cutoff

/-!
# Separation of the frequency phase on a single side of the cuts
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


local notation "E" => Lp ℂ 2 unitMeasure
local notation "Op" => (E →L[ℂ] E)
variable {m : Measure ℝ} [IsFiniteMeasure m]

theorem phase_split {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (he : w = v*u)
    (t : ℝ) (z : ℂ) :
    (v:ℂ)^(-(1/2)+Complex.I*t:ℂ) * z =
      lengthWave t w * ((v:ℂ)^(-(1/2)+Complex.I*(0:ℝ):ℂ) * (lengthWave (-t) u * z)) := by
  have hv' : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [Complex.cpow_add _ _ hv',Complex.cpow_def_of_ne_zero hv' (Complex.I*t),
    ← Complex.ofReal_log hv.le,Complex.ofReal_zero,mul_zero,add_zero]
  unfold lengthWave
  rw [he,Real.log_mul hv.ne' hu.ne',Complex.ofReal_add,Complex.ofReal_neg,
    show ((t:ℂ) * (↑(Real.log v) + ↑(Real.log u)) * Complex.I) =
      ↑(Real.log v) * (Complex.I * t) + -((-(t:ℂ)) * ↑(Real.log u) * Complex.I) by ring,
    Complex.exp_add,Complex.exp_neg]
  field_simp

/-- Only the branch on the selected side can contribute to these outputs. -/
theorem split_on_side {s : Set ℝ} {f : ℝ → ℝ}
    {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (hs : (f = id ∧ ∀ x ∈ s, x < v) ∨ (f = (fun x => 1-x) ∧ ∀ x ∈ s, v < x))
    {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hsx : x ∈ s) (t : ℝ) (h : ℝ → ℂ) :
    branchValue t h x v =
      lengthWave t (f x) * branchValue 0 (fun y => lengthWave (-t) (f y) * h y) x v := by
  rcases hs with ⟨rfl,hxv⟩|⟨rfl,hxv⟩
  · have h' := hxv x hsx
    simp only [branchValue,h',h'.not_gt,ite_true,ite_false,add_zero,id_eq]
    exact phase_split (div_pos hx.1 hv.1) hv.1 (mul_div_cancel₀ _ hv.1.ne').symm t _
  have h' := hxv x hsx
  simp only [branchValue,h',h'.not_gt,ite_true,ite_false,zero_add]
  have hp := sub_pos.mpr hv.2
  refine phase_split ?_ hp ?_ t _
  · rw [sub_pos,div_lt_one hp]
    linarith [hx.2]
  · field_simp
    ring

/-- Expose the common multiplier between the two localized branches. -/
theorem single_phase (hm : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1)
    {s : Set ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (hs : ∀ᵐ v ∂m, (f = id ∧ ∀ x ∈ s, x < v) ∨ (f = (fun x => 1-x) ∧ ∀ x ∈ s, v < x))
    {P : Op} (hp : ∀ h : E, P h =ᵐ[unitMeasure] s.indicator h)
    {M : ℝ → Op} (he : ∀ t (h : E), M t h =ᵐ[unitMeasure] fun x => lengthWave t (f x) * h x)
    (c t : ℝ) :
    P * (transferOp t m * (1 - corners c)) =
      M t * (P * (transferOp 0 m * (1 - corners c))) * M (-t) := by
  ext1 h
  let u := (1 - corners c : Op) h
  let w := (1 - corners c : Op) (M (-t) h)
  have hw : w =ᵐ[unitMeasure] fun x => lengthWave (-t) (f x) * u x := by
    filter_upwards [central_rep c (M (-t) h),central_rep c h,he (-t) h] with x hx hy hz
    unfold u w
    rw [hx,hy]
    by_cases ht : x ∈ Set.Icc c (1-c) <;> simp [hz,ht]
  have hu := (Lp.stronglyMeasurable u).measurable
  have hc := branchValue_congr (ae_iff.mp hm) 0 (Lp.stronglyMeasurable w).measurable
    (by unfold lengthWave; fun_prop) hw
  change P (transferOp t m u) = M t (P (transferOp 0 m w))
  apply Lp.ext
  filter_upwards [he t (P (transferOp 0 m w)),hp (transferOp t m u),hp (transferOp 0 m w),
    (transferOp_spec (ae_iff.mp hm) t u).2,(transferOp_spec (ae_iff.mp hm) 0 w).2,
    hc,ae_unit_mem] with x h₁ h₂ h₃ h₄ h₅ h₆ hx
  by_cases hx' : x ∈ s
  · rw [h₁,h₂,h₃,Set.indicator_of_mem hx',Set.indicator_of_mem hx',h₄,h₅,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hm,hs,h₆] with v hv hvs heq
    rw [heq]
    exact split_on_side hv hvs hx hx' t _
  simp [h₁,h₂,h₃,hx']


end SpectralPhaseTransitionGeneralizedHermiteLaw
