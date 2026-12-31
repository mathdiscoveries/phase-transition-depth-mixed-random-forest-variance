/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.NarrowCut

/-!
# Detecting the stationary vector with two opposite branches
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


local notation "E" => Lp ℂ 2 unitMeasure
local notation "Op" => (E →L[ℂ] E)
variable {m : Measure ℝ} [IsFiniteMeasure m]

theorem cut_integral_ne (hm : m ≠ 0) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : ∀ᵐ v ∂m, f v ∈ Set.Ioo (0:ℝ) 1) :
    (∫ v, childPhase 0 (f v) ∂m) ≠ 0 := by
  have : NeZero m := ⟨hm⟩
  have he : (fun v => childPhase 0 (f v)) =ᵐ[m] fun v => (√(f v):ℂ) :=
    hi.mono fun v hv => half_power hv.1
  rw [integral_congr_ae he,integral_complex_ofReal]
  apply Complex.ofReal_ne_zero.mpr
  apply ne_of_gt
  have hint : Integrable (fun v => √(f v)) m := by
    apply Integrable.mono' (integrable_const (1:ℝ)) hf.sqrt.aestronglyMeasurable
    filter_upwards [hi] with v hv
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr hv.2.le
  have hp := hi.mono fun _ h => Real.sqrt_pos.mpr h.1
  apply (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) hint).mpr
  by_contra! he'
  have hn : ∀ᵐ v ∂m, √(f v) = 0 := ae_iff.mpr (nonpos_iff_eq_zero.mp he')
  obtain ⟨_,hy,hz⟩ := (hp.and hn).exists
  exact hy.ne' hz

/-- Test a masked transfer against the constant function. -/
theorem cut_mass (hm : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1)
    {s : Set ℝ} (hs : MeasurableSet s) {P : Op}
    (hp : ∀ h : E, P h =ᵐ[unitMeasure] s.indicator h) {c : ℝ}
    {l r : ℂ} (h : E)
    (ha : ∀ᵐ v ∂m, ∀ x ∈ Set.Icc c (1-c),
      s.indicator (fun _ => (1:ℂ)) (v*x) = l ∧
      s.indicator (fun _ => (1:ℂ)) (v+(1-v)*x) = r) :
    spatialMass ((P * (transferOp 0 m * (1-corners c))) h) =
      (∫ v, childPhase 0 v * l + childPhase 0 (1-v) * r ∂m) *
        spatialMass ((1-corners c : Op) h) := by
  let u := (1-corners c : Op) h
  let ψ := s.indicator fun _ => (1:ℂ)
  have hb (x) : ‖ψ x‖ ≤ 1 := by by_cases hx : x ∈ s <;> simp [ψ,hx]
  have he : P (transferOp 0 m u) =ᵐ[unitMeasure] fun x => ψ x * transferOp 0 m u x := by
    filter_upwards [hp (transferOp 0 m u)] with x hx
    by_cases h' : x ∈ s <;> simp [hx,ψ,h']
  change spatialMass (P (transferOp 0 m u)) = _ * spatialMass u
  rw [spatialMass_apply,integral_congr_ae he,phase_test hm 0 u (measurable_const.indicator hs) hb,
    spatialMass_apply,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ha] with v hv
  have aux (F : ℝ → ℝ) (z : ℂ) (hz : ∀ x ∈ Set.Icc c (1-c), ψ (F x) = z) :
      (∫ x, ψ (F x) * u x ∂unitMeasure) = z * ∫ x, u x ∂unitMeasure := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [central_rep c h] with x hx
    by_cases hx' : x ∈ Set.Icc c (1-c)
    · rw [hz x hx']
    · unfold u
      rw [hx,Set.indicator_of_notMem hx',mul_zero,mul_zero]
  rw [aux (fun x => v*x) l (fun x hx => (hv x hx).1),
    aux (fun x => v+(1-v)*x) r (fun x hx => (hv x hx).2)]
  ring

/-- The removed two-step contribution must detect the normalized eigenvector. -/
theorem opposite_mass (hm : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1) (hm' : m ≠ 0)
    {a b c e : ℝ} (hc : 0 < c) (he : 0 < e) (ha : e < a) (hb : e < (1-b)*c)
    (hl : b*(1-e) < a) (hr : b < a+(1-a)*c) (hc' : c < 1)
    (hv : ∀ᵐ v ∂m, v ∈ Set.Ioo a b)
    {P Q : Op} (hp : ∀ h : E, P h =ᵐ[unitMeasure] (Set.Iio a).indicator h)
    (hq : ∀ h : E, Q h =ᵐ[unitMeasure] (Set.Ioi b ∩ Set.Icc e (1-e)).indicator h)
    {h : E} (hh : spatialMass ((1-corners c : Op) h) ≠ 0) :
    ((P * (transferOp 0 m * (1-corners e))) * (Q * (transferOp 0 m * (1-corners c)))) h ≠ 0 := by
  let S := Set.Ioi b ∩ Set.Icc e (1-e)
  let g := (Q * (transferOp 0 m * (1-corners c))) h
  have hg : (1-corners e : Op) g = g := by
    apply Lp.ext
    filter_upwards [central_rep e g,hq ((transferOp 0 m * (1-corners c)) h)] with x hx hy
    rw [hx]
    by_cases hx' : x ∈ Set.Icc e (1-e)
    · rw [Set.indicator_of_mem hx']
    · rw [Set.indicator_of_notMem hx']
      unfold g
      rw [mul_apply_eq_comp,hy,Set.indicator_of_notMem (fun h => hx' h.2)]
  have hR := cut_mass hm (measurableSet_Ioi.inter measurableSet_Icc) hq (c:=c) (l:=0) (r:=1) h
  have hL := cut_mass hm measurableSet_Iio hp (c:=e) (l:=1) (r:=0) g
  have hmR : spatialMass g ≠ 0 := by
    unfold g
    rw [hR]
    · simp only [mul_zero,mul_one,zero_add]
      exact mul_ne_zero (cut_integral_ne hm' (f:=fun x => 1-x) (by fun_prop)
        (hm.mono fun v h => ⟨sub_pos.mpr h.2,by linarith [h.1]⟩)) hh
    filter_upwards [hv,hm] with v hv' hv'' x hx
    have h1 := mul_nonneg hv''.1.le (show 0 ≤ 1-x by linarith [hx.2])
    have h2 := mul_nonneg (sub_nonneg.mpr hv''.2.le) (sub_nonneg.mpr hx.1)
    have h3 := mul_nonneg (sub_nonneg.mpr hv''.2.le) (show 0 ≤ 1-c-x by linarith [hx.2])
    have hout : v*x ∉ Set.Ioi b ∩ Set.Icc e (1-e) :=
      fun h' => (show b < v*x from h'.1).not_ge (by nlinarith [hv'.2])
    have hin : v+(1-v)*x ∈ Set.Ioi b ∩ Set.Icc e (1-e) := by
      refine ⟨?_,?_,?_⟩
      · change b < _
        nlinarith [hv'.1,mul_pos (sub_pos.mpr hv'.1) (sub_pos.mpr hc')]
      · nlinarith [hv'.1,mul_pos (sub_pos.mpr hv''.2) (hc.trans_le hx.1)]
      · nlinarith [mul_pos (sub_pos.mpr hv'.2) hc]
    rw [Set.indicator_of_notMem hout,Set.indicator_of_mem hin]
    exact ⟨rfl,rfl⟩
  have hmL : spatialMass ((P * (transferOp 0 m * (1-corners e))) g) ≠ 0 := by
    rw [hL,hg]
    · simp only [mul_zero,mul_one,add_zero]
      exact mul_ne_zero (cut_integral_ne hm' measurable_id hm) hmR
    filter_upwards [hv,hm] with v hv' hv'' x hx
    have hin : v*x ∈ Set.Iio a := by
      change v*x < a
      nlinarith [mul_nonneg (sub_nonneg.mpr hv'.2.le) (he.trans_le hx.1).le,
        mul_nonneg (hv''.1.trans hv'.2).le (sub_nonneg.mpr hx.2)]
    have hout : v+(1-v)*x ∉ Set.Iio a := by
      change ¬ v+(1-v)*x < a
      nlinarith [hv'.1,mul_pos (sub_pos.mpr hv''.2) (he.trans_le hx.1)]
    rw [Set.indicator_of_mem hin,Set.indicator_of_notMem hout]
    exact ⟨rfl,rfl⟩
  exact fun hz => hmL ((congrArg spatialMass hz).trans (map_zero _))


end SpectralPhaseTransitionGeneralizedHermiteLaw
