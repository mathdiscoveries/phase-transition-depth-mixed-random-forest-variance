/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Spectrum
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Residual

/-!
# A positive square-integrable majorant for the normalized transfer
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem resolvent_positive (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    {R : ℝ} (hR : growthFactor ν < R) (h : Lp ℂ 2 unitMeasure)
    (he : ∀ᵐ x ∂unitMeasure, R * (h x).re - (transferOp 0 ν h x).re = R) :
    ∀ᵐ x ∂unitMeasure, 1 ≤ (h x).re := by
  let f := fun x => if (h x).re < 0 then (-1:ℝ) else 0
  have pos := zero_lt_one.trans ((one_lt_growthFactor hν).trans hR)
  have hf : Measurable f := Measurable.ite (measurableSet_lt
    (Complex.continuous_re.measurable.comp (Lp.stronglyMeasurable h).measurable) measurable_const)
    measurable_const measurable_const
  have hb (x) : |f x| ≤ 1 := by unfold f; split <;> norm_num
  have hn (x) : f x ≤ 0 := by unfold f; split <;> norm_num
  have hp (x) : pullTest ν f x ≤ 0 := integral_nonpos fun _ => add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hn _))
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hn _))
  have hL (x) : -growthFactor ν ≤ pullTest ν f x :=
    (abs_le.mp (by simpa using pullTest_bound hν hb x : |pullTest ν f x| ≤ growthFactor ν)).1
  have hi := ((Lp.memLp h).integrable one_le_two).re
  have hj := ((Lp.memLp (transferOp 0 ν h)).integrable one_le_two).re
  let g := fun x => f x * (h x).re
  have hg : Integrable g unitMeasure := hi.bdd_mul hf.aestronglyMeasurable (Eventually.of_forall hb)
  have hg' (x) : 0 ≤ g x := by
    unfold g f
    split
    · rw [neg_one_mul,neg_nonneg]; linarith
    · simp
  have ht : R * (∫ x, g x ∂unitMeasure) ≤ growthFactor ν * (∫ x, g x ∂unitMeasure) := by
    have h₁ : Integrable (fun x => f x * (transferOp 0 ν h x).re) unitMeasure :=
      hj.bdd_mul hf.aestronglyMeasurable (Eventually.of_forall hb)
    rw [← integral_const_mul,← integral_const_mul]
    refine le_trans (b := ∫ x, f x * (transferOp 0 ν h x).re ∂unitMeasure) ?_ ?_
    · apply integral_mono_ae (hg.const_mul _) h₁
      filter_upwards [he] with x hx
      unfold g
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (hn x) pos.le,congrArg (fun y => f x*y) hx]
    · rw [transfer_test hν h hf hb]
      apply integral_mono (hi.bdd_mul (measurable_pullTest hf).aestronglyMeasurable
        (Eventually.of_forall (pullTest_bound hν hb))) (hg.const_mul _)
      intro x
      change pullTest ν f x * (h x).re ≤ growthFactor ν * (f x * (h x).re)
      by_cases hneg : (h x).re < 0
      · rw [show f x = -1 from ite_eq_left hneg] 
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hL x)) hneg.le]
      · rw [show f x = 0 from ite_eq_right hneg]
        simpa using mul_nonpos_of_nonpos_of_nonneg (hp x) (not_lt.mp hneg)
  have hz : ∫ x, g x ∂unitMeasure = 0 := by
    have h₀ := integral_nonneg (μ := unitMeasure) (f := g) hg'
    nlinarith
  have ha := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hg') hg).mp hz
  have hh : ∀ᵐ x ∂unitMeasure, ‖(0 : Lp ℂ 2 unitMeasure) x‖ ≤ (h x).re := by
    filter_upwards [ha,Lp.coeFn_zero ℂ 2 unitMeasure] with x hx hy
    rw [hy,Pi.zero_apply,norm_zero]
    by_contra! hn'
    simp [g,f,hn',hn'.ne] at hx
  filter_upwards [he,transfer_domination (m := ν) le_rfl (ae_iff.mp hν) 0 hh] with x hx hy
  have h₀ := (norm_nonneg _).trans hy
  nlinarith

/-- One-step action on nonnegative weights with zero on a boundary tie. -/
noncomputable def weightStep (w : ℝ → ℝ) (x v : ℝ) : ℝ :=
  (if x < v then (√v)⁻¹ * w (x/v) else 0) +
    (if v < x then (√(1-v))⁻¹ * w ((x-v)/(1-v)) else 0)

theorem weightStep_nonneg {w : ℝ → ℝ} (hw : ∀ x, 1 ≤ w x) (x v : ℝ) :
    0 ≤ weightStep w x v := by
  have hn (y) := zero_le_one.trans (hw y)
  unfold weightStep
  split_ifs <;> exact add_nonneg (by first | exact mul_nonneg (by positivity) (hn _) | exact le_rfl)
    (by first | exact mul_nonneg (by positivity) (hn _) | exact le_rfl)

theorem weightStep_re (h : ℝ → ℂ) (x : ℝ) {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    (branchValue 0 h x v).re = weightStep (fun y => (h y).re) x v := by
  have ha (u : ℝ) (hu : 0 < u) :
      (u:ℂ)^(-(1/2)+Complex.I*(0:ℝ):ℂ) = ↑(√u)⁻¹ := by
    apply mul_left_cancel₀ (show (u:ℂ) ≠ 0 by exact_mod_cast hu.ne')
    rw [half_power hu,← Complex.ofReal_mul]
    congr 1
    rw [← div_eq_mul_inv, eq_div_iff (by positivity), ← sq, Real.sq_sqrt hu.le]
  unfold branchValue weightStep
  rw [ha _ hv.1,ha _ (sub_pos.mpr hv.2)]
  split_ifs <;> simp


/-- Resolvent weights handle all dimensions with the same one-coordinate bound. -/
theorem exists_weight (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) {R : ℝ}
    (hR : max (ENNReal.ofReal (growthFactor ν)) (singularRadius ν) < ENNReal.ofReal R) :
    ∃ w : ℝ → ℝ, Measurable w ∧ MemLp w 2 unitMeasure ∧ (∀ x, 1 ≤ w x) ∧
      ∀ᵐ x ∂unitMeasure, ∫⁻ v, ENNReal.ofReal (weightStep w x v) ∂ν ≤
        ENNReal.ofReal R * ENNReal.ofReal (w x) := by
  have hA : growthFactor ν < R := lt_of_not_ge fun hn =>
    (max_lt_iff.mp hR).1.not_ge (ENNReal.ofReal_le_ofReal hn)
  have hp := zero_lt_one.trans ((one_lt_growthFactor hν).trans hA)
  have hu : IsUnit (shiftedTransfer R ν) := by
    by_contra hn
    have hx : (R : ℂ) ∈ spectrum ℂ (transferOp 0 ν) := spectrum.mem_iff.mpr hn
    have he := (spectral_radius_bound hν 0).trans_lt hR
    rw [spectralRadius_eq_of_unital] at he
    have hh : ‖(R:ℂ)‖ₑ < ENNReal.ofReal R := (le_iSup₂_of_le _ hx le_rfl).trans_lt he
    rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg hp.le] at hh
    exact lt_irrefl _ hh
  have hf : MemLp (fun _ : ℝ => R) 2 unitMeasure := memLp_const _
  obtain ⟨h,he⟩ := solve_shift hu (hf.toLp _)
  have hr : ∀ᵐ x ∂unitMeasure, R * (h x).re - (transferOp 0 ν h x).re = R := he.and
    hf.coeFn_toLp |>.mono fun _ ⟨ha,hb⟩ => ha.trans hb
  have ha := resolvent_positive hν hA h hr
  let H := fun x => if 1 ≤ (h x).re then h x else (1:ℂ)
  have hm := (Lp.stronglyMeasurable h).measurable
  have hH : Measurable H := Measurable.ite
    (measurableSet_le measurable_const (Complex.continuous_re.measurable.comp hm)) hm measurable_const
  have heq : h =ᵐ[unitMeasure] H := ha.mono fun x hx => (ite_eq_left hx).symm
  let w := fun x => (H x).re
  have hw : Measurable w := Complex.continuous_re.measurable.comp hH
  have hw' (x) : 1 ≤ w x := by unfold w H; split <;> simp_all only [Complex.one_re,le_refl]
  have hi : MemLp w 2 unitMeasure := by
    apply ((Lp.memLp h).ae_eq heq).mono hw.aestronglyMeasurable
    exact Eventually.of_forall fun _ => Complex.abs_re_le_norm _
  refine ⟨w,hw,hi,hw',?_⟩
  have hc : ν (Set.Ioo 0 1)ᶜ = 0 := ae_iff.mp hν
  obtain ⟨hi',he'⟩ := transferOp_spec hc 0 h
  filter_upwards [branchValue_congr hc 0 hm hH heq,hi',he',hr,heq] with x hx hy hz hrx heqx
  have hb : (fun v => (branchValue 0 h x v).re) =ᵐ[ν] weightStep w x := by
    filter_upwards [hx,hν] with v hv hvc
    rw [hv,weightStep_re H x hvc]
  have hj : Integrable (weightStep w x) ν := hy.re.congr hb
  rw [← ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall (weightStep_nonneg hw' x)),
    ← ENNReal.ofReal_mul hp.le,← integral_congr_ae hb]
  apply ENNReal.ofReal_le_ofReal
  have hh : (∫ v, (branchValue 0 h x v).re ∂ν) = (transferOp 0 ν h x).re := by
    rw [hz]
    exact integral_re hy
  rw [hh,show w x = (h x).re from congrArg Complex.re heqx.symm]
  linarith

end SpectralPhaseTransitionGeneralizedHermiteLaw
