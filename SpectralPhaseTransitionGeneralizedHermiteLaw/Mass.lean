/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.OperatorNorm
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Threshold

/-!
# Mass functional for the zero-frequency transfer operator
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem integral_affine_test {b l : ℝ} (hb : 0 ≤ b) (hl : 0 < l) (hbl : b + l ≤ 1)
    (h : ℝ → ℂ) (c : ℂ) (ψ : ℝ → ℂ) :
    ∫ x, (Set.Ioo b (b+l)).indicator (fun x => c * (ψ x * h ((x-b)/l))) x ∂unitMeasure =
      (l:ℂ) * c * ∫ x, ψ (b+l*x) * h x ∂unitMeasure := by
  unfold unitMeasure
  have hsub : Set.Ioo b (b + l) ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨hb.trans_lt hx.1, hx.2.trans_le hbl⟩
  have himg : (fun u => b + l * u) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo b (b + l) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨by nlinarith [mul_pos hl hu.1], by nlinarith [mul_lt_mul_of_pos_left hu.2 hl]⟩
    · intro hx
      refine ⟨(x - b) / l, ⟨div_pos (sub_pos.2 hx.1) hl, ?_⟩, by field_simp; ring⟩
      rw [div_lt_one hl]; linarith [hx.2]
  rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub, ← himg,
    integral_image_eq_integral_abs_deriv_smul (f := fun u => b+l*u) (f' := fun _ => l)
      measurableSet_Ioo (fun x _ => by
        simpa using (((hasDerivAt_id x).const_mul l).const_add b).hasDerivWithinAt)
      (fun x _ y _ e => mul_left_cancel₀ hl.ne' (add_left_cancel e))]
  simp_rw [abs_of_pos hl, Complex.real_smul, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hl.ne']
  rw [integral_const_mul,integral_const_mul,mul_assoc]

theorem integral_branch {b l : ℝ} (hb : 0 ≤ b) (hl : 0 < l) (hbl : b + l ≤ 1)
    (h : Lp ℂ 2 unitMeasure) (c : ℂ) :
    ∫ x, (Set.Ioo b (b+l)).indicator (fun x => c * h ((x-b)/l)) x ∂unitMeasure =
      (l:ℂ) * c * ∫ x, h x ∂unitMeasure := by
  simpa using integral_affine_test hb hl hbl h c (fun _ => 1)

theorem half_power {v : ℝ} (hv : 0 < v) :
    (v : ℂ) * (v : ℂ) ^ (-(1/2) + Complex.I * (0:ℝ) : ℂ) = ↑(√v) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hv.le, Complex.ofReal_zero, mul_zero, add_zero,
    ← Complex.cpow_one (v:ℂ)]
  conv_lhs => rhs; lhs; rw [Complex.cpow_one]
  conv_rhs => lhs; rw [Complex.cpow_one]
  rw [← Complex.cpow_add _ _ (by exact_mod_cast hv.ne' : (v:ℂ) ≠ 0)]
  push_cast
  norm_num

theorem integral_branchValue {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (h : Lp ℂ 2 unitMeasure) :
    ∫ x, branchValue 0 h x a ∂unitMeasure =
      ((√a + √(1-a) : ℝ) : ℂ) * ∫ x, h x ∂unitMeasure := by
  let f := fun x => branchValue 0 h x a
  have hi : Integrable f unitMeasure := by
    have hd : Measure.dirac a (Set.Ioo 0 1)ᶜ = 0 := by simp [ha]
    apply ((Lp.memLp (transferOp 0 (Measure.dirac a) h)).integrable one_le_two).congr
    simpa only [integral_dirac] using (transferOp_spec hd 0 h).2
  let c := fun u : ℝ => (u:ℂ) ^ (-(1/2) + Complex.I * (0:ℝ) : ℂ)
  have hl : (Set.Iio a).indicator f =ᵐ[unitMeasure]
      (Set.Ioo 0 (0+a)).indicator (fun x => c a * h ((x-0)/a)) := by
    filter_upwards [ae_unit_mem] with x hx
    by_cases e : x < a <;>
      simp [f, branchValue, hx.1, e, c, show x < a → ¬a < x from fun i => i.not_gt]
  have hr : (Set.Ioi a).indicator f =ᵐ[unitMeasure]
      (Set.Ioo a (a+(1-a))).indicator (fun x => c (1-a) * h ((x-a)/(1-a))) := by
    filter_upwards [ae_unit_mem] with x hx
    by_cases e : a < x <;>
      simp [f, branchValue, hx.2, e, c, show a < x → ¬x < a from fun i => i.not_gt]
  have he (x : ℝ) : branchValue 0 h x a =
      (Set.Iio a).indicator f x + (Set.Ioi a).indicator f x := by
    rcases lt_trichotomy x a with hx | rfl | hx
    · simp [hx, hx.not_gt, f]
    · simp [branchValue]
    · simp [hx, hx.not_gt, f]
  simp_rw [he]
  rw [integral_add (hi.indicator measurableSet_Iio) (hi.indicator measurableSet_Ioi),
    integral_congr_ae hl, integral_congr_ae hr, integral_branch le_rfl ha.1 (by linarith [ha.2]),
    integral_branch ha.1.le (sub_pos.mpr ha.2) (by linarith), ← add_mul, Complex.ofReal_add]
  unfold c
  rw [half_power ha.1, half_power (sub_pos.mpr ha.2)]

theorem integrable_branchValue {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Set.Ioo 0 1)ᶜ = 0) (t : ℝ) (h : Lp ℂ 2 unitMeasure) :
    Integrable (Function.uncurry (branchValue t h)) (unitMeasure.prod ν) := by
  suffices MemLp (Function.uncurry (branchValue t h)) 2 (unitMeasure.prod ν) from
    this.integrable one_le_two
  have hm := branch_joint t h
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [lintegral_prod_symm _ (hm.enorm.pow_const 2).aemeasurable]
  have he : ∀ᵐ a ∂ν, ∫⁻ x, ‖branchValue t h x a‖ₑ ^ 2 ∂unitMeasure = 2 * ‖h‖ₑ ^ 2 := by
    filter_upwards [ae_mem_unit hν] with a ha
    have he := weighted_branch t ha h (fun _ => 1) measurable_const
    simp only [one_mul, one_add_one_eq_two] at he
    rw [he, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_norm_sq]
  change (∫⁻ a, ∫⁻ x, ‖branchValue t h x a‖ₑ ^ 2 ∂unitMeasure ∂ν) < ∞
  rw [lintegral_congr_ae he, lintegral_const]
  finiteness

theorem transfer_mass {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0 : ℝ) 1) (h : Lp ℂ 2 unitMeasure) :
    ∫ x, transferOp 0 ν h x ∂unitMeasure =
      (growthFactor ν : ℂ) * ∫ x, h x ∂unitMeasure := by
  have hm : ν (Set.Ioo 0 1)ᶜ = 0 := ae_iff.mp hν
  rw [integral_congr_ae (transferOp_spec hm 0 h).2,
    integral_integral_swap (integrable_branchValue hm 0 h), growthFactor,
    ← integral_complex_ofReal, ← integral_mul_const]
  exact integral_congr_ae (hν.mono fun a ha => integral_branchValue ha h)

end SpectralPhaseTransitionGeneralizedHermiteLaw
