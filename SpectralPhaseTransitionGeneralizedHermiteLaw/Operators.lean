/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Group.LIntegral

/-!
# The transfer operators are well defined

The operators `U_t[m]` on `L²(0,1)` and `∫ U_v m(dv)` on `L²(Ω)` are given by their branch integrals.
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The change of variables `x = b + ℓ u` on one branch, for `L²(0,1)`. -/
theorem lintegral_branch {b l : ℝ} (hb : 0 ≤ b) (hl : 0 < l) (hbl : b + l ≤ 1) (G : ℝ → ℝ≥0∞)
    {k : ℝ → ℝ≥0∞}
    (hk : ∀ x ∈ Set.Ioo (0 : ℝ) 1, k x =
      if x ∈ Set.Ioo b (b + l) then ENNReal.ofReal l⁻¹ * G ((x - b) / l) else 0) :
    ∫⁻ x, k x ∂unitMeasure = ∫⁻ x, G x ∂unitMeasure := by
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
  calc ∫⁻ x in Set.Ioo 0 1, k x
      = ∫⁻ x in Set.Ioo 0 1, (Set.Ioo b (b + l)).indicator
          (fun x => ENNReal.ofReal l⁻¹ * G ((x - b) / l)) x := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
        rw [hk x hx, Set.indicator_apply]
    _ = ∫⁻ x in Set.Ioo b (b + l), ENNReal.ofReal l⁻¹ * G ((x - b) / l) := by
        rw [setLIntegral_indicator measurableSet_Ioo, Set.inter_eq_left.2 hsub]
    _ = ∫⁻ u in Set.Ioo 0 1, ENNReal.ofReal |l| *
          (ENNReal.ofReal l⁻¹ * G ((b + l * u - b) / l)) := by
        rw [← himg]
        refine lintegral_image_eq_lintegral_abs_deriv_mul (f := fun u => b + l * u)
          (f' := fun _ => l) measurableSet_Ioo (fun x _ => ?_) (fun x _ y _ hxy => ?_) _
        · simpa using (((hasDerivAt_id x).const_mul l).const_add b).hasDerivWithinAt
        · exact mul_left_cancel₀ hl.ne' (add_left_cancel hxy)
    _ = ∫⁻ x in Set.Ioo 0 1, G x := by
        refine lintegral_congr fun u => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos hl, mul_inv_cancel₀ hl.ne',
          ENNReal.ofReal_one, one_mul, add_sub_cancel_left, mul_div_cancel_left₀ _ hl.ne']

/-- The same change of variables on the strip, where the second coordinate is also translated. -/
theorem lintegral_strip_branch {b l : ℝ} (hb : 0 ≤ b) (hl : 0 < l) (hbl : b + l ≤ 1) (e : ℝ)
    {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) {k : ℝ × ℝ → ℝ≥0∞} (hkm : Measurable k)
    (hk : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ s, k (x, s) =
      if x ∈ Set.Ioo b (b + l) then ENNReal.ofReal l⁻¹ * G ((x - b) / l, s + e) else 0) :
    ∫⁻ p, k p ∂stripMeasure = ∫⁻ p, G p ∂stripMeasure := by
  unfold stripMeasure
  have : SFinite unitMeasure := by unfold unitMeasure; infer_instance
  rw [lintegral_prod _ hkm.aemeasurable, lintegral_prod _ hG.aemeasurable]
  refine lintegral_branch hb hl hbl (fun x => ∫⁻ s, G (x, s)) fun x hx => ?_
  simp only [hk x hx]
  split_ifs with h
  · rw [lintegral_const_mul _ (by fun_prop)]
    congr 1
    exact lintegral_add_right_eq_self (fun s => G ((x - b) / l, s)) e
  · simp

instance : SFinite unitMeasure := by unfold unitMeasure; infer_instance
instance : IsProbabilityMeasure unitMeasure := ⟨by simp [unitMeasure]⟩
instance : SFinite stripMeasure := by unfold stripMeasure; infer_instance

theorem ae_unit_mem : ∀ᵐ x ∂unitMeasure, x ∈ Set.Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo

theorem enorm_cpow_sq {v : ℝ} (hv : 0 < v) (t : ℝ) :
    ‖(v : ℂ) ^ (-(1 / 2) + Complex.I * t : ℂ)‖ₑ ^ 2 = ENNReal.ofReal v⁻¹ := by
  have h : ‖(v : ℂ) ^ (-(1 / 2) + Complex.I * t : ℂ)‖ ^ 2 = v⁻¹ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hv, ← Real.rpow_natCast, ← Real.rpow_mul hv.le]
    simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im]
    norm_num [Real.rpow_neg_one]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h]

theorem enorm_sqrt_inv_sq {v : ℝ} (hv : 0 < v) :
    ‖(((√v)⁻¹ : ℝ) : ℂ)‖ₑ ^ 2 = ENNReal.ofReal v⁻¹ := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq_abs,
    inv_pow, Real.sq_sqrt hv.le]

section Operators

variable {m : Measure ℝ} [IsFiniteMeasure m]

omit [IsFiniteMeasure m] in
theorem ae_mem_unit (hm : m (Set.Ioo 0 1)ᶜ = 0) : ∀ᵐ v ∂m, v ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff]; exact hm

theorem transferOp_spec (hm : m (Set.Ioo 0 1)ᶜ = 0) (t : ℝ) (h : Lp ℂ 2 unitMeasure) :
    (∀ᵐ x ∂unitMeasure, Integrable (branchValue t h x) m) ∧
      transferOp t m h =ᵐ[unitMeasure] fun x => ∫ v, branchValue t h x v ∂m := by
  let c₁ : ℝ × ℝ → ℂ := fun p => if p.1 < p.2 then (p.2 : ℂ) ^ (-(1 / 2) + Complex.I * t : ℂ) else 0
  let c₂ : ℝ × ℝ → ℂ := fun p =>
    if p.2 < p.1 then ((1 - p.2 : ℝ) : ℂ) ^ (-(1 / 2) + Complex.I * t : ℂ) else 0
  have hc₁ : Measurable c₁ := Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    (by fun_prop) measurable_const
  have hc₂ : Measurable c₂ := Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    (by fun_prop) measurable_const
  obtain ⟨T₁, hT₁⟩ := exists_branchOp (μ := unitMeasure) (m := m) (c := c₁)
    (ψ := fun p => p.1 / p.2) hc₁ (by fun_prop) (by
      filter_upwards [ae_mem_unit hm] with v hv F _
      refine (lintegral_branch le_rfl hv.1 (by linarith [hv.2]) F fun x hx => ?_).le
      simp only [c₁, Set.mem_Ioo, hx.1, true_and, zero_add, sub_zero]
      split_ifs
      · rw [enorm_cpow_sq hv.1]
      · simp)
  obtain ⟨T₂, hT₂⟩ := exists_branchOp (μ := unitMeasure) (m := m) (c := c₂)
    (ψ := fun p => (p.1 - p.2) / (1 - p.2)) hc₂ (by fun_prop) (by
      filter_upwards [ae_mem_unit hm] with v hv F _
      refine (lintegral_branch hv.1.le (sub_pos.2 hv.2) (by linarith) F fun x hx => ?_).le
      simp only [c₂, Set.mem_Ioo, add_sub_cancel, hx.2, and_true]
      split_ifs
      · rw [enorm_cpow_sq (sub_pos.2 hv.2)]
      · simp)
  have hb : ∀ (h : Lp ℂ 2 unitMeasure) (x v : ℝ), branchValue t h x v =
      c₁ (x, v) * h (x / v) + c₂ (x, v) * h ((x - v) / (1 - v)) := fun h x v => by
    simp only [branchValue, c₁, c₂]
    split_ifs <;> simp
  have hint : ∀ h : Lp ℂ 2 unitMeasure, ∀ᵐ x ∂unitMeasure, Integrable (branchValue t h x) m := fun h => by
    filter_upwards [(hT₁ h).1, (hT₂ h).1] with x h1 h2
    exact (h1.add h2).congr (Eventually.of_forall fun v => (hb h x v).symm)
  have hval : ∀ h : Lp ℂ 2 unitMeasure,
      (T₁ + T₂) h =ᵐ[unitMeasure] fun x => ∫ v, branchValue t h x v ∂m := fun h => by
    filter_upwards [(hT₁ h).1, (hT₂ h).1, (hT₁ h).2, (hT₂ h).2, Lp.coeFn_add (T₁ h) (T₂ h)]
      with x h1 h2 h3 h4 h5
    rw [add_apply, h5, Pi.add_apply, h3, h4, ← integral_add h1 h2]
    exact integral_congr_ae (Eventually.of_forall fun v => (hb h x v).symm)
  have hop : transferOp t m = T₁ + T₂ := by
    refine clmOf_eq _ fun h => ?_
    have hmem : MemLp (fun x => ∫ v, branchValue t h x v ∂m) 2 unitMeasure :=
      (Lp.memLp ((T₁ + T₂) h)).ae_eq (hval h)
    exact Lp.ext ((hval h).trans (coeFn_classOf hmem).symm)
  exact ⟨hint h, hop ▸ hval h⟩

theorem stripOp_spec (hm : m (Set.Ioo 0 1)ᶜ = 0) (g : Lp ℂ 2 stripMeasure) :
    (∀ᵐ p ∂stripMeasure, Integrable (stripValue g p) m) ∧
      stripOp m g =ᵐ[stripMeasure] fun p => ∫ v, stripValue g p v ∂m := by
  let c₁ : (ℝ × ℝ) × ℝ → ℂ := fun p => if p.1.1 < p.2 then (((√p.2)⁻¹ : ℝ) : ℂ) else 0
  let c₂ : (ℝ × ℝ) × ℝ → ℂ := fun p => if p.2 < p.1.1 then (((√(1 - p.2))⁻¹ : ℝ) : ℂ) else 0
  have hc₁ : Measurable c₁ := Measurable.ite
    (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd)
    (by fun_prop) measurable_const
  have hc₂ : Measurable c₂ := Measurable.ite
    (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
    (by fun_prop) measurable_const
  obtain ⟨T₁, hT₁⟩ := exists_branchOp (μ := stripMeasure) (m := m) (c := c₁)
    (ψ := fun p => (p.1.1 / p.2, p.1.2 + Real.log p.2)) hc₁ (by fun_prop) (by
      filter_upwards [ae_mem_unit hm] with v hv F hF
      refine (lintegral_strip_branch le_rfl hv.1 (by linarith [hv.2]) (Real.log v) hF
        ?_ fun x hx s => ?_).le
      · have h1 : Measurable fun p : ℝ × ℝ => c₁ (p, v) := hc₁.comp measurable_prodMk_right
        exact (h1.enorm.pow_const 2).mul (hF.comp (by fun_prop))
      simp only [c₁, Set.mem_Ioo, hx.1, true_and, zero_add, sub_zero]
      split_ifs
      · rw [enorm_sqrt_inv_sq hv.1]
      · simp)
  obtain ⟨T₂, hT₂⟩ := exists_branchOp (μ := stripMeasure) (m := m) (c := c₂)
    (ψ := fun p => ((p.1.1 - p.2) / (1 - p.2), p.1.2 + Real.log (1 - p.2))) hc₂ (by fun_prop) (by
      filter_upwards [ae_mem_unit hm] with v hv F hF
      refine (lintegral_strip_branch hv.1.le (sub_pos.2 hv.2) (by linarith) (Real.log (1 - v)) hF
        ?_ fun x hx s => ?_).le
      · have h1 : Measurable fun p : ℝ × ℝ => c₂ (p, v) := hc₂.comp measurable_prodMk_right
        exact (h1.enorm.pow_const 2).mul (hF.comp (by fun_prop))
      simp only [c₂, Set.mem_Ioo, add_sub_cancel, hx.2, and_true]
      split_ifs
      · rw [enorm_sqrt_inv_sq (sub_pos.2 hv.2)]
      · simp)
  have hb : ∀ (g : Lp ℂ 2 stripMeasure) (p : ℝ × ℝ) (v : ℝ), stripValue g p v =
      c₁ (p, v) * g (p.1 / v, p.2 + Real.log v) +
        c₂ (p, v) * g ((p.1 - v) / (1 - v), p.2 + Real.log (1 - v)) := fun g p v => by
    simp only [stripValue, c₁, c₂]
    split_ifs <;> simp
  have hint : ∀ g : Lp ℂ 2 stripMeasure, ∀ᵐ p ∂stripMeasure, Integrable (stripValue g p) m := fun g => by
    filter_upwards [(hT₁ g).1, (hT₂ g).1] with p h1 h2
    exact (h1.add h2).congr (Eventually.of_forall fun v => (hb g p v).symm)
  have hval : ∀ g : Lp ℂ 2 stripMeasure,
      (T₁ + T₂) g =ᵐ[stripMeasure] fun p => ∫ v, stripValue g p v ∂m := fun g => by
    filter_upwards [(hT₁ g).1, (hT₂ g).1, (hT₁ g).2, (hT₂ g).2, Lp.coeFn_add (T₁ g) (T₂ g)]
      with p h1 h2 h3 h4 h5
    rw [add_apply, h5, Pi.add_apply, h3, h4, ← integral_add h1 h2]
    exact integral_congr_ae (Eventually.of_forall fun v => (hb g p v).symm)
  have hop : stripOp m = T₁ + T₂ := by
    refine clmOf_eq _ fun g => ?_
    have hmem : MemLp (fun p => ∫ v, stripValue g p v ∂m) 2 stripMeasure :=
      (Lp.memLp ((T₁ + T₂) g)).ae_eq (hval g)
    exact Lp.ext ((hval g).trans (coeFn_classOf hmem).symm)
  exact ⟨hint g, hop ▸ hval g⟩

end Operators

theorem transfer_operator_setup (m : Measure ℝ) [IsFiniteMeasure m] (hm : m (Set.Ioo 0 1)ᶜ = 0) :
    (∀ (t : ℝ) (h : Lp ℂ 2 unitMeasure),
      (∀ᵐ x ∂unitMeasure, Integrable (branchValue t h x) m) ∧
        transferOp t m h =ᵐ[unitMeasure] fun x => ∫ v, branchValue t h x v ∂m) ∧
    ∀ g : Lp ℂ 2 stripMeasure,
      (∀ᵐ p ∂stripMeasure, Integrable (stripValue g p) m) ∧
        stripOp m g =ᵐ[stripMeasure] fun p => ∫ v, stripValue g p v ∂m :=
  ⟨fun t h => transferOp_spec hm t h, fun g => stripOp_spec hm g⟩

end SpectralPhaseTransitionGeneralizedHermiteLaw
