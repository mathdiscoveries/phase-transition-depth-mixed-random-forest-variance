/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Seed

/-!
# Branch values of almost everywhere equal functions

The integrands `branchValue` and `stripValue` are defined for functions, while the operators act on
classes of functions. For a finite cut measure `m` concentrated on `(0,1)`, two measurable functions
that agree almost everywhere give equal integrands for almost every point and then `m`-almost every
cut. The file also evaluates `U_0[δ_{1/2}]` on the constant function `1`.
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {m : Measure ℝ} [IsFiniteMeasure m]

/-- Two measurable functions that agree almost everywhere on `(0,1)` have the same integrands
`branchValue t · x v`, for almost every `x` and then `m`-almost every `v`. -/
theorem branchValue_congr (hm : m (Set.Ioo 0 1)ᶜ = 0) (t : ℝ) {f g : ℝ → ℂ} (hf : Measurable f)
    (hg : Measurable g) (hfg : f =ᵐ[unitMeasure] g) :
    ∀ᵐ x ∂unitMeasure, ∀ᵐ v ∂m, branchValue t f x v = branchValue t g x v := by
  let c₁ : ℝ × ℝ → ℂ := fun p => if p.1 < p.2 then (p.2 : ℂ) ^ (-(1 / 2) + Complex.I * t : ℂ) else 0
  let c₂ : ℝ × ℝ → ℂ := fun p =>
    if p.2 < p.1 then ((1 - p.2 : ℝ) : ℂ) ^ (-(1 / 2) + Complex.I * t : ℂ) else 0
  have hc₁ : Measurable c₁ := Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    (by fun_prop) measurable_const
  have hc₂ : Measurable c₂ := Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    (by fun_prop) measurable_const
  have hT₁ := branch_ae_congr (μ := unitMeasure) (m := m) (c := c₁)
    (ψ := fun p => p.1 / p.2) hc₁ (by fun_prop) (by
      filter_upwards [ae_mem_unit hm] with v hv F _
      refine (lintegral_branch le_rfl hv.1 (by linarith [hv.2]) F fun x hx => ?_).le
      simp only [c₁, Set.mem_Ioo, hx.1, true_and, zero_add, sub_zero]
      split_ifs
      · rw [enorm_cpow_sq hv.1]
      · simp) hf hg hfg
  have hT₂ := branch_ae_congr (μ := unitMeasure) (m := m) (c := c₂)
    (ψ := fun p => (p.1 - p.2) / (1 - p.2)) hc₂ (by fun_prop) (by
      filter_upwards [ae_mem_unit hm] with v hv F _
      refine (lintegral_branch hv.1.le (sub_pos.2 hv.2) (by linarith) F fun x hx => ?_).le
      simp only [c₂, Set.mem_Ioo, add_sub_cancel, hx.2, and_true]
      split_ifs
      · rw [enorm_cpow_sq (sub_pos.2 hv.2)]
      · simp) hf hg hfg
  have hb : ∀ (h : ℝ → ℂ) (x v : ℝ), branchValue t h x v =
      c₁ (x, v) * h (x / v) + c₂ (x, v) * h ((x - v) / (1 - v)) := fun h x v => by
    simp only [branchValue, c₁, c₂]
    split_ifs <;> simp
  filter_upwards [hT₁, hT₂] with x h1 h2
  filter_upwards [h1, h2] with v h3 h4
  rw [hb, hb, h3, h4]

/-- Two measurable functions that agree almost everywhere on `(0,1) × ℝ` have the same integrands
`stripValue · p v`, for almost every `p` and then `m`-almost every `v`. -/
theorem stripValue_congr (hm : m (Set.Ioo 0 1)ᶜ = 0) {f g : ℝ × ℝ → ℂ} (hf : Measurable f)
    (hg : Measurable g) (hfg : f =ᵐ[stripMeasure] g) :
    ∀ᵐ p ∂stripMeasure, ∀ᵐ v ∂m, stripValue f p v = stripValue g p v := by
  let c₁ : (ℝ × ℝ) × ℝ → ℂ := fun p => if p.1.1 < p.2 then (((√p.2)⁻¹ : ℝ) : ℂ) else 0
  let c₂ : (ℝ × ℝ) × ℝ → ℂ := fun p => if p.2 < p.1.1 then (((√(1 - p.2))⁻¹ : ℝ) : ℂ) else 0
  have hc₁ : Measurable c₁ := Measurable.ite
    (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd)
    (by fun_prop) measurable_const
  have hc₂ : Measurable c₂ := Measurable.ite
    (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
    (by fun_prop) measurable_const
  have hT₁ := branch_ae_congr (μ := stripMeasure) (m := m) (c := c₁)
    (ψ := fun p => (p.1.1 / p.2, p.1.2 + Real.log p.2)) hc₁ (by fun_prop) (by
      filter_upwards [ae_mem_unit hm] with v hv F hF
      refine (lintegral_strip_branch le_rfl hv.1 (by linarith [hv.2]) (Real.log v) hF
        ?_ fun x hx s => ?_).le
      · have h1 : Measurable fun p : ℝ × ℝ => c₁ (p, v) := hc₁.comp measurable_prodMk_right
        exact (h1.enorm.pow_const 2).mul (hF.comp (by fun_prop))
      simp only [c₁, Set.mem_Ioo, hx.1, true_and, zero_add, sub_zero]
      split_ifs
      · rw [enorm_sqrt_inv_sq hv.1]
      · simp) hf hg hfg
  have hT₂ := branch_ae_congr (μ := stripMeasure) (m := m) (c := c₂)
    (ψ := fun p => ((p.1.1 - p.2) / (1 - p.2), p.1.2 + Real.log (1 - p.2))) hc₂ (by fun_prop) (by
      filter_upwards [ae_mem_unit hm] with v hv F hF
      refine (lintegral_strip_branch hv.1.le (sub_pos.2 hv.2) (by linarith) (Real.log (1 - v)) hF
        ?_ fun x hx s => ?_).le
      · have h1 : Measurable fun p : ℝ × ℝ => c₂ (p, v) := hc₂.comp measurable_prodMk_right
        exact (h1.enorm.pow_const 2).mul (hF.comp (by fun_prop))
      simp only [c₂, Set.mem_Ioo, add_sub_cancel, hx.2, and_true]
      split_ifs
      · rw [enorm_sqrt_inv_sq (sub_pos.2 hv.2)]
      · simp) hf hg hfg
  have hb : ∀ (g : ℝ × ℝ → ℂ) (p : ℝ × ℝ) (v : ℝ), stripValue g p v =
      c₁ (p, v) * g (p.1 / v, p.2 + Real.log v) +
        c₂ (p, v) * g ((p.1 - v) / (1 - v), p.2 + Real.log (1 - v)) := fun g p v => by
    simp only [stripValue, c₁, c₂]
    split_ifs <;> simp
  filter_upwards [hT₁, hT₂] with p h1 h2
  filter_upwards [h1, h2] with v h3 h4
  rw [hb, hb, h3, h4]

/-- The class of the constant function `1` in `L²(0,1)`. -/
noncomputable def unitOne : Lp ℂ 2 unitMeasure := classOf unitMeasure fun _ => 1

theorem coeFn_unitOne : unitOne =ᵐ[unitMeasure] fun _ => 1 := coeFn_classOf (memLp_const 1)

theorem unitOne_ne_zero : unitOne ≠ 0 := by
  intro h
  have h1 := coeFn_unitOne
  rw [h] at h1
  have h2 : ∀ᵐ _x ∂unitMeasure, False := by
    filter_upwards [h1, Lp.coeFn_zero ℂ 2 unitMeasure] with x h3 h4
    rw [h4] at h3; simp at h3
  exact h2.exists.elim fun _ h => h

/-- For the midpoint law `δ_{1/2}`, this calculation gives the eigenvalue used to prove the
spectral radius lower bound in `Sanity.singularRadius_half`. -/
theorem transferOp_half_one :
    transferOp 0 (Measure.dirac (1 / 2)) unitOne = ((√2 : ℝ) : ℂ) • unitOne := by
  have hm : (Measure.dirac (1 / 2 : ℝ)) (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Ioo.compl]
    simp only [Set.indicator_apply_eq_zero]
    intro h; exact absurd (by constructor <;> norm_num) h
  have hc : ((1 / 2 : ℝ) : ℂ) ^ (-(1 / 2) + Complex.I * (0 : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) := by
    have h1 : (-(1 / 2) + Complex.I * (0 : ℝ) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_cpow (by norm_num), Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
    norm_num
  refine Lp.ext ?_
  have hhalf : ∀ᵐ x ∂unitMeasure, x ≠ 1 / 2 :=
    ae_restrict_of_ae (Measure.ae_ne volume (1 / 2 : ℝ))
  filter_upwards [(transferOp_spec hm 0 unitOne).2, branchValue_congr hm 0
    (Lp.stronglyMeasurable unitOne).measurable measurable_const coeFn_unitOne,
    Lp.coeFn_smul ((√2 : ℝ) : ℂ) unitOne, coeFn_unitOne, hhalf] with x h1 h2 h3 h4 h5
  rw [h1, h3, integral_congr_ae h2, integral_dirac, Pi.smul_apply, h4, smul_eq_mul, mul_one]
  unfold branchValue
  have h6 : ((1 - 1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [h6, hc, mul_one]
  rcases lt_or_gt_of_ne h5 with h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le), add_zero]
  · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h, zero_add]

end SpectralPhaseTransitionGeneralizedHermiteLaw
