/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.MixedMoment
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Wold
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Dual moment estimates for the wandering coefficients
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

local notation "Strip" => Lp ℂ 2 stripMeasure

/-- Cauchy–Schwarz in the gap coordinate, before Hölder in the position coordinate. -/
theorem inner_vertical (h u : Strip) :
    ‖inner ℂ h u‖ₑ ≤ ∫⁻ x, verticalSq h x ^ (1/2:ℝ) * verticalSq u x ^ (1/2:ℝ) ∂unitMeasure := by
  have hh := (Lp.stronglyMeasurable h).measurable
  have hu := (Lp.stronglyMeasurable u).measurable
  rw [L2.inner_def]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  simp only [RCLike.inner_apply, enorm_mul, RCLike.enorm_conj]
  refine (lintegral_prod (μ:=unitMeasure) (ν:=(volume : Measure ℝ))
    (fun p => ‖u p‖ₑ * ‖h p‖ₑ) (hu.enorm.mul hh.enorm).aemeasurable).le.trans ?_
  apply lintegral_mono
  intro x
  have ht := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure ℝ)
    Real.HolderConjugate.two_two (f:=fun s => ‖u (x,s)‖ₑ) (g:=fun s => ‖h (x,s)‖ₑ)
    (hu.comp measurable_prodMk_left).enorm.aemeasurable
    (hh.comp measurable_prodMk_left).enorm.aemeasurable
  dsimp only
  rw [mul_comm]
  simpa only [Pi.mul_apply,ENNReal.rpow_two,verticalSq] using! ht

theorem inner_moments (h u : Strip) {p q : ℝ} (hpq : Real.HolderConjugate p q) :
    ‖inner ℂ h u‖ₑ ≤ vMoment (p/2) h ^ (1/p) * vMoment (q/2) u ^ (1/q) := by
  have ht := ENNReal.lintegral_mul_le_Lp_mul_Lq unitMeasure hpq
    ((measurable_verticalSq h).pow_const (1/2:ℝ)).aemeasurable
    ((measurable_verticalSq u).pow_const (1/2:ℝ)).aemeasurable
  simp only [Pi.mul_apply,← ENNReal.rpow_mul,one_div,inv_mul_eq_div] at ht
  refine (inner_vertical h u).trans ?_
  simpa only [one_div,vMoment] using ht

theorem small_moment {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) (u : Strip) (hu : ‖u‖ = 1) :
    vMoment z u ≤ 2 := by
  have hi : vMoment z u ≤ 1 + ‖u‖ₑ ^ 2 := by
    rw [← integral_verticalSq, ← show ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂unitMeasure = 1 by simp,
      ← lintegral_add_left measurable_const]
    apply lintegral_mono
    intro x
    rcases le_total (verticalSq u x) 1 with he | he
    · exact (ENNReal.rpow_le_one he hz.1.le).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le he hz.2.le).trans
        (by rw [ENNReal.rpow_one]; exact le_add_self)
  simpa [← ofReal_norm,hu,one_add_one_eq_two] using hi

variable {a : ℝ}

/-- Strict concavity detects the unequal branch lengths. -/
theorem shift_contraction (ha : a ∈ Set.Ioo (0:ℝ) 1) (ha' : a ≠ 1/2)
    {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    ∃ b : ℝ≥0∞, b < 1 ∧ ∀ (u : Strip) (r : ℕ),
      vMoment z ((shiftV a ^ r) u) = b^r * vMoment z u := by
  have h := ha.1
  have ht := sub_pos.mpr ha.2
  have he : 2⁻¹ * a⁻¹ ≠ 2⁻¹ * (1-a)⁻¹ := by
    intro he
    field_simp at he
    exact ha' (by linarith)
  refine ⟨ENNReal.ofReal (a * (2⁻¹ * a⁻¹)^z + (1-a) * (2⁻¹ * (1-a)⁻¹)^z),?_,fun u r => ?_⟩
  swap
  · induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ',mul_apply_eq_comp]
      unfold vMoment at ih ⊢
      rw [shift_moment ha _ hz.1,ih,pow_succ',mul_assoc]
  · apply ENNReal.ofReal_lt_one.mpr
    have hj := (Real.strictConcaveOn_rpow hz.1 hz.2).2
      (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) he h ht (by ring)
    simp only [smul_eq_mul,show a * (2⁻¹ * a⁻¹) + (1-a) * (2⁻¹ * (1-a)⁻¹) = 1 by
      field_simp; ring,Real.one_rpow] at hj
    exact hj

theorem coeff_le_adjoint (ha : a ∈ Set.Ioo (0:ℝ) 1) (r : ℕ) (h : Strip) :
    ‖woldCoeff a r h‖ ≤ ‖((shiftV a).adjoint ^ r) h‖ := by
  let u := ((shiftV a).adjoint ^ r) h
  have he := range_residual (shift_norm ha) 1 u
  rw [pow_one,pow_one] at he
  change ‖u - shiftV a ((shiftV a).adjoint u)‖ ≤ ‖u‖
  nlinarith [norm_nonneg u, sq_nonneg ‖(shiftV a).adjoint u‖]

theorem coeff_le_norm (ha : a ∈ Set.Ioo (0:ℝ) 1) (r : ℕ) (h : Strip) :
    ‖woldCoeff a r h‖ ≤ ‖h‖ := by
  apply (coeff_le_adjoint ha r h).trans
  have he := range_residual (shift_norm ha) r h
  nlinarith [norm_nonneg h, sq_nonneg ‖h - (shiftV a ^ r) (((shiftV a).adjoint ^ r) h)‖]

/-- Test the adjoint power against its own normalized output. -/
theorem adjoint_test (r : ℕ) (h : Strip) (hh : ((shiftV a).adjoint ^ r) h ≠ 0) :
    ∃ u : Strip, ‖u‖ = 1 ∧
      ‖((shiftV a).adjoint ^ r) h‖ = ‖inner ℂ h ((shiftV a ^ r) u)‖ := by
  have hi (y : Strip) : inner ℂ h ((shiftV a ^ r) y) =
      inner ℂ (((shiftV a).adjoint ^ r) h) y := by
    clear hh
    induction r generalizing h with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ, mul_apply_eq_comp, mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_left, ih]
  let x := ((shiftV a).adjoint ^ r) h
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr hh
  refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x,?_,?_⟩
  · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx.ne']
  · rw [hi,inner_smul_right]
    change ‖x‖ = ‖((‖x‖⁻¹ : ℝ) : ℂ) * inner ℂ x x‖
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_pos hx,
      sq,← mul_assoc,inv_mul_cancel₀ hx.ne',one_mul]

/-- A single contracting ratio works for all inputs at a fixed higher moment. -/
theorem coeff_moment_decay (ha : a ∈ Set.Ioo (0:ℝ) 1) (ha' : a ≠ 1/2)
    {q : ℝ} (hq : 1 < q) :
    ∃ b : ℝ≥0∞, b < 1 ∧ ∀ (h : Strip) (r : ℕ),
      ‖woldCoeff a r h‖ₑ ≤ vMoment q h ^ (1/(2*q)) * 2 * b^r := by
  let t := Real.conjExponent (2*q)
  have ht : Real.HolderConjugate (2*q) t := Real.HolderConjugate.conjExponent (by linarith)
  have hp := ht.symm.pos
  have hq' := zero_lt_one.trans hq
  have hz : t/2 ∈ Set.Ioo (0:ℝ) 1 := by
    refine ⟨by positivity,?_⟩
    rw [ht.conjugate_eq,div_lt_iff₀ (by norm_num), div_lt_iff₀ (by linarith)]
    linarith
  obtain ⟨b,hb,hb'⟩ := shift_contraction ha ha' hz
  refine ⟨b^(1/t),ENNReal.rpow_lt_one hb (by positivity),fun h r => ?_⟩
  rw [← ofReal_norm]
  apply (ENNReal.ofReal_le_ofReal (coeff_le_adjoint ha r h)).trans
  by_cases he : ((shiftV a).adjoint ^ r) h = 0
  · simp [he]
  obtain ⟨u,hu,hu'⟩ := adjoint_test r h he
  rw [hu',ofReal_norm]
  refine (inner_moments h _ ht).trans ?_
  rw [show 2*q/2 = q by ring,hb',ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1/t),
    ← ENNReal.rpow_natCast_mul,mul_comm (r:ℝ),ENNReal.rpow_mul_natCast,mul_comm ((b^(1/t))^r),
    ← mul_assoc]
  gcongr
  exact (ENNReal.rpow_le_rpow (small_moment hz u hu) (by positivity : 0 ≤ 1/t)).trans
    ((ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)
      (one_div_le_one_div_of_le zero_lt_one ht.symm.lt.le)).trans_eq (by simp))

/-- Convert the extended-real bound to an ordinary geometric majorant. -/
theorem coeff_family_decay (ha : a ∈ Set.Ioo (0:ℝ) 1) (ha' : a ≠ 1/2)
    {q : ℝ} (hq : 1 < q) {K R : ℝ≥0∞} (hK : K ≠ ⊤) (hR : R ≠ ⊤)
    {f : ℕ → Strip} (hf : ∀ n, vMoment q (f n) ≤ K * R ^ n) :
    ∃ b C L : ℝ, b ∈ Set.Ico (0:ℝ) 1 ∧ 0 ≤ C ∧ 0 < L ∧
      ∀ n r, ‖woldCoeff a r (f n)‖ ≤ C * L^n * b^r := by
  obtain ⟨b,hb,hb'⟩ := coeff_moment_decay ha ha' hq
  let s := 1 / (2*q)
  have hq' := zero_lt_one.trans hq
  have hs : 0 < s := by unfold s; positivity
  have hbt := hb.trans (by simp : (1:ℝ≥0∞) < ⊤)
  refine ⟨b.toReal, (K^s).toReal * 2, (R^s).toReal + 1,
    ⟨by positivity,by simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hb⟩,
    by positivity,by positivity,fun n r => ?_⟩
  have hm : ‖woldCoeff a r (f n)‖ₑ ≤ K^s * (R^s)^n * 2 * b^r := by
    refine (hb' (f n) r).trans ?_
    rw [← ENNReal.rpow_mul_natCast,mul_comm s,ENNReal.rpow_natCast_mul,
      ← ENNReal.mul_rpow_of_nonneg _ _ hs.le]
    gcongr
    exact hf n
  have hks := (ENNReal.rpow_lt_top_of_nonneg hs.le hK).ne
  have hrs := (ENNReal.rpow_lt_top_of_nonneg hs.le hR).ne
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hks (ENNReal.pow_ne_top hrs)) ENNReal.ofNat_ne_top)
    (ENNReal.pow_ne_top hbt.ne)) hm
  simp only [toReal_enorm,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat] at ht
  refine ht.trans ?_
  rw [mul_right_comm _ _ (2:ℝ)]
  gcongr
  exact le_add_of_nonneg_right zero_le_one

end SpectralPhaseTransitionGeneralizedHermiteLaw
