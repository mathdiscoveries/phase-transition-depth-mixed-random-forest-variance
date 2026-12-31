/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.FrequencyTest
public import Mathlib.Topology.MetricSpace.ThickenedIndicator
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Separation by bounded Lipschitz tests and contraction on functions of integral zero
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


/-- Thicken closed sets to pass from Lipschitz tests to measure uniqueness. -/
theorem zero_of_lipschitz_tests {h : Lp ℂ 2 unitMeasure}
    (ht : ∀ ψ : ℝ → ℂ, Measurable ψ → ∀ C : ℝ, (∀ x, ‖ψ x‖ ≤ C) →
      ∀ K : ℝ, 0 ≤ K → (∀ x y, ‖ψ x - ψ y‖ ≤ K * |x-y|) →
      ∫ x, ψ x * h x ∂unitMeasure = 0) : h = 0 := by
  have hi := (Lp.memLp h).integrable one_le_two
  apply Lp.ext
  refine EventuallyEq.trans (ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hi ?_)
    (Lp.coeFn_zero ℂ 2 unitMeasure).symm
  intro s hs
  have hp (n : ℕ) : 0 < (1:ℝ) / (n+1) := by positivity
  let u (n : ℕ) := thickenedIndicator (hp n) s
  let ψ (n : ℕ) (x : ℝ) := ((u n x : ℝ) : ℂ)
  have hm (n : ℕ) : Measurable (ψ n) :=
    (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp (u n).continuous)).measurable
  have hb (n : ℕ) (x : ℝ) : ‖ψ n x‖ ≤ 1 := by
    rw [show ψ n x = _ from rfl, Complex.norm_real, Real.norm_of_nonneg (u n x).coe_nonneg]
    exact thickenedIndicator_le_one (hp n) s x
  have he (n : ℕ) : ∫ x, ψ n x * h x ∂unitMeasure = 0 := by
    refine ht _ (hm n) _ (hb n) _ (NNReal.coe_nonneg (((1:ℝ)/(n+1)).toNNReal⁻¹)) ?_
    intro x y
    have hx := (lipschitzWith_thickenedIndicator (hp n) s).dist_le_mul x y
    simpa only [ψ,u,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      NNReal.dist_eq,Real.dist_eq] using hx
  have hl := thickenedIndicator_tendsto_indicator_closure hp
    tendsto_one_div_add_atTop_nhds_zero_nat s
  rw [hs.closure_eq,tendsto_pi_nhds] at hl
  have hh : Tendsto (fun n => ∫ x, ψ n x * h x ∂unitMeasure) atTop
      (𝓝 (∫ x, s.indicator (fun y => h y) x ∂unitMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖h x‖)
      (fun n => ((hm n).mul (Lp.stronglyMeasurable h).measurable).aestronglyMeasurable)
      hi.norm (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb n x)
    · have hu := (Complex.continuous_ofReal.tendsto _ |>.comp
        ((NNReal.continuous_coe.tendsto _).comp (hl x))).mul_const (h x)
      by_cases hx : x ∈ s <;> simpa [hx,Function.comp_def,ψ,u] using hu
  simp_rw [he,integral_indicator hs.measurableSet] at hh
  exact tendsto_nhds_unique hh tendsto_const_nhds

/-- The constant part of a test drops out before estimating the initial pairing. -/
theorem paired_bound {h : Lp ℂ 2 unitMeasure} (hz : ∫ x, h x ∂unitMeasure = 0)
    {ψ : ℝ → ℂ} {K : ℝ} (hk : 0 ≤ K) (hl : ∀ x y, ‖ψ x - ψ y‖ ≤ K * |x-y|) :
    ‖∫ x, ψ x * h x ∂unitMeasure‖ ≤ K * ∫ x, ‖h x‖ ∂unitMeasure := by
  have hi := (Lp.memLp h).integrable one_le_two
  by_cases ht : Integrable (fun x => ψ x * h x) unitMeasure
  · have he : (∫ x, (ψ x - ψ 0) * h x ∂unitMeasure) = ∫ x, ψ x * h x ∂unitMeasure := by
      simp_rw [sub_mul]
      rw [integral_sub ht (hi.const_mul _),integral_const_mul,hz,mul_zero,sub_zero]
    rw [← he,← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi.norm.const_mul _) ?_
    filter_upwards [ae_unit_mem] with x hx
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (hl x 0).trans ?_
    rw [sub_zero,abs_of_pos hx.1]
    exact mul_le_of_le_one_right hk hx.2.le
  rw [integral_undef ht,norm_zero]
  exact mul_nonneg hk (integral_nonneg fun _ => norm_nonneg _)



/-- At each cut, multiplying the two Lipschitz constants by their child
weights costs at most the sum of the child lengths. -/
theorem test_step {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) (h : Lp ℂ 2 unitMeasure)
    {B : ℝ}
    (ht : ∀ ψ : ℝ → ℂ, Measurable ψ → ∀ C : ℝ, (∀ x, ‖ψ x‖ ≤ C) →
      ∀ K : ℝ, 0 ≤ K → (∀ x y, ‖ψ x - ψ y‖ ≤ K * |x-y|) →
      ‖∫ x, ψ x * h x ∂unitMeasure‖ ≤ K * B)
    {ψ : ℝ → ℂ} (hψ : Measurable ψ) {C : ℝ} (hb : ∀ x, ‖ψ x‖ ≤ C)
    {K : ℝ} (hk : 0 ≤ K) (hl : ∀ x y, ‖ψ x - ψ y‖ ≤ K * |x-y|) :
    ‖∫ x, ψ x * transferOp t ν h x ∂unitMeasure‖ ≤ K * B := by
  have hbound (b l : ℝ) (h₁ : 0 < l) (h₂ : l < 1) :
      ‖childPhase t l * ∫ x, ψ (b+l*x) * h x ∂unitMeasure‖ ≤ l * (K*B) := by
    rw [norm_mul,childPhase_norm t h₁]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr h₂.le)).trans ?_
    rw [← mul_assoc]
    refine ht _ (hψ.comp (by fun_prop)) C (fun _ => hb _) _ (by positivity) ?_
    intro x y
    refine (hl _ _).trans_eq ?_
    rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos h₁]
    ring
  rw [phase_test hν t h hψ hb]
  refine (norm_integral_le_of_norm_le_const (C := K*B) ?_).trans_eq (by simp)
  filter_upwards [hν] with a ha
  apply (norm_add_le _ _).trans
  have ha' := hbound 0 a ha.1 ha.2
  simp only [zero_add] at ha'
  exact (add_le_add ha' (hbound a (1-a) (sub_pos.mpr ha.2)
    (sub_lt_self _ ha.1))).trans_eq (by ring)

/-- At every frequency, a large eigenvalue is detected by the mass functional. -/
theorem mass_detects {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) {z : ℂ} (hz : 1 < ‖z‖)
    {h : Lp ℂ 2 unitMeasure} (he : transferOp t ν h = z • h)
    (hm : ∫ x, h x ∂unitMeasure = 0) : h = 0 := by
  let L := ∫ x, ‖h x‖ ∂unitMeasure
  have hp : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  have hn : 0 < ‖z‖ := lt_trans zero_lt_one hz
  have aux (n : ℕ) : ∀ ψ : ℝ → ℂ, Measurable ψ → ∀ C : ℝ, (∀ x, ‖ψ x‖ ≤ C) →
      ∀ K : ℝ, 0 ≤ K → (∀ x y, ‖ψ x - ψ y‖ ≤ K * |x-y|) →
      ‖∫ x, ψ x * h x ∂unitMeasure‖ ≤ K * (‖z‖⁻¹ ^ n * L) := by
    induction n with
    | zero =>
      intro ψ _ _ _ K hk hl
      simpa [L] using paired_bound hm hk hl
    | succ n ih =>
      intro ψ hψ C hb K hk hl
      have hu := test_step hν t h ih hψ hb hk hl
      have hx : (∫ x, ψ x * transferOp t ν h x ∂unitMeasure) =
          z * ∫ x, ψ x * h x ∂unitMeasure := by
        rw [he,← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul z h] with x hxx
        rw [hxx, Pi.smul_apply,smul_eq_mul,mul_left_comm]
      rw [hx,norm_mul] at hu
      apply le_of_mul_le_mul_left _ hn
      refine hu.trans_eq ?_
      rw [pow_succ]
      field_simp
  apply zero_of_lipschitz_tests
  intro ψ hψ C hb K hk hl
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hn.le)
    (inv_lt_one_of_one_lt₀ hz)).mul_const L).const_mul K
  rw [zero_mul,mul_zero] at ht
  exact norm_le_zero_iff.mp (ge_of_tendsto ht
    (Eventually.of_forall fun n => aux n ψ hψ C hb K hk hl))


end SpectralPhaseTransitionGeneralizedHermiteLaw
