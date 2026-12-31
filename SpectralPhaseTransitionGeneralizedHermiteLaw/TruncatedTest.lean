/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.EnvelopeEdge

/-!
# Recovering a norm bound by testing against truncated moduli
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem norm_square_integral (h : Lp ℂ 2 unitMeasure) :
    ∫ x, ‖h x‖^2 ∂unitMeasure = ‖h‖^2 := by
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).mp
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable h)).mp (Lp.memLp h)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,← lintegral_norm_sq]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

theorem norm_of_tests {h : Lp ℂ 2 unitMeasure} (hh : ∀ᵐ x ∂unitMeasure, ‖h x‖ ≤ (h x).re)
    {B : ℝ} (hb : 0 ≤ B) (ht : ∀ f : ℝ → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      (∫ x, f x * (h x).re ∂unitMeasure) ≤ B * √(∫ x, f x ^ 2 ∂unitMeasure)) : ‖h‖ ≤ B := by
  let f (n : ℕ) (x : ℝ) := min ‖h x‖ (n:ℝ)
  have hf (n) : Measurable (f n) := (Lp.stronglyMeasurable h).measurable.norm.min measurable_const
  have hp (n x) : 0 ≤ f n x := by unfold f; positivity
  have hu (n x) : f n x ≤ ‖h x‖ := min_le_left _ _
  have hc (n x) : |f n x| ≤ n := by rw [abs_of_nonneg (hp _ _)]; exact min_le_right _ _
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable h)).mp (Lp.memLp h)
  have he : ∀ᵐ x ∂unitMeasure, (h x).re = ‖h x‖ :=
    hh.mono fun x hx => (Complex.re_le_norm _).antisymm hx
  have ht' : Tendsto (fun n => ∫ x, f n x * (h x).re ∂unitMeasure) atTop (𝓝 (‖h‖^2)) := by
    rw [← norm_square_integral]
    apply tendsto_integral_of_dominated_convergence (fun x => ‖h x‖^2)
      (fun n => ((hf n).mul (Complex.continuous_re.measurable.comp
        (Lp.stronglyMeasurable h).measurable)).aestronglyMeasurable) hi
    · intro n
      filter_upwards [he] with x hx
      rw [Pi.mul_apply,Function.comp_apply,hx,Real.norm_of_nonneg (mul_nonneg (hp _ _) (norm_nonneg _)),sq]
      exact mul_le_mul_of_nonneg_right (hu n x) (norm_nonneg _)
    filter_upwards [he] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖h x‖)] with n hn
    rw [Pi.mul_apply,Function.comp_apply,hx,show f n x = ‖h x‖ from min_eq_left hn,sq]
  have ht'' : ‖h‖ ^ 2 ≤ B * ‖h‖ := by
    apply le_of_tendsto ht'
    filter_upwards with n
    have hfi : MemLp (f n) 2 unitMeasure :=
      MemLp.of_bound (hf _).aestronglyMeasurable n (Eventually.of_forall (hc _))
    refine (ht (f n) (hf _) ⟨n,hc _⟩).trans (mul_le_mul_of_nonneg_left ?_ hb)
    conv_rhs => rw [← Real.sqrt_sq (norm_nonneg h),← norm_square_integral]
    exact Real.sqrt_le_sqrt (integral_mono hfi.integrable_sq hi
      (fun x => pow_le_pow_left₀ (hp n x) (hu n x) _))
  nlinarith [norm_nonneg h]

end SpectralPhaseTransitionGeneralizedHermiteLaw
