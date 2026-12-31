/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.ScalarPlancherel
public import SpectralPhaseTransitionGeneralizedHermiteLaw.StripFourier

/-!
# Plancherel for two arbitrary depths of the one-coordinate recursion
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


open FourierTransform
local notation "S" => Lp ℂ 2 stripMeasure
local notation "π" => Real.pi

theorem angular_energy {g : ℝ × ℝ → ℂ} {x : ℝ}
    (hg : Integrable (fun s => g (x,s))) (hm : MemLp (fun s => g (x,s)) 2) :
    Integrable (fun t => ‖stripFourier g t x‖ ^ 2) ∧
    (∫ t, ‖stripFourier g t x‖ ^ 2) = 2 * π * ∫ s, ‖g (x,s)‖ ^ 2 := by
  have hp : 0 < 2 * π := by positivity
  constructor
  · apply (integrable_comp_mul_left_iff _ hp.ne').mp
    refine (Lp.memLp (𝓕 hm.toLp : Lp ℂ 2 (volume : Measure ℝ))).norm.integrable_sq.congr ?_
    filter_upwards [fourier_agrees hg hm] with u hu
    rw [hu,angular_frequency]
  · have he := angular_plancherel hg hm hg hm
    have hi (z : ℂ) : inner ℂ z z = ((‖z‖^2:ℝ):ℂ) := by
      simp [inner_self_eq_norm_sq_to_K]
    simp only [hi,
      integral_complex_ofReal,Complex.real_smul,
      ← Complex.ofReal_mul,Complex.ofReal_inj] at he
    rw [he,mul_inv_cancel_left₀ hp.ne']

theorem strip_sections {g : S} (hg : Integrable g stripMeasure) :
    ∀ᵐ x ∂unitMeasure, Integrable (fun s => g (x,s)) ∧ MemLp (fun s => g (x,s)) 2 := by
  have hi : Integrable (fun p => ‖g p‖^2) (unitMeasure.prod (volume : Measure ℝ)) :=
    (Lp.memLp g).norm.integrable_sq
  filter_upwards [Integrable.prod_right_ae (μ:=unitMeasure) (ν:=volume) hg,hi.prod_right_ae]
    with x hx hs
  exact ⟨hx,(memLp_two_iff_integrable_sq_norm
    ((Lp.stronglyMeasurable g).comp_measurable measurable_prodMk_left).aestronglyMeasurable).mpr hs⟩

theorem stripFourier_mem {g : S} (hg : Integrable g stripMeasure) :
    MemLp (fun p : ℝ × ℝ => stripFourier g p.2 p.1) 2 stripMeasure := by
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      Complex.exp (-Complex.I * p.1.2 * p.2) * g (p.1.1,p.2)) :=
    Measurable.mul (by fun_prop) ((Lp.stronglyMeasurable g).measurable.comp (by fun_prop))
  have hf : StronglyMeasurable (fun p : ℝ × ℝ => stripFourier g p.2 p.1) :=
    hm.stronglyMeasurable.integral_prod_right' (ν:=volume)
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  change Integrable _ (unitMeasure.prod (volume : Measure ℝ))
  refine (integrable_prod_iff ?_).mpr ?_
  · exact (hf.norm.pow 2).aestronglyMeasurable
  have hi : Integrable (fun p => ‖g p‖^2) (unitMeasure.prod (volume : Measure ℝ)) :=
    (Lp.memLp g).norm.integrable_sq
  constructor
  · filter_upwards [strip_sections hg] with x hx
    exact (angular_energy hx.1 hx.2).1
  · refine (hi.integral_prod_left.const_mul (2*π)).congr ?_
    filter_upwards [strip_sections hg] with x hx
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact (angular_energy hx.1 hx.2).2.symm

theorem stripFourier_inner {g h : S} (hg : Integrable g stripMeasure)
    (hh : Integrable h stripMeasure) :
    Integrable (fun p : ℝ × ℝ => inner ℂ (stripFourier g p.2 p.1) (stripFourier h p.2 p.1))
      stripMeasure := by
  have a := stripFourier_mem hg
  have b := stripFourier_mem hh
  refine (L2.integrable_inner (𝕜:=ℂ) a.toLp b.toLp).congr ?_
  filter_upwards [a.coeFn_toLp,b.coeFn_toLp] with p ha hb
  rw [ha,hb]

theorem strip_plancherel {g h : S} (hg : Integrable g stripMeasure)
    (hh : Integrable h stripMeasure) :
    inner ℂ g h = (2*π)⁻¹ • (∫ t, ∫ x, inner ℂ (stripFourier g t x)
      (stripFourier h t x) ∂unitMeasure) := by
  have hi : Integrable (fun p : ℝ × ℝ => inner ℂ (g p) (h p))
      (unitMeasure.prod (volume : Measure ℝ)) := L2.integrable_inner g h
  rw [L2.inner_def]
  change (∫ p, inner ℂ (g p) (h p) ∂unitMeasure.prod (volume : Measure ℝ)) = _
  rw [integral_prod _ hi,← integral_integral_swap
    (f:=fun x t => inner ℂ (stripFourier g t x) (stripFourier h t x))
    (stripFourier_inner hg hh),← integral_smul]
  apply integral_congr_ae
  filter_upwards [strip_sections hg,strip_sections hh] with x hx hy
  exact angular_plancherel hx.1 hx.2 hy.1 hy.2


end SpectralPhaseTransitionGeneralizedHermiteLaw
