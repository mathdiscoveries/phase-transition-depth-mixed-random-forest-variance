/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Noise
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Basic

/-!
# Integrated variance of a square-integrable deterministic kernel
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem white_noise_row.{u,v} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type v} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {W : E → Ω → ℝ} (hW : IsWhiteNoise Pr W) (f h : E) (n σ : ℝ) (hn : 0 < n) :
    Var[fun ω => inner ℝ f h + σ / √n * W h ω; Pr] = σ^2/n * ‖h‖^2 := by
  have hl := hW.1 h
  have hm := hl.aemeasurable.aestronglyMeasurable.const_mul (σ / √n)
  rw [variance_const_add hm, variance_const_mul, hl.variance_eq, variance_id_gaussianReal,
    div_pow, Real.sq_sqrt hn.le, NNReal.coe_pow, coe_nnnorm]

theorem kernel_rows {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {K : X → X → ℝ} (hK : MemLp (fun p : X × X => K p.1 p.2) 2 (μ.prod μ)) :
    ∀ᵐ x ∂μ, MemLp (K x) 2 μ := by
  filter_upwards [hK.aestronglyMeasurable.prodMk_left, hK.integrable_sq.prod_right_ae] with x hm hi
  exact (memLp_two_iff_integrable_sq hm).mpr hi

theorem row_inner {X : Type} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} (hg : MemLp g 2 μ) (h : Lp ℝ 2 μ) :
    inner ℝ (classOf μ g) h = ∫ y, g y * h y ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_classOf hg] with y hy
  simp [hy, mul_comm]

theorem row_norm_sq {X : Type} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} (hg : MemLp g 2 μ) :
    ‖classOf μ g‖^2 = ∫ y, g y ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, row_inner hg]
  exact integral_congr_ae ((coeFn_classOf hg).mono fun y hy => by simp [hy, sq])

/-- The stochastic calculation in C2, before identifying the kernel norm with the operator norm
in the Hilbert–Schmidt class. The row can depend on the observation point. -/
theorem integrated_noise.{u} {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {K : X → X → ℝ} (hK : MemLp (fun p : X × X => K p.1 p.2) 2 (μ.prod μ))
    {Ω : Type u} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {W : Lp ℝ 2 μ → Ω → ℝ} (hW : IsWhiteNoise Pr W) (f : Lp ℝ 2 μ)
    (n σ : ℝ) (hn : 0 < n) :
    ∫ x, variance (fun ω => inner ℝ f (classOf μ (K x)) +
      σ / √n * W (classOf μ (K x)) ω) Pr ∂μ =
      σ ^ 2 / n * ∫ p, K p.1 p.2 ^ 2 ∂μ.prod μ := by
  simp_rw [white_noise_row hW f _ n σ hn]
  rw [integral_const_mul, integral_prod _ hK.integrable_sq,
    integral_congr_ae ((kernel_rows hK).mono fun _ hx => row_norm_sq hx)]

end SpectralPhaseTransitionGeneralizedHermiteLaw
