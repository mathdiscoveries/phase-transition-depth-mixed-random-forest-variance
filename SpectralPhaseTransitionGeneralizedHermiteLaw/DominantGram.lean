/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.GramParity
public import SpectralPhaseTransitionGeneralizedHermiteLaw.SymbolRoot

/-!
# Local Gram integral for a continuous amplitude at zero
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


open scoped ComplexConjugate
open Matrix

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {d : ℕ} [NeZero d]

theorem phaseProduct_bound (m i j : ℕ) {z : ℂ} {b : ℝ} (hz : ‖z‖ ≤ b) :
    ‖phaseProduct m i j z‖ ≤ b^(j+i+2*m) := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,RCLike.norm_conj,norm_pow,norm_pow,← pow_add,
    show m+i+(m+j) = j+i+2*m by omega]
  exact pow_le_pow_left₀ (norm_nonneg _) hz _

theorem mean_gram (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (hne : ν ≠ Measure.dirac (1/2)) (hc : 0 < gapConst ν)
    (d : ℕ) [NeZero d] (k m : ℕ) (i j : Fin (k+1)) (a : ℝ) :
    (∫ x : Fin d → ℝ, a * phaseProduct m i j (↑(√(gapConst ν) * meanCoordinate ν x) * Complex.I) *
      Real.exp (-(x ⬝ᵥ (covMatrix d ν *ᵥ x)))) =
      a * (√Real.pi ^ d / √(covMatrix d ν).det) * hermiteGram ν k m i j := by
  simp_rw [parity_product ν hc,← mul_assoc a, mul_assoc (a * _),
    mul_comm (_ ^ (j.val+i.val+2*m)) (Real.exp _)]
  rw [integral_const_mul,mean_moment hν hne,hermiteGram_entry]
  ring

/-- Polynomial factors are evaluated before rescaling. The amplitude may include
the fixed residual polynomial and the squared norm of the projected seed. -/
theorem dominant_gram (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (hne : ν ≠ Measure.dirac (1/2)) (ha : 1 < growthFactor ν) (hc : 0 < gapConst ν)
    {U : Set (Fin d → ℝ)} (hm : MeasurableSet U) (hu : U ∈ 𝓝 0)
    (hl : ∀ y ∈ U, ‖logSymbol ν y‖ ^ 2 ≤ Real.exp (-(varLog ν / 2 / d) * ∑ i, y i ^ 2))
    {L : ℝ} (hL : 0 < L) (ht : ∀ y ∈ U, ‖logSymbol ν y - 1‖ ≤ L * ‖y‖)
    (a : (Fin d → ℝ) → ℝ) (hma : Measurable a) (hca : ContinuousAt a 0)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ y ∈ U, ‖a y‖ ≤ B)
    (k m : ℕ) (i j : Fin (k+1)) :
    Tendsto (fun D : ℕ => (√D)^d * ∫ y in U,
      a y * phaseProduct m i j (symbolRoot ν D y) * (‖logSymbol ν y‖ ^ 2)^D) atTop
      (𝓝 (a 0 * (√Real.pi ^ d / √(covMatrix d ν).det) * hermiteGram ν k m i j)) := by
  let n := j.val+i.val+2*m
  let b := ‖growthFactor ν / (1 - growthFactor ν)‖ * L
  rw [← mean_gram hν hne hc]
  refine symbol_integral hν hne hm hu hl (fun D y => a y * phaseProduct m i j (symbolRoot ν D y))
    ?_ (show 0 ≤ B * b^n by unfold b; positivity) n ?_ _ ?_
  · intro D
    apply hma.mul
    have hf := logSymbol_continuous hν d
    unfold phaseProduct symbolRoot
    fun_prop
  · intro D hD x hx
    rw [norm_mul,mul_assoc,← mul_pow]
    exact mul_le_mul (hb _ hx) (phaseProduct_bound m i j (symbolRoot_bound hD (ht _ hx)))
      (norm_nonneg _) hB
  · intro x
    have hp : Continuous (phaseProduct m i j) := by unfold phaseProduct; fun_prop
    exact (hca.tendsto.comp (scale_vector_limit x)).mul
      ((hp.tendsto _).comp (symbolRoot_limit hν ha hne x))


end SpectralPhaseTransitionGeneralizedHermiteLaw
