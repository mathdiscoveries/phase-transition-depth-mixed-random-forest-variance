/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.LiftIterate
public import SpectralPhaseTransitionGeneralizedHermiteLaw.ForestGram
public import SpectralPhaseTransitionGeneralizedHermiteLaw.ForestZero

/-!
# Identification of the one-coordinate forest norm with the strip norm
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem axisMean_one (F : (Fin 1 → ℕ) → ℝ≥0∞) (n : ℕ) (k : Fin 1 → ℕ) :
    axisMean F n k = F (fun i => k i + n) := by
  induction n generalizing k with
  | zero => simp [axisMean]
  | succ n ih =>
    simp only [axisMean,Fin.sum_univ_one, Nat.cast_one, inv_one,mul_one,ih]
    congr 1
    ext i
    simp [bump,Subsingleton.elim i 0]
    omega

theorem forest_one_overlap {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (m n : ℕ) :
    inner ℂ (((stripOp ν)^m) gapSeed) (((stripOp ν)^n) gapSeed) =
      (hsInner (forestOp 1 ν m) (forestOp 1 ν n) : ℂ) := by
  obtain ⟨he,hf⟩ := strip_overlap hν m n
  have hg := forest_overlap (d:=1) hν m n
  simp only [axisMean_one,Fin.prod_univ_one,Pi.zero_apply,zero_add] at hg
  rw [← ofReal_norm,← hg] at hf
  exact he.trans (congrArg Complex.ofReal ((ENNReal.ofReal_eq_ofReal_iff
    (norm_nonneg _) (forest_overlap_nonneg hν m n)).mp hf))

theorem forest_one_norm {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    (hsNormSq (forestOp 1 ν n)).toReal = ‖((stripOp ν)^n) gapSeed‖ ^ 2 := by
  have hg := forest_gram (d:=1) hν n 1
  have hs : (1 : ℝ[X]).support = {0} := by ext i; simp [coeff_one]
  simp [forestVar,shiftComb_one,hs] at hg
  have he := forest_one_overlap hν n n
  rw [inner_self_eq_norm_sq_to_K] at he
  exact hg.trans (Complex.ofReal_injective (by simpa using he.symm))

end SpectralPhaseTransitionGeneralizedHermiteLaw
