/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.GapNormal
public import SpectralPhaseTransitionGeneralizedHermiteLaw.GramParity
public import SpectralPhaseTransitionGeneralizedHermiteLaw.SymbolRoot

/-!
# Removing depth-dependent factors from the Gram entries
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


open scoped ComplexConjugate

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {d : ℕ} [NeZero d]

/-- Fixed polynomial shifts of the forest kernels, normalized by the growth rate. -/
noncomputable def rootPair (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : ℝ[X]) (i j D : ℕ) : ℝ :=
  inner ℝ (kernelMap d ν D (H * rootFactor (growthFactor ν)^i))
    (kernelMap d ν D (H * rootFactor (growthFactor ν)^j)) / growthFactor ν^(2*D)

theorem scaledRoot_mul (ν : Measure ℝ) (k D i : ℕ) (H : ℝ[X]) :
    H * scaledRoot ν k D i = ((D:ℝ)^(-(k:ℝ)/2) * (√D)^i) •
      (H * rootFactor (growthFactor ν)^i) := by
  rw [scaledRoot,smul_eq_C_mul,mul_pow,map_mul,map_pow]
  ring

theorem rescale_depth {D : ℕ} (hD : 0 < D) (d k m : ℕ) :
    ((D:ℝ)^(-(k:ℝ)/2))^2 / (D:ℝ)^(-(d:ℝ)/2 - ((k+m:ℕ):ℝ)) =
      (√D)^(d+m+m) := by
  have hp : 0 < (D:ℝ) := by exact_mod_cast hD
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_sub hp]
  congr 1
  push_cast
  ring

theorem depthGram_entry (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (k m : ℕ) (H : ℝ[X]) {D : ℕ} (hD : 0 < D) (i j : Fin (k+1)) :
    depthGram d ν k m H D i j =
      (√D)^(d+m+m+i.val+j.val) * rootPair d ν H i j D /
        (gapBase d ν * leadValue (growthFactor ν) H ^ 2) := by
  rw [depthGram,Matrix.of_apply,scaledRoot_mul,scaledRoot_mul,map_smul,map_smul,
    real_inner_smul_left,real_inner_smul_right,gapDenom,gapScale,rootPair,
    pow_add,pow_add,← rescale_depth hD d k m]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem phaseProduct_scale (m i j : ℕ) (s : ℝ) (z : ℂ) :
    phaseProduct m i j (s • z) = s^(m+m+i+j) * phaseProduct m i j z := by
  have he : conj ((s • z)^(m+i)) * (s • z)^(m+j) =
      (↑(s^(m+m+i+j)) : ℂ) * (conj (z^(m+i)) * z^(m+j)) := by
    simp only [Complex.real_smul,mul_pow,map_mul,Complex.conj_ofReal,map_pow,
      Complex.ofReal_mul,Complex.ofReal_pow,pow_add]
    ring
  rw [phaseProduct,he,Complex.re_ofReal_mul,phaseProduct]


end SpectralPhaseTransitionGeneralizedHermiteLaw
