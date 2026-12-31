/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.ProfileError
public import SpectralPhaseTransitionGeneralizedHermiteLaw.ProfileLaplace
public import SpectralPhaseTransitionGeneralizedHermiteLaw.ProfileMinimum

/-!
# Supercritical variance limits and collapse of the optimal gain
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat



/-- **Theorem 2(2), the supercritical variance law.** In every dimension `d ≥ 1` and for every real
polynomial `P`, `‖P(S) T_D‖²_HS / ((2ε²)^D D^{-(d-1)/2})` tends to
`d^{d/2} (4π)^{-(d-1)/2} ∫ |P(√2 ε e^{iθ})|² ‖Φ_∞(e^{iθ})‖^{2d} dθ/2π`. -/
theorem supercritical_variance_law (d : ℕ) [NeZero d] (a ε : ℝ) (g : ℝ → ℝ) (p : ℝ≥0∞)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (ha : a ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1)
    (hg : IsUnitDensity g) (hp : 1 < p) (hgp : MemLp g p unitMeasure)
    (hν : ν = mixLaw ε (Measure.dirac a) g) (hsup : growthFactor ν < √2 * ε) (P : ℝ[X]) :
    Tendsto (fun D : ℕ =>
        forestVar d ν D P / ((2 * ε ^ 2) ^ D * (D : ℝ) ^ (-((d : ℝ) - 1) / 2))) atTop
      (𝓝 (dimConst d * superForm d a ε g P)) := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r =>
    obtain ⟨_,_,_,hc,_⟩ := supercritical_scattering a ε g p ν ha hε hg hp hgp hν hsup
    obtain ⟨q,hq,K,h⟩ := profile_overlap r ha hε hg hp hgp hν hsup
    have he := profile_polynomial_error (r:=r) (ν:=ν) hc (hν.symm ▸ mixed_atom_ae ha ε g)
      (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hε.1) hq h P
    have ht := he.add (profile_laplace r hc (√2*ε) P)
    rw [zero_add] at ht
    refine ht.congr' (Eventually.of_forall fun D => ?_)
    dsimp only
    rw [← mul_add,sub_add_cancel,mul_pow (√2:ℝ) ε,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      Nat.cast_add,Nat.cast_one,add_sub_cancel_right,neg_div,Real.rpow_neg (by positivity),
      sqrt_pow_half _ (by positivity)]
    simp only [div_eq_mul_inv,mul_inv,inv_inv]
    ring

/-- **Theorem 2(3), collapse of the gain.** In the supercritical regime `V_{D,k}(H)`, divided by
`(2ε²)^D D^{-(d-1)/2}`, tends to `d^{d/2} (4π)^{-(d-1)/2} c^sup_{d,k}(H) > 0`. The minimum `c^sup` is
attained by exactly one polynomial, to which the depth-`D` minimizers converge coefficientwise. Hence
`V_{D,k}(H) / V_{D,0}(H)` tends to a positive constant: no power of `D` is gained. -/
theorem supercritical_collapse (d : ℕ) [NeZero d] (a ε : ℝ) (g : ℝ → ℝ) (p : ℝ≥0∞)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (ha : a ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1)
    (hg : IsUnitDensity g) (hp : 1 < p) (hgp : MemLp g p unitMeasure)
    (hν : ν = mixLaw ε (Measure.dirac a) g) (hsup : growthFactor ν < √2 * ε)
    (k : ℕ) (H : ℝ[X]) (hH : H.eval 1 = 1) :
    0 < mixMin (superForm d a ε g) H k ∧
    Tendsto (fun D : ℕ =>
        depthVar d ν D k H / ((2 * ε ^ 2) ^ D * (D : ℝ) ^ (-((d : ℝ) - 1) / 2))) atTop
      (𝓝 (dimConst d * mixMin (superForm d a ε g) H k)) ∧
    (∃ qs : ℝ[X], IsMixMinimizer (superForm d a ε g) H k qs ∧
      superForm d a ε g (H * qs) = mixMin (superForm d a ε g) H k ∧
      (∀ q, IsMixMinimizer (superForm d a ε g) H k q → q = qs) ∧
      ∀ q : ℕ → ℝ[X], (∀ D, IsMixMinimizer (forestVar d ν D) H k (q D)) →
        ∀ j : ℕ, Tendsto (fun D => (q D).coeff j) atTop (𝓝 (qs.coeff j))) ∧
    Tendsto (fun D : ℕ => depthVar d ν D k H / depthVar d ν D 0 H) atTop
      (𝓝 (mixMin (superForm d a ε g) H k / mixMin (superForm d a ε g) H 0)) ∧
    mixMin (superForm d a ε g) H k / mixMin (superForm d a ε g) H 0 ∈ Set.Ioc 0 1 := by
  exact collapse_of_variance d a ε g p ν ha hε hg hp hgp hν hsup
    (supercritical_variance_law d a ε g p ν ha hε hg hp hgp hν hsup) k H hH

end SpectralPhaseTransitionGeneralizedHermiteLaw
