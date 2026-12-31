/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.OppositeBlock
public import SpectralPhaseTransitionGeneralizedHermiteLaw.AxisEstimate
public import SpectralPhaseTransitionGeneralizedHermiteLaw.GapLimit
public import SpectralPhaseTransitionGeneralizedHermiteLaw.GapRatios
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Mirrored
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Unscale

/-!
# The generalized Hermite variance, optimal mixtures and mirrored laws
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- Combine the frequency bounds with the rescaled normal equations before expanding the constants. -/
theorem gap_equivalent (d : ℕ) [NeZero d] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1) = 1) (hf : 0 < acMass ν)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν))
    (k m : ℕ) (H : ℝ[X]) (hH : H.eval 1 = 1) (hm : H.rootMultiplicity (growthFactor ν) = m) :
    (fun D => depthVar d ν D k H) ~[atTop] fun D =>
      gapAmplitude d ν k m H * gapScale d ν (k + m) D := by
  obtain ⟨hA,hc,_⟩ := gap_constants d hν hf hs
  exact equivalent_of_gram hν hA hc hH (gram_of_exterior hν hf hs
    (exterior_bound (ae_unit_of_prob hν) hf hs) d k m H hH hm)

/-- **Theorem 1(2)(a), the generalized Hermite variance law.** Assume `∫ f dv > 0` and `r_s < A`, and let
`m` be the multiplicity of `A` as a root of `H`, where `H(1) = 1`. Then
`H = ((z-A)/(1-A))^m H̃` with `H̃(A) = (1-A)^m H^{(m)}(A)/m! ≠ 0`, and as `D → ∞`
`V_{D,k}(H) ∼ (32‖ρ‖²/9)^d H̃(A)² A^{2D} γ_{k,m} (C/D)^{k+m} / ((4πD)^{d/2} √det Σ)`. -/
theorem gap_variance_law (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1) = 1) (hf : 0 < acMass ν)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν))
    (k m : ℕ) (H : ℝ[X]) (hH : H.eval 1 = 1) (hm : H.rootMultiplicity (growthFactor ν) = m) :
    (∃ Ht : ℝ[X], H = rootFactor (growthFactor ν) ^ m * Ht ∧
      Ht.eval (growthFactor ν) = leadValue (growthFactor ν) H ∧
      leadValue (growthFactor ν) H ≠ 0) ∧
    (fun D : ℕ => depthVar d ν D k H) ~[atTop] fun D : ℕ =>
      (32 * densitySq ν / 9) ^ d * leadValue (growthFactor ν) H ^ 2 * growthFactor ν ^ (2 * D) *
        (hermiteConst k m * (gapConst ν / D) ^ (k + m)) *
        (1 / ((4 * Real.pi * D) ^ ((d : ℝ) / 2) * √(covMatrix d ν).det)) := by
  have hA := (gap_constants d hν hf hs).1
  refine ⟨leadValue_factorization hA hH hm,?_⟩
  apply (gap_equivalent d hν hf hs k m H hH hm).congr_right
  filter_upwards [eventually_gt_atTop 0] with D hD
  exact gapScale_formula k m H hD

/-- **Theorem 1(2)(b), limit of the optimal polynomials.** Let `q_D` be the minimizer at depth `D`. For
`D ≥ 1` it has exactly one expansion `q_D = D^{-k/2} ∑_{j ≤ k} a_{D,j} (√D (z-A)/(1-A))^j`; its
coefficients satisfy `a_{D,j} → a_{∞,j}` for every `j ≤ k`; and `q_D → ((z-A)/(1-A))^k`
coefficientwise. -/
theorem gap_optimal_polynomial_limit (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1) = 1) (hf : 0 < acMass ν)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν))
    (k m : ℕ) (H : ℝ[X]) (hH : H.eval 1 = 1) (hm : H.rootMultiplicity (growthFactor ν) = m)
    (q : ℕ → ℝ[X]) (hq : ∀ D, IsMixMinimizer (forestVar d ν D) H k (q D)) :
    (∀ D : ℕ, 1 ≤ D → ∃! a : Fin (k + 1) → ℝ,
      q D = C ((D : ℝ) ^ (-(k : ℝ) / 2)) *
        ∑ j : Fin (k + 1), C (a j) * (C √D * rootFactor (growthFactor ν)) ^ (j : ℕ)) ∧
    (∀ a : ℕ → Fin (k + 1) → ℝ,
      (∀ D : ℕ, 1 ≤ D → q D = C ((D : ℝ) ^ (-(k : ℝ) / 2)) *
        ∑ j : Fin (k + 1), C (a D j) * (C √D * rootFactor (growthFactor ν)) ^ (j : ℕ)) →
      ∀ j : Fin (k + 1), Tendsto (fun D => a D j) atTop (𝓝 (limitCoeff ν k m j))) ∧
    ∀ j : ℕ, Tendsto (fun D => (q D).coeff j) atTop
      (𝓝 ((rootFactor (growthFactor ν) ^ k).coeff j)) := by
  obtain ⟨hA,hc,_⟩ := gap_constants d hν hf hs
  have hG := gram_of_exterior hν hf hs (exterior_bound (ae_unit_of_prob hν) hf hs)
    d k m H hH hm
  refine ⟨fun D hD => root_expansion hA hD (hq D).1.1,
    fun a he => (scaled_of_gram hν hA hc hH hG q hq a he).2,?_⟩
  obtain ⟨a,he⟩ := choose_expansion hA q hq
  exact unscale_limit ν k m q a he (scaled_of_gram hν hA hc hH hG q hq a he).2

/-- **Theorem 1(2)(c), depth-independent weights.** Among the admissible polynomials `q` that do not
depend on `D`, only `q = ((z-A)/(1-A))^k` reaches the order `A^{2D} D^{-d/2-k-m}`. Its variance divided by
`V_{D,k}(H)` tends to `(2k+2m-1)!!/γ_{k,m}`, where `(-1)!! = 1`. -/
theorem gap_fixed_weights (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1) = 1) (hf : 0 < acMass ν)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν))
    (k m : ℕ) (H : ℝ[X]) (hH : H.eval 1 = 1) (hm : H.rootMultiplicity (growthFactor ν) = m) :
    (∀ q ∈ admissible k,
      ((fun D : ℕ => forestVar d ν D (H * q)) =O[atTop] fun D : ℕ =>
          growthFactor ν ^ (2 * D) * (D : ℝ) ^ (-(d : ℝ) / 2 - k - m)) ↔
        q = rootFactor (growthFactor ν) ^ k) ∧
    rootFactor (growthFactor ν) ^ k ∈ admissible k ∧
    Tendsto (fun D : ℕ =>
        forestVar d ν D (H * rootFactor (growthFactor ν) ^ k) / depthVar d ν D k H) atTop
      (𝓝 (((2 * k + 2 * m - 1)‼ : ℝ) / hermiteConst k m)) := by
  obtain ⟨hA,hc,hb⟩ := gap_constants d hν hf hs
  exact fixed_of_equivalents hA hc hb k m H hH hm (gap_equivalent d hν hf hs k m H hH hm)
    (fun P hP s h => gap_equivalent d hν hf hs 0 s P hP h)

/-- **The gain in the gap phase.** Under the hypotheses of Theorem 1(2),
`V_{D,k}(H) / V_{D,0}(H) ∼ (γ_{k,m}/γ_{0,m}) (C/D)^k`, and `V_{D,k}(H) / V_{D,0}(1)` has the exact order
`D^{-(k+m)}`. -/
theorem gap_mixing_gain (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1) = 1) (hf : 0 < acMass ν)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν))
    (k m : ℕ) (H : ℝ[X]) (hH : H.eval 1 = 1) (hm : H.rootMultiplicity (growthFactor ν) = m) :
    ((fun D : ℕ => depthVar d ν D k H / depthVar d ν D 0 H) ~[atTop] fun D : ℕ =>
      hermiteConst k m / hermiteConst 0 m * (gapConst ν / D) ^ k) ∧
    (fun D : ℕ => depthVar d ν D k H / depthVar d ν D 0 1) =Θ[atTop] fun D : ℕ =>
      (D : ℝ) ^ (-((k : ℝ) + m)) := by
  obtain ⟨hA,hc,hb⟩ := gap_constants d hν hf hs
  exact gain_of_equivalents hA hc hb k m H hH (gap_equivalent d hν hf hs k m H hH hm)
    (gap_equivalent d hν hf hs 0 m H hH hm)
    (gap_equivalent d hν hf hs 0 0 1 (by simp) (rootMultiplicity_eq_zero (by simp)))

/-- **Theorem 1(3), beyond the singular mass.** For `0 < a ≤ 1/3` the operator `U_0` of the symmetric
two-atom law has norm at most `√((5+2√2)/4) < √2`. If `g` is a probability density, `0 < ε < 1` and
`ε √((5+2√2)/4) < A` for `ν = (ε/2)(δ_a + δ_{1-a}) + (1-ε) g dv`, then `ν` satisfies all hypotheses of
Theorem 1(2), so all its conclusions hold for `ν`; the variance law is repeated here. -/
theorem beyond_singular_mass (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 3) :
    ‖transferOp 0 (mirrorLaw a)‖ ≤ √((5 + 2 * √2) / 4) ∧ √((5 + 2 * √2) / 4) < √2 ∧
    ∀ (g : ℝ → ℝ) (ε : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν], IsUnitDensity g → 0 < ε → ε < 1 →
      ν = mixLaw ε (mirrorLaw a) g → ε * √((5 + 2 * √2) / 4) < growthFactor ν →
      ν (Set.Ioo 0 1) = 1 ∧ 0 < acMass ν ∧ singularRadius ν < ENNReal.ofReal (growthFactor ν) ∧
      ∀ (d : ℕ) [NeZero d] (k : ℕ) (H : ℝ[X]), H.eval 1 = 1 →
        (fun D : ℕ => depthVar d ν D k H) ~[atTop] fun D : ℕ =>
          (32 * densitySq ν / 9) ^ d * leadValue (growthFactor ν) H ^ 2 *
            growthFactor ν ^ (2 * D) *
            (hermiteConst k (H.rootMultiplicity (growthFactor ν)) *
              (gapConst ν / D) ^ (k + H.rootMultiplicity (growthFactor ν))) *
            (1 / ((4 * Real.pi * D) ^ ((d : ℝ) / 2) * √(covMatrix d ν).det)) := by
  refine ⟨mirror_norm_le ha ha',mirror_strict,?_⟩
  intro g ε ν _ hg hε hε' he h
  subst ν
  obtain ⟨hν,hf⟩ := mirror_mix_support (a:=a) (ε:=ε) ⟨ha,by linarith⟩ ⟨hε,hε'⟩ hg
  have hs := mirror_gap ha ha' ⟨hε,hε'⟩ hg h
  exact ⟨hν,hf,hs,fun d _ k H hH => (gap_variance_law d _ hν hf hs k _ H hH rfl).2⟩

end SpectralPhaseTransitionGeneralizedHermiteLaw
