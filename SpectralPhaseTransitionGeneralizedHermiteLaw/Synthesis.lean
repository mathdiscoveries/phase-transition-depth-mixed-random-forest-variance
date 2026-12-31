/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.GapLaws
public import SpectralPhaseTransitionGeneralizedHermiteLaw.ForestGrowth
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Supercritical
public import SpectralPhaseTransitionGeneralizedHermiteLaw.OptimalAtom
public import SpectralPhaseTransitionGeneralizedHermiteLaw.PlainAtom

/-!
# Spectral phase transition and optimal depth mixing
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat



/-- **Spectral phase transition and generalized Hermite law for depth-mixed random forests.** Let
`d ≥ 1`, `k ≥ 0`, let `ν` be a split law and `H` a real polynomial with `H(1) = 1`.
1. `r(U_0[ν]) = max(A, r_s)`.
2. If `∫ f dv > 0` and `r_s < A`, the stationary law has a density in `L²(0,1)`, and `V_{D,k}(H)` follows
   the generalized Hermite law. Here `m ≥ 0` is the multiplicity of `A` as a root of `H`. Compared with the
   plain forest, `V_{D,0}(1)`, the variance falls by a factor of order `(C/D)^{k+m}`. Compared with
   `V_{D,0}(H)`, for the same `H` without extra depths, the gain is of order `(C/D)^k`.
3. This reaches strictly past the singular-mass barrier: some split law satisfies the hypotheses of 2 and
   `A < √2 ν_s((0,1))`.
4. If `ν = ε δ_a + (1-ε) g dv`, where `0 < a < 1`, `0 < ε < 1` and `g` is a probability density in
   `L^p(0,1)` for some `p > 1`, and if `√2 ε > A`, then `V_{D,k}(H) / ((2ε²)^D D^{-(d-1)/2})` tends to a
   positive constant for every `k`.
5. If `ν = δ_a` with `0 < a < 1` and `H = 1`, then `V_{D,k}(1) / (2^D D^{-(d-1)/2})` tends to
   `d^{d/2} (4π)^{-(d-1)/2} c_{d,k}`, and `c_{d,k} = 2^{d-1}` as soon as `k ≥ d - 1`. -/
theorem forest_optimal_depth_mixing_variance_synthesis (d k : ℕ) [NeZero d] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : ν (Set.Ioo 0 1) = 1) (H : ℝ[X]) (hH : H.eval 1 = 1) :
    spectralRadius ℂ (transferOp 0 ν) =
        max (ENNReal.ofReal (growthFactor ν)) (singularRadius ν) ∧
    (0 < acMass ν → singularRadius ν < ENNReal.ofReal (growthFactor ν) →
      stationaryLaw ν = unitMeasure.withDensity (fun x => ENNReal.ofReal (statDensity ν x)) ∧
      MemLp (statDensity ν) 2 unitMeasure ∧
      (fun D : ℕ => depthVar d ν D k H) ~[atTop] fun D : ℕ =>
        (32 * densitySq ν / 9) ^ d * leadValue (growthFactor ν) H ^ 2 * growthFactor ν ^ (2 * D) *
          (hermiteConst k (H.rootMultiplicity (growthFactor ν)) *
            (gapConst ν / D) ^ (k + H.rootMultiplicity (growthFactor ν))) *
          (1 / ((4 * Real.pi * D) ^ ((d : ℝ) / 2) * √(covMatrix d ν).det))) ∧
    (∃ (ν' : Measure ℝ) (_ : IsProbabilityMeasure ν'), ν' (Set.Ioo 0 1) = 1 ∧ 0 < acMass ν' ∧
      singularRadius ν' < ENNReal.ofReal (growthFactor ν') ∧
      growthFactor ν' < √2 * (ν'.singularPart volume (Set.Ioo 0 1)).toReal) ∧
    (∀ (a ε : ℝ) (g : ℝ → ℝ) (p : ℝ≥0∞), a ∈ Set.Ioo 0 1 → ε ∈ Set.Ioo 0 1 → IsUnitDensity g →
      1 < p → MemLp g p unitMeasure → ν = mixLaw ε (Measure.dirac a) g → growthFactor ν < √2 * ε →
      0 < dimConst d * mixMin (superForm d a ε g) H k ∧
      Tendsto (fun D : ℕ =>
          depthVar d ν D k H / ((2 * ε ^ 2) ^ D * (D : ℝ) ^ (-((d : ℝ) - 1) / 2))) atTop
        (𝓝 (dimConst d * mixMin (superForm d a ε g) H k))) ∧
    ∀ a : ℝ, a ∈ Set.Ioo 0 1 → ν = Measure.dirac a → H = 1 →
      Tendsto (fun D : ℕ =>
          depthVar d ν D k 1 / (2 ^ D * (D : ℝ) ^ (-((d : ℝ) - 1) / 2))) atTop
        (𝓝 (dimConst d * mixMin (atomForm d) 1 k)) ∧
      (d - 1 ≤ k → mixMin (atomForm d) 1 k = 2 ^ (d - 1)) := by
  refine ⟨(spectral_radius_identity ν hν).1,?_,?_,?_,?_⟩
  · intro hf hs
    obtain ⟨_,he,hl,_⟩ := gap_stationary_density ν hν hf hs
    exact ⟨he,hl,(gap_variance_law d ν hν hf hs k _ H hH rfl).2⟩
  · obtain ⟨μ,hμ,_,hm,hf,hr,hl,_,hu,he⟩ := explicit_law_beyond_singular_mass
    exact ⟨μ,hμ,hm,hf,hr.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (lt_of_le_of_lt (by positivity) hl)).mpr hl),hu.trans_eq he.symm⟩
  · intro a ε g p ha hε hg hp hgp he hs
    have ht := supercritical_collapse d a ε g p ν ha hε hg hp hgp he hs k H hH
    exact ⟨mul_pos (dimConst_pos d) ht.1,ht.2.1⟩
  intro a ha he _
  subst ν
  refine ⟨?_,fun hk => ((pure_atom_saturation d a ha).2.2.1 k hk).1⟩
  let F := circleMapLp √2 (continuous_circleDensity d)
  have he (p : ℝ[X]) : atomForm d p = ‖F p‖^2 :=
    circleForm_norm _ _ (fun x => inv_nonneg.mpr (pow_pos (atom_denom_pos x) _).le) p
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    by_contra hn
    have h := atomForm_pos d hn
    rw [he,hp,norm_zero] at h
    norm_num at h
  obtain ⟨_,ht,_⟩ := forest_minimum_limit d (Measure.dirac a) hν 1 (by simp) k
    (atomForm d) F hi (fun p => by rw [one_mul,he])
    (fun D : ℕ => 2 ^ D * (D:ℝ)^(-((d:ℝ)-1)/2)) (fun _ => by positivity)
    (pure_atom_variance_law d a ha).2
  exact ht

end SpectralPhaseTransitionGeneralizedHermiteLaw
