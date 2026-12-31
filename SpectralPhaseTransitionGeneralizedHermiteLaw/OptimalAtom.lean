/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.MinimumLimit
public import SpectralPhaseTransitionGeneralizedHermiteLaw.CircleMinimum

/-!
# Optimal mixtures for a deterministic cut in every positive dimension
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- **Theorem 3(3), saturation at `k = d - 1`.** For `ν = δ_a` with `0 < a < 1` and `H = 1`,
`V_{D,k}(1) ∼ d^{d/2} c_{d,k} (4πD)^{-(d-1)/2} 2^D`, where `c_{d,k}` is the minimum of the limit form,
attained by exactly one polynomial, to which the depth-`D` minimizers converge. Moreover
`c_{d,0} = P_{d-1}(3)`. For every `k ≥ d - 1` one has `c_{d,k} = 2^{d-1}`, attained by `(2 - z)^{d-1}`. For
`d ≥ 2` this is less than `P_{d-1}(3)`, and for `d = 1` the two are equal. -/
theorem pure_atom_saturation (d : ℕ) [NeZero d] (a : ℝ) (ha : a ∈ Set.Ioo 0 1) :
    (∀ k : ℕ,
      0 < mixMin (atomForm d) 1 k ∧
      ((fun D : ℕ => depthVar d (Measure.dirac a) D k 1) ~[atTop] fun D : ℕ =>
        (d : ℝ) ^ ((d : ℝ) / 2) * mixMin (atomForm d) 1 k /
          (4 * Real.pi * D) ^ (((d : ℝ) - 1) / 2) * 2 ^ D) ∧
      ∃ qs : ℝ[X], IsMixMinimizer (atomForm d) 1 k qs ∧ atomForm d qs = mixMin (atomForm d) 1 k ∧
        (∀ q, IsMixMinimizer (atomForm d) 1 k q → q = qs) ∧
        ∀ q : ℕ → ℝ[X], (∀ D, IsMixMinimizer (forestVar d (Measure.dirac a) D) 1 k (q D)) →
          ∀ j : ℕ, Tendsto (fun D => (q D).coeff j) atTop (𝓝 (qs.coeff j))) ∧
    mixMin (atomForm d) 1 0 = (legendrePoly (d - 1)).eval 3 ∧
    (∀ k : ℕ, d - 1 ≤ k →
      mixMin (atomForm d) 1 k = 2 ^ (d - 1) ∧ IsMixMinimizer (atomForm d) 1 k ((2 - X) ^ (d - 1))) ∧
    (2 ≤ d → (2 : ℝ) ^ (d - 1) < (legendrePoly (d - 1)).eval 3) ∧
    (d = 1 → (2 : ℝ) ^ (d - 1) = (legendrePoly (d - 1)).eval 3) := by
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
  refine ⟨fun k => ?_,atom_constants d⟩
  have hν : (Measure.dirac a) (Set.Ioo 0 1) = 1 := by simp [Measure.dirac_apply' _ measurableSet_Ioo,ha]
  obtain ⟨hpos,ht,hmin⟩ := forest_minimum_limit d (Measure.dirac a) hν 1 (by simp) k
    (atomForm d) F hi (fun p => by rw [one_mul,he])
    (fun D : ℕ => 2 ^ D * (D:ℝ)^(-((d:ℝ)-1)/2)) (fun _ => by positivity)
    (pure_atom_variance_law d a ha).2
  exact ⟨hpos,atom_equivalent d hpos ht,by simpa only [one_mul] using hmin⟩

end SpectralPhaseTransitionGeneralizedHermiteLaw
