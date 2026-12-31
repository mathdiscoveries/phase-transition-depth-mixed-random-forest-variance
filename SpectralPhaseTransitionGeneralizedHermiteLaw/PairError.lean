/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.PairMoment
public import SpectralPhaseTransitionGeneralizedHermiteLaw.ProfileError

/-!
# Propagation of two-depth error estimates to the Gram matrix
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


local notation "E" => Lp ℂ 2 unitMeasure

variable {d : ℕ} [NeZero d] {ν : Measure ℝ} [IsProbabilityMeasure ν] {v : ℝ → E}

theorem shifted_pair_error (hν : ∀ᵐ x ∂ν, x ∈ Set.Ioo (0:ℝ) 1) (hv : Continuous v)
    (hA : 1 < growthFactor ν) {δ q K : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (h : ∀ D F : ℕ, ‖hsInner (forestOp d ν D) (forestOp d ν F) /
      (growthFactor ν^D * growthFactor ν^F) - pairMoment d ν v δ D F‖ ≤ K * (q^D + q^F))
    (H P : ℝ[X]) (m i j r : ℕ) (hh : H = rootFactor (growthFactor ν)^m * P) :
    Tendsto (fun D : ℕ => (√D)^r *
      (rootPair d ν H i j D - projectedPair d ν v δ P m i j D)) atTop (𝓝 0) := by
  let Q := H * rootFactor (growthFactor ν)^i
  let S := H * rootFactor (growthFactor ν)^j
  let x := fun D F => hsInner (forestOp d ν D) (forestOp d ν F) /
    (growthFactor ν^D * growthFactor ν^F) - pairMoment d ν v δ D F
  let c := fun a b => Q.coeff a * S.coeff b * (growthFactor ν^a * growthFactor ν^b)
  have ht (a b) : Tendsto (fun D : ℕ => c a b * ((√D)^r * x (D+a) (D+b))) atTop (𝓝 0) := by
    have ht := negligible_geometric (x:=fun D => ↑(x (D+a) (D+b))) (K:=K) hq r a b
      (fun D => by rw [Complex.norm_real]; exact h _ _)
    have hw := (Complex.continuous_re.continuousAt.tendsto.comp ht).const_mul (c a b)
    simpa only [Function.comp_def,← Complex.ofReal_pow,← Complex.ofReal_mul,
      Complex.ofReal_re,Complex.zero_re,mul_zero] using hw
  have hz := tendsto_finsetSum Q.support fun a _ =>
    tendsto_finsetSum S.support fun b _ => ht a b
  simp only [Finset.sum_const_zero] at hz
  refine hz.congr' ?_
  filter_upwards with D
  simp only [rootPair]
  rw [kernel_pair_sum hν,projectedPair_sum hν hv d δ H P m i j D hh]
  dsimp only [Q,S]
  simp only [Finset.sum_div,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hn : 0 < growthFactor ν := by linarith
  simp only [x,c,Q,S,pow_add,two_mul]
  field_simp

/-- A uniform geometric estimate for the unshifted forest overlaps suffices
for the limit of all the scaled entries. -/
theorem gram_of_moments (hν : ν (Set.Ioo 0 1) = 1) (hf : 0 < acMass ν)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν))
    (hv : Continuous v) (he : v =ᶠ[𝓝 0] localVector ν)
    (herr : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ q K : ℝ, q ∈ Set.Ioo (0:ℝ) 1 ∧
      ∀ D F : ℕ, ‖hsInner (forestOp d ν D) (forestOp d ν F) /
        (growthFactor ν^D * growthFactor ν^F) - pairMoment d ν v δ D F‖ ≤ K * (q^D + q^F))
    (k m : ℕ) (H : ℝ[X]) (hH : H.eval 1 = 1) (hm : H.rootMultiplicity (growthFactor ν) = m) :
    Tendsto (depthGram d ν k m H) atTop (𝓝 (hermiteGram ν k m)) := by
  have hA := (gap_constants d hν hf hs).1
  obtain ⟨P,hh,hp,hn⟩ := leadValue_factorization hA hH hm
  apply gram_of_pair_error hν hf hs hv he k m H P hp hn
  filter_upwards [herr] with δ h
  obtain ⟨q,K,hq,hK⟩ := h
  exact fun i j => shifted_pair_error (ae_unit_of_prob hν) hv hA hq hK H P m i j _ hh


end SpectralPhaseTransitionGeneralizedHermiteLaw
