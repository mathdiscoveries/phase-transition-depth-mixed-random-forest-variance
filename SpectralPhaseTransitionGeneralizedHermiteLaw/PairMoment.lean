/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.ShiftPair
public import SpectralPhaseTransitionGeneralizedHermiteLaw.ProjectedPair

/-!
# Local Fourier moments before polynomial shifts
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


open scoped ComplexConjugate
local notation "E" => Lp ℂ 2 unitMeasure
local notation "π" => Real.pi

variable {d : ℕ} [NeZero d] {ν : Measure ℝ} [IsProbabilityMeasure ν] {v : ℝ → E}

/-- Real part of the normalized overlap from the principal spatial projection,
integrated over a closed frequency ball. -/
noncomputable def pairMoment (d : ℕ) [NeZero d] (ν : Measure ℝ) (v : ℝ → E)
    (δ : ℝ) (D F : ℕ) : ℝ :=
  (∫ y in Metric.closedBall (0 : Fin d → ℝ) δ, projectionWeight ν v 1 y *
    (conj (logSymbol ν y)^D * logSymbol ν y^F).re) / (2 * π)^d

theorem projectedPair_sum (hν : ∀ᵐ x ∂ν, x ∈ Set.Ioo (0:ℝ) 1) (hv : Continuous v)
    (d : ℕ) [NeZero d] (δ : ℝ) (H P : ℝ[X]) (m i j D : ℕ)
    (hh : H = rootFactor (growthFactor ν) ^ m * P) :
    let Q := H * rootFactor (growthFactor ν)^i
    let S := H * rootFactor (growthFactor ν)^j
    projectedPair d ν v δ P m i j D =
      ∑ a ∈ Q.support, ∑ b ∈ S.support, Q.coeff a * (S.coeff b *
        (growthFactor ν^a * growthFactor ν^b * pairMoment d ν v δ (D+a) (D+b))) := by
  intro Q S
  let U := Metric.closedBall (0 : Fin d → ℝ) δ
  let f := fun (a b : ℕ) (y : Fin d → ℝ) => Q.coeff a * (S.coeff b *
    (growthFactor ν^a * growthFactor ν^b * (projectionWeight ν v 1 y *
      (conj (logSymbol ν y)^(D+a) * logSymbol ν y^(D+b)).re)))
  have hc := logSymbol_continuous hν d
  have hw := projectionWeight_continuous hν hv 1 d
  have hi (a b) : IntegrableOn (f a b) U := by
    have ht : Continuous (f a b) := by unfold f; fun_prop
    exact ht.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  symm
  calc
    _ = (∫ y in U, ∑ a ∈ Q.support, ∑ b ∈ S.support, f a b y) / (2*π)^d := by
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      rw [integral_finsetSum _ fun b _ => hi a b,Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [f,U,pairMoment,integral_const_mul,mul_div_assoc]
    _ = _ := by
      rw [projectedPair]
      congr 1
      apply setIntegral_congr_fun measurableSet_closedBall
      intro y _
      dsimp only [f]
      rw [shift_pair_sum]
      unfold Q S
      rw [root_pair_eval _ _ _ _ _ H P hh]
      simp only [projectionWeight,map_one,norm_one,one_pow,mul_one,mul_assoc]


end SpectralPhaseTransitionGeneralizedHermiteLaw
