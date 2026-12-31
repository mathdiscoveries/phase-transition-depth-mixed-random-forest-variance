/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.PairMoment
public import SpectralPhaseTransitionGeneralizedHermiteLaw.ProfileMean
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Products of the principal one-axis Fourier moments
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


open scoped ComplexConjugate
local notation "E" => Lp ℂ 2 unitMeasure
local notation "π" => Real.pi

variable {d : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {v : ℝ → E}

noncomputable section

/-- Principal term in the normalized one-coordinate Fourier overlap. -/
def axisMoment (ν : Measure ℝ) (v : ℝ → E) (m n : ℕ) (t : ℝ) : ℂ :=
  ((Complex.ofReal (‖∫ x, seedFrequency t x ∂unitMeasure‖^2 * ‖v t‖^2 / (2*π)) : ℂ) *
    conj (charFun (logLengthLaw ν) t)^m) * charFun (logLengthLaw ν) t^n

/-- Integrand before averaging over the random coordinate counts. -/
def gapJoint (ν : Measure ℝ) (v : ℝ → E) (k l : Fin d → ℕ) (y : Fin d → ℝ) : ℂ :=
  ∏ i, axisMoment ν v (k i) (l i) (y i)

theorem gapJoint_left (k l : Fin d → ℕ) (i : Fin d) (y : Fin d → ℝ) :
    gapJoint ν v (bump k i) l y = gapJoint ν v k l y *
      conj (charFun (logLengthLaw ν) (y i)) := by
  simp only [gapJoint,axisMoment,Finset.prod_mul_distrib]
  rw [prod_bump (fun j => conj (charFun (logLengthLaw ν) (y j)))]
  ring

theorem gapJoint_right (k l : Fin d → ℕ) (i : Fin d) (y : Fin d → ℝ) :
    gapJoint ν v k (bump l i) y = gapJoint ν v k l y * charFun (logLengthLaw ν) (y i) := by
  simp only [gapJoint,axisMoment,Finset.prod_mul_distrib]
  rw [prod_bump (fun j => charFun (logLengthLaw ν) (y j))]
  ring

theorem gapJoint_continuous (hν : ∀ᵐ x ∂ν, x ∈ Set.Ioo (0:ℝ) 1) (hv : Continuous v)
    (k l : Fin d → ℕ) : Continuous (gapJoint ν v k l) := by
  have hc := (smooth_logLength hν 1).1.continuous
  have hw := seed_mass_continuous
  unfold gapJoint axisMoment
  exact continuous_finsetProd _ fun i _ =>
    ((Complex.continuous_ofReal.comp ((((hw.comp (continuous_apply i)).norm.pow 2).mul
      ((hv.comp (continuous_apply i)).norm.pow 2)).div_const _)).mul
      ((Complex.continuous_conj.comp (hc.comp (continuous_apply i))).pow _)).mul
        ((hc.comp (continuous_apply i)).pow _)

theorem gapJoint_integral [NeZero d] (δ : ℝ) (k l : Fin d → ℕ) :
    (∫ y in Metric.closedBall (0 : Fin d → ℝ) δ, gapJoint ν v k l y) =
      ∏ i, ∫ t in Metric.closedBall (0:ℝ) δ, axisMoment ν v (k i) (l i) t := by
  rw [closedBall_pi' _ δ,volume_pi,Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (μ := fun _ => volume.restrict (Metric.closedBall (0:ℝ) δ))
    (fun i => axisMoment ν v (k i) (l i))

/-- Normalized two-depth coefficient in one coordinate. -/
def axisOverlap (ν : Measure ℝ) (m n : ℕ) : ℂ :=
  ((growthFactor ν:ℂ)⁻¹^m * (growthFactor ν:ℂ)⁻¹^n) * (pairOverlap ν m n).toReal

theorem gapJoint_error [NeZero d] {t B : ℝ} (δ : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) (hB : 0 ≤ B)
    (h : ∀ m n, ‖axisOverlap ν m n‖ ≤ B ∧
      ‖axisOverlap ν m n - ∫ x in Metric.closedBall (0:ℝ) δ, axisMoment ν v m n x‖ ≤ B * (t^m + t^n))
    (k l : Fin d → ℕ) :
    ‖(∏ i, axisOverlap ν (k i) (l i)) -
        ∫ y in Metric.closedBall (0 : Fin d → ℝ) δ, gapJoint ν v k l y‖ ≤
      (3*B)^d * (loss t k + loss t l) := by
  rw [gapJoint_integral,loss,loss,← Finset.sum_add_distrib]
  have hu (i) : t^(k i)+t^(l i) ∈ Set.Icc (0:ℝ) 2 := by
    have ht' := ht.1
    refine ⟨by positivity, ?_⟩
    linarith [pow_le_one₀ ht'.le ht.2.le (n:=k i), pow_le_one₀ ht'.le ht.2.le (n:=l i)]
  simpa only [Finset.card_univ,Fintype.card_fin] using
    product_error hB hu (fun i => h (k i) (l i)) Finset.univ

end


end SpectralPhaseTransitionGeneralizedHermiteLaw
