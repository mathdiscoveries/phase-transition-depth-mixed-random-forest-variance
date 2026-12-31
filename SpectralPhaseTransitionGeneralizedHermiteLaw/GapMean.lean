/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.GapProduct

/-!
# Coordinate averaging of the principal Fourier terms
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


open scoped ComplexConjugate
local notation "E" => Lp ℂ 2 unitMeasure
local notation "π" => Real.pi
variable {r : ℕ} {v : ℝ → E} {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem logSymbol_mean {d : ℕ} [NeZero d] (y : Fin d → ℝ) :
    logSymbol ν y = (∑ i, charFun (logLengthLaw ν) (y i)) / (d:ℂ) := by
  rw [logSymbol,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,
    div_eq_mul_inv,mul_comm]

theorem gap_mean (hν : ∀ᵐ x ∂ν, x ∈ Set.Ioo (0:ℝ) 1) (hv : Continuous v)
    (δ : ℝ) {K t : ℝ} {z : ℂ}
    (h : ∀ k l : Fin (r+1) → ℕ,
      ‖countsScale z k * countsScale z l * ((countPair ν k l).toReal:ℂ) -
        ∫ y in Metric.closedBall (0 : Fin (r+1) → ℝ) δ, gapJoint ν v k l y‖ ≤
          K * (loss t k + loss t l)) (D F : ℕ) :
    ‖z^D * z^F * (hsInner (forestOp (r+1) ν D) (forestOp (r+1) ν F) : ℂ) -
      ∫ y in Metric.closedBall (0 : Fin (r+1) → ℝ) δ,
        gapJoint ν v 0 0 y * logSymbol ν y^F * conj (logSymbol ν y)^D‖ ≤
      K * (((r+1:ℕ):ℝ)*lossRate (r+1) t^D + ((r+1:ℕ):ℝ)*lossRate (r+1) t^F) := by
  let U := Metric.closedBall (0 : Fin (r+1) → ℝ) δ
  have hc := logSymbol_continuous hν (r+1)
  have hz : countsScale z (0 : Fin (r+1) → ℕ) = 1 := by simp [countsScale]
  have hl : loss t (0 : Fin (r+1) → ℕ) = ((r+1:ℕ):ℝ) := by simp [loss]
  have h1 (k : Fin (r+1) → ℕ) :
      ‖(countsScale z k * z^F) * ((axisMean (countPair ν k) F 0).toReal:ℂ) -
        ∫ y in U, gapJoint ν v k 0 y * logSymbol ν y^F‖ ≤
        K * (loss t k + ((r+1:ℕ):ℝ)*lossRate (r+1) t^F) := by
    rw [add_comm (loss t k)]
    have he := axisMean_power_error (μ:=volume.restrict U) (z:=z) (K:=K) (t:=t) (b:=loss t k)
      (fun l => countsScale z k * countsScale z l)
      (fun l i => by rw [countsScale_bump,mul_assoc])
      (gapJoint ν v k) (fun i y => charFun (logLengthLaw ν) (y i)) (logSymbol ν)
      (countPair_finite hν k) (fun l => by rw [add_comm (loss t l)]; exact h k l)
      (gapJoint_right k) logSymbol_mean
      (fun l n => ((gapJoint_continuous hν hv k l).mul (hc.pow n)).continuousOn.integrableOn_compact (μ:=volume)
        (isCompact_closedBall _ _)) F 0
    simpa only [hz,mul_one,hl] using he
  have he := axisMean_power_error (μ:=volume.restrict U) (z:=z) (K:=K) (t:=t)
    (b:=((r+1:ℕ):ℝ)*lossRate (r+1) t^F)
    (fun k => countsScale z k * z^F)
    (fun k i => by rw [countsScale_bump,mul_right_comm])
    (fun k y => gapJoint ν v k 0 y * logSymbol ν y^F)
    (fun i y => conj (charFun (logLengthLaw ν) (y i))) (fun y => conj (logSymbol ν y))
    (fun k => axisMean_finite (countPair_finite hν k) F 0) h1
    (fun k i y => by rw [gapJoint_left,mul_right_comm])
    (fun y => by rw [logSymbol_mean,map_div₀,map_sum,map_natCast])
    (fun k n => (((gapJoint_continuous hν hv k 0).mul (hc.pow F)).mul
      ((Complex.continuous_conj.comp hc).pow n)).continuousOn.integrableOn_compact (μ:=volume)
        (isCompact_closedBall _ _)) D 0
  rw [hz,one_mul,hl,mul_comm (z^F)] at he
  rw [← ENNReal.toReal_ofReal (forest_overlap_nonneg hν D F),forest_overlap hν]
  exact he



theorem pairMoment_eq (hν : ∀ᵐ x ∂ν, x ∈ Set.Ioo (0:ℝ) 1) (hv : Continuous v)
    (d : ℕ) [NeZero d] (δ : ℝ) (D F : ℕ) :
    pairMoment d ν v δ D F =
      (∫ y in Metric.closedBall (0 : Fin d → ℝ) δ,
        gapJoint ν v 0 0 y * logSymbol ν y^F * conj (logSymbol ν y)^D).re := by
  have hc := logSymbol_continuous hν d
  have hi := (((gapJoint_continuous hν hv (0 : Fin d → ℕ) 0).mul (hc.pow F)).mul
    ((Complex.continuous_conj.comp hc).pow D)).continuousOn.integrableOn_compact (μ:=volume)
      (isCompact_closedBall 0 δ)
  refine Eq.trans ?_ (integral_re (𝕜:=ℂ) hi)
  simp only [pairMoment]
  rw [← integral_div]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro y _
  have he : gapJoint ν v 0 0 y =
      ((Complex.ofReal (projectionWeight ν v 1 y / (2*π)^d)) : ℂ) := by
    simp only [gapJoint,axisMoment,Pi.zero_apply,pow_zero,mul_one,← Complex.ofReal_prod,
      Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      projectionWeight,map_one,norm_one,one_pow]
  change _ = (gapJoint ν v 0 0 y * logSymbol ν y^F * conj (logSymbol ν y)^D).re
  rw [he,mul_assoc,mul_comm (logSymbol ν y^F),Complex.re_ofReal_mul]
  ring

/-- The two count averages contract exponentially small errors in one axis. -/
theorem pair_error_of_axis (hν : ∀ᵐ x ∂ν, x ∈ Set.Ioo (0:ℝ) 1) (hv : Continuous v)
    {δ t B : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (hB : 0 ≤ B)
    (h : ∀ m n, ‖axisOverlap ν m n‖ ≤ B ∧
      ‖axisOverlap ν m n - ∫ x in Metric.closedBall (0:ℝ) δ, axisMoment ν v m n x‖ ≤ B * (t^m + t^n))
    (d : ℕ) [hd : NeZero d] :
    ∃ q K : ℝ, q ∈ Set.Ioo (0:ℝ) 1 ∧
      ∀ D F : ℕ, ‖hsInner (forestOp d ν D) (forestOp d ν F) /
        (growthFactor ν^D * growthFactor ν^F) - pairMoment d ν v δ D F‖ ≤ K * (q^D + q^F) := by
  cases d with
  | zero => exact (hd.out rfl).elim
  | succ r =>
    let z : ℂ := (growthFactor ν : ℂ)⁻¹
    have ha (k l : Fin (r+1) → ℕ) :
        ‖countsScale z k * countsScale z l * ((countPair ν k l).toReal:ℂ) -
          ∫ y in Metric.closedBall (0 : Fin (r+1) → ℝ) δ, gapJoint ν v k l y‖ ≤
            (3*B)^(r+1) * (loss t k + loss t l) := by
      simpa only [axisOverlap,Finset.prod_mul_distrib,countsScale,z,countPair,ENNReal.toReal_prod,
        Complex.ofReal_prod] using gapJoint_error δ ht hB h k l
    refine ⟨_,(3*B)^(r+1)*((r+1:ℕ):ℝ),lossRate_mem (d:=r+1) ht,fun D F => ?_⟩
    rw [mul_assoc ((3*B)^(r+1)),mul_add,pairMoment_eq hν hv,Real.norm_eq_abs]
    have he := gap_mean hν hv δ ha D F
    refine le_trans ?_ ((Complex.abs_re_le_norm _).trans he)
    rw [Complex.sub_re]
    have hz (x : ℝ) : z^D * z^F * (x:ℂ) =
        ((x / (growthFactor ν^D * growthFactor ν^F) : ℝ) : ℂ) := by
      simp only [z,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_pow,
        inv_pow,div_eq_mul_inv,mul_inv_rev]
      ring
    rw [hz,Complex.ofReal_re]


end SpectralPhaseTransitionGeneralizedHermiteLaw
