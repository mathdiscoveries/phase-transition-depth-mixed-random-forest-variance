/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.ProfileMean
public import SpectralPhaseTransitionGeneralizedHermiteLaw.PureAtom

/-!
# Polynomial shifts and the transverse integral of the scattering profile
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

open scoped ComplexConjugate
local notation "Strip" => Lp ℂ 2 stripMeasure
local notation "π" => Real.pi
variable {r : ℕ} {v : ℝ → Strip}
noncomputable section

/-- Polynomial amplitude after extracting the depth power of the mean unit phase. -/
def profileAmplitude (v : ℝ → Strip) (R : ℝ) (P : ℝ[X]) (p : ℝ × (Fin r → ℝ)) : ℝ :=
  (∏ i, profileWeight v (angles p i)) * ‖aeval ((R:ℂ) * phaseMean p) P‖^2

theorem profileAmplitude_continuous (hv : Continuous v) (R : ℝ) (P : ℝ[X]) :
    Continuous (profileAmplitude (r:=r) v R P) := by
  have hw : Continuous (profileWeight v) := continuous_const.mul (hv.norm.pow 2)
  exact (continuous_finsetProd _ fun i _ => hw.comp (angles_continuous i)).mul
    ((P.differentiable_aeval.continuous.comp
      (continuous_const.mul phaseMean_continuous)).norm.pow 2)

/-- Leading angular expression for the variance divided by the exponential factor. -/
def profileIntegral (r : ℕ) (v : ℝ → Strip) (R : ℝ) (P : ℝ[X]) (D : ℕ) : ℝ :=
  ∫ p, profileAmplitude v R P p * (‖phaseMean p‖^2)^D ∂torusMeasure r

/-- The Fourier moment of the product profile at two depths. -/
def phaseIntegral (r : ℕ) (v : ℝ → Strip) (m n : ℕ) : ℂ :=
  ∫ p, jointProfile v 0 0 p * conj (phaseMean p)^n * phaseMean p^m ∂torusMeasure r

theorem profile_summation (P : ℝ[X]) (D : ℕ) (w z : ℂ) (R : ℝ) :
    (∑ i ∈ P.support, ∑ j ∈ P.support, (P.coeff i : ℂ) * ((P.coeff j : ℂ) *
      ((R:ℂ)^i * R^j * (w * conj z^(D+j) * z^(D+i))))) =
      w * (‖aeval ((R:ℂ)*z) P‖^2 : ℝ) * (‖z‖^2 : ℝ)^D := by
  have he := atom_summation P 0 (w * conj z^D * z^D) ((R:ℂ)*z)
  simp only [zero_add,pow_zero,mul_one,map_mul,Complex.conj_ofReal,mul_pow] at he
  have hz : ((‖z‖^2:ℝ):ℂ) = z * conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [hz,mul_pow]
  refine Eq.trans ?_ (he.trans (by ring))
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add,pow_add]
  ring

theorem profileIntegral_sum (hv : Continuous v) (R : ℝ) (P : ℝ[X]) (D : ℕ) :
    (profileIntegral r v R P D : ℂ) =
      ∑ i ∈ P.support, ∑ j ∈ P.support, (P.coeff i : ℂ) * ((P.coeff j : ℂ) *
        ((R:ℂ)^i * R^j * phaseIntegral r v (D+i) (D+j))) := by
  let F := fun (i j : ℕ) (p : ℝ × (Fin r → ℝ)) =>
    (P.coeff i : ℂ) * ((P.coeff j : ℂ) * ((R:ℂ)^i * R^j *
      (jointProfile v 0 0 p * conj (phaseMean p)^(D+j) * phaseMean p^(D+i))))
  have hi (i j) : Integrable (F i j) (torusMeasure r) := torus_integrable
    (continuous_const.mul (continuous_const.mul (continuous_const.mul
      (((jointProfile_continuous hv 0 0).mul
        ((Complex.continuous_conj.comp phaseMean_continuous).pow (D+j))).mul
        (phaseMean_continuous.pow (D+i))))))
  rw [profileIntegral,← integral_complex_ofReal]
  symm
  calc
    _ = ∑ i ∈ P.support, ∑ j ∈ P.support, ∫ p, F i j p ∂torusMeasure r := by
      simp only [phaseIntegral,F,integral_const_mul]
    _ = ∫ p, ∑ i ∈ P.support, ∑ j ∈ P.support, F i j p ∂torusMeasure r := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
      exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hi i j).symm
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun p => ?_
      dsimp only [F]
      rw [profile_summation]
      simp [jointProfile_factor,profileAmplitude,Complex.ofReal_prod]

end

end SpectralPhaseTransitionGeneralizedHermiteLaw
