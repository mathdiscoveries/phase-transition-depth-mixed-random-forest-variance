/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Angles
public import SpectralPhaseTransitionGeneralizedHermiteLaw.MeanPower
public import SpectralPhaseTransitionGeneralizedHermiteLaw.AtomOverlap

/-!
# Powers of the average point on the radius square-root-two circle
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

open scoped ComplexConjugate
noncomputable section

variable {r : ℕ}

/-- The angle point of one coordinate at the pure-atom radius. -/
def axisPoint (i : Fin (r+1)) (p : ℝ × (Fin r → ℝ)) := circleMap 0 √2 (angles p i)

/-- Arithmetic mean of the angle points. -/
def atomPoint (p : ℝ × (Fin r → ℝ)) : ℂ :=
  (∑ i, axisPoint i p) / ((r+1:ℕ):ℂ)

theorem atomPoint_continuous : Continuous (atomPoint (r:=r)) := by
  have hi (i : Fin (r+1)) : Continuous (axisPoint i) := by
    unfold axisPoint circleMap
    have := angles_continuous i
    fun_prop
  unfold atomPoint
  exact (continuous_finsetSum _ fun i _ => hi i).div_const _

theorem jointMoment_left (k l : Fin (r+1) → ℕ) (i : Fin (r+1)) (p : ℝ × (Fin r → ℝ)) :
    jointMoment (bump k i) l p = jointMoment k l p * axisPoint i p := by
  unfold jointMoment
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => atomMoment (k j) (l j) (angles p j))
      (Finset.mem_univ i),mul_right_comm _ _ (axisPoint i p)]
  congr 1
  · simp only [bump,ite_true,atomMoment,pow_succ,axisPoint]
    ring
  · exact Finset.prod_congr rfl fun j hj => by simp [bump,(Finset.mem_erase.mp hj).1]

theorem jointMoment_right (k l : Fin (r+1) → ℕ) (i : Fin (r+1)) (p : ℝ × (Fin r → ℝ)) :
    jointMoment k (bump l i) p = jointMoment k l p * conj (axisPoint i p) := by
  unfold jointMoment
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => atomMoment (k j) (l j) (angles p j))
      (Finset.mem_univ i),mul_right_comm _ _ (conj (axisPoint i p))]
  congr 1
  · simp only [bump,ite_true,atomMoment,pow_succ,map_mul,axisPoint]
    ring
  · exact Finset.prod_congr rfl fun j hj => by simp [bump,(Finset.mem_erase.mp hj).1]

/-- Count-vector overlaps before averaging the two independent sequences of axes. -/
def atomCounts {d : ℕ} (k l : Fin d → ℕ) : ℝ≥0∞ :=
  ∏ i, (2:ℝ≥0∞) ^ min (k i) (l i)

theorem atomCounts_finite {d : ℕ} (k l : Fin d → ℕ) : atomCounts k l ≠ ∞ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.pow_ne_top ENNReal.ofNat_ne_top

theorem moment_power_right (k : Fin (r+1) → ℕ) (E : ℕ) :
    ((axisMean (atomCounts k) E 0).toReal : ℂ) =
      ∫ p, jointMoment k 0 p * conj (atomPoint p) ^ E ∂torusMeasure r := by
  refine axisMean_power (jointMoment k) (fun i p => conj (axisPoint i p))
    (fun p => conj (atomPoint p)) (atomCounts_finite k) ?_ (jointMoment_right k) ?_ ?_ E 0
  · intro l
    rw [jointMoment_integral]
    simp [atomCounts,ENNReal.toReal_prod,Complex.ofReal_prod]
  · intro p
    rw [atomPoint,map_div₀,map_sum,map_natCast]
  · intro l n
    exact torus_integrable ((jointMoment_continuous k l).mul
      ((Complex.continuous_conj.comp atomPoint_continuous).pow n))

theorem moment_power {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (D E : ℕ) :
    (hsInner (forestOp (r+1) (Measure.dirac a) D) (forestOp (r+1) (Measure.dirac a) E) : ℂ) =
      ∫ p, jointMoment 0 0 p * conj (atomPoint p) ^ E * atomPoint p ^ D ∂torusMeasure r := by
  rw [dirac_forest_overlap _ ha]
  refine axisMean_power (fun k p => jointMoment k 0 p * conj (atomPoint p) ^ E)
    axisPoint atomPoint (fun k => axisMean_finite (atomCounts_finite k) E 0)
    (fun k => moment_power_right k E) ?_ (fun _ => rfl) ?_ D 0
  · intro k i x
    rw [jointMoment_left,mul_right_comm]
  · intro k n
    exact torus_integrable (((jointMoment_continuous k 0).mul
      ((Complex.continuous_conj.comp atomPoint_continuous).pow E)).mul (atomPoint_continuous.pow n))

end

end SpectralPhaseTransitionGeneralizedHermiteLaw
