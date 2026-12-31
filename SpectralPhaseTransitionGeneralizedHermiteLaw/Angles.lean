/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import SpectralPhaseTransitionGeneralizedHermiteLaw.AtomMoment

/-!
# Angular coordinates with one common phase
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

open Real (pi)
open scoped ComplexConjugate

noncomputable section

variable {r : ℕ}

/-- The angular box for the displacements of the last r angles from the first. -/
def phaseBox (r : ℕ) : Set (Fin r → ℝ) := Set.univ.pi fun _ => Set.Ioc (-pi) pi

/-- Lebesgue measure on the common angle and the relative angles. -/
def torusMeasure (r : ℕ) : Measure (ℝ × (Fin r → ℝ)) :=
  volume.restrict (Set.Ioc (-pi) pi ×ˢ phaseBox r)

theorem torus_integrable {E : Type} [NormedAddCommGroup E] {f : ℝ × (Fin r → ℝ) → E}
    (hf : Continuous f) : Integrable f (torusMeasure r) := by
  have hc : IsCompact (Set.univ.pi fun _ : Fin r => Set.Icc (-pi) pi) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  apply (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod hc)).mono_set
  exact Set.prod_mono Set.Ioc_subset_Icc_self
    (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self)

theorem torus_prod (r : ℕ) :
    torusMeasure r = angleMeasure.prod (Measure.pi fun _ : Fin r => angleMeasure) := by
  unfold torusMeasure phaseBox angleMeasure
  rw [← Measure.restrict_pi_pi (fun _ : Fin r => (volume : Measure ℝ))
    (fun _ => Set.Ioc (-pi) pi),Measure.prod_restrict]
  rfl

/-- First coordinate is the common angle and the others add a displacement. -/
def angles (p : ℝ × (Fin r → ℝ)) : Fin (r+1) → ℝ := Fin.cons p.1 (fun i => p.1 + p.2 i)

theorem angles_continuous (i : Fin (r+1)) : Continuous fun p => angles p i := by
  cases i using Fin.cases <;> simp [angles] <;> fun_prop

/-- Joint weighted moment for two vectors of counts. -/
def jointMoment (k l : Fin (r+1) → ℕ) (p : ℝ × (Fin r → ℝ)) : ℂ :=
  ∏ i, atomMoment (k i) (l i) (angles p i)

theorem jointMoment_continuous (k l : Fin (r+1) → ℕ) : Continuous (jointMoment k l) :=
  continuous_finsetProd _ fun i _ => (atomMoment_continuous _ _).comp (angles_continuous i)

theorem jointMoment_integral (k l : Fin (r+1) → ℕ) :
    ∫ p, jointMoment k l p ∂torusMeasure r = ∏ i, (2:ℂ)^min (k i) (l i) := by
  have hi := torus_integrable (jointMoment_continuous k l)
  rw [torus_prod] at hi ⊢
  have : IsFiniteMeasure angleMeasure := by unfold angleMeasure; infer_instance
  rw [integral_prod _ hi,Fin.prod_univ_succ]
  have he (x : ℝ) : (∫ y, jointMoment k l (x,y) ∂Measure.pi (fun _ : Fin r => angleMeasure)) =
      atomMoment (k 0) (l 0) x * ∏ i : Fin r, (2:ℂ) ^ min (k i.succ) (l i.succ) := by
    simp only [jointMoment,Fin.prod_univ_succ,angles,Fin.cons_zero,Fin.cons_succ]
    rw [integral_const_mul,integral_fin_nat_prod_eq_prod
      (fun i : Fin r => fun v => atomMoment (k i.succ) (l i.succ) (x+v))]
    simp_rw [shifted_moment]
  simp_rw [he]
  rw [integral_mul_const,moment_integral]

end

end SpectralPhaseTransitionGeneralizedHermiteLaw
