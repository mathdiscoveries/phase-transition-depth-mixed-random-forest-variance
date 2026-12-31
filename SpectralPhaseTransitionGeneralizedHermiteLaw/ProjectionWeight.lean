/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.VectorDensity
public import SpectralPhaseTransitionGeneralizedHermiteLaw.SeedFourier
public import SpectralPhaseTransitionGeneralizedHermiteLaw.SymbolRoot

/-!
# Amplitude of the product of principal projections at small frequencies
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


local notation "E" => Lp ℂ 2 unitMeasure

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {d : ℕ} [NeZero d]

/-- Extend the local eigenvector continuously by keeping the endpoint values
outside a sufficiently small interval. -/
theorem extend_vector (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν)) :
    ∃ v : ℝ → E, Continuous v ∧ v =ᶠ[𝓝 0] localVector ν := by
  obtain ⟨s,hs',hmem⟩ := Metric.mem_nhds_iff.mp (vector_region hν hs)
  let g := fun t : ℝ => max (-(s/2)) (min t (s/2))
  have hg : Continuous g := by unfold g; fun_prop
  refine ⟨fun t => localVector ν (g t),continuous_iff_continuousAt.mpr (fun t => ?_),?_⟩
  · have hgt : g t ∈ Metric.ball (0:ℝ) s := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
      unfold g
      constructor
      · exact lt_max_of_lt_left (by linarith)
      · exact max_lt (by linarith) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    obtain ⟨hz,ht⟩ := hmem hgt
    have hu := massFree_unit hν (g t) hz ht
    have hc : Continuous (fun t => massFactor ν t • 1 - massFree ν t) :=
      ((massFactor_continuous hν).smul continuous_const).sub (massFree_continuous hν)
    have hi : ContinuousAt Ring.inverse (massFactor ν (g t) • 1 - massFree ν (g t)) := by
      obtain ⟨u,he⟩ := hu
      rw [← he]
      exact NormedRing.inverse_continuousAt u
    have hI : ContinuousAt (fun x => Ring.inverse (massFactor ν x • 1 - massFree ν x)) (g t) :=
      hi.comp (f := fun x => massFactor ν x • 1 - massFree ν x) hc.continuousAt
    have hv : ContinuousAt (localVector ν) (g t) :=
      hI.clm_apply ((massFactor_continuous hν).continuousAt.smul continuousAt_const)
    exact hv.comp hg.continuousAt
  · filter_upwards [Ioo_mem_nhds (show -(s/2) < 0 by linarith) (show 0 < s/2 by linarith)]
      with t ht
    simp only [g,min_eq_left ht.2.le,max_eq_right ht.1.le]

theorem seed_mass_continuous : Continuous fun t => ∫ x, seedFrequency t x ∂unitMeasure := by
  simp_rw [seed_frequency_mass]
  have ha (t : ℝ) : (1/2 + t * Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num [Complex.mul_re] at this
  have hb (t : ℝ) : (3/2 + t * Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num [Complex.mul_re] at this
  exact continuous_const.div (by fun_prop) (fun t => mul_ne_zero (ha t) (hb t))

/-- The polynomial here is the residual factor after removal of the prescribed root.
The input vector family represents the normalized eigenvectors near zero. -/
noncomputable def projectionWeight (ν : Measure ℝ) (v : ℝ → E)
    (P : ℝ[X]) (y : Fin d → ℝ) : ℝ :=
  (∏ i, ‖∫ x, seedFrequency (y i) x ∂unitMeasure‖ ^ 2 * ‖v (y i)‖ ^ 2) *
    ‖aeval ((growthFactor ν:ℂ) * logSymbol ν y) P‖ ^ 2

theorem projectionWeight_continuous (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    {v : ℝ → E} (hv : Continuous v) (P : ℝ[X]) (d : ℕ) [NeZero d] :
    Continuous (projectionWeight (d:=d) ν v P) := by
  exact (continuous_finsetProd _ fun i _ =>
    ((seed_mass_continuous.norm.pow 2).mul (hv.norm.pow 2)).comp (continuous_apply i)).mul
    ((P.differentiable_aeval.continuous.comp
      (continuous_const.mul (logSymbol_continuous hν d))).norm.pow 2)

theorem projectionWeight_zero (hν : ν (Set.Ioo 0 1) = 1)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν))
    {v : ℝ → E} (hv : v =ᶠ[𝓝 0] localVector ν) (P : ℝ[X]) (d : ℕ) [NeZero d] :
    projectionWeight ν v P (0 : Fin d → ℝ) =
      (32 * densitySq ν / 9)^d * P.eval (growthFactor ν)^2 := by
  have he : aeval (growthFactor ν:ℂ) P = ↑(P.eval (growthFactor ν)) :=
    aeval_algebraMap_apply_eq_algebraMap_eval (A:=ℂ) (growthFactor ν) P
  simp only [projectionWeight,Pi.zero_apply,seed_frequency_zero,hv.eq_of_nhds,
    localVector_norm hν hs,logSymbol_zero (ae_unit_of_prob hν),mul_one,he,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [show (32:ℝ)/9 * densitySq ν = 32 * densitySq ν / 9 by ring]


end SpectralPhaseTransitionGeneralizedHermiteLaw
