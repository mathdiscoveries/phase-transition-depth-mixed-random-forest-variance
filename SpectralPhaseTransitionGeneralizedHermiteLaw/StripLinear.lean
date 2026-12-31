/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.SmoothBound
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Mirrored

/-!
# Decomposition of the strip operator over submeasures
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem strip_add {m ν : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure ν] (hm : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1)
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) :
    stripOp (m+ν) = stripOp m + stripOp ν := by
  have ha : ∀ᵐ v ∂m+ν, v ∈ Set.Ioo (0:ℝ) 1 := ae_add_measure_iff.mpr ⟨hm,hν⟩
  apply ContinuousLinearMap.ext
  intro h
  apply Lp.ext
  obtain ⟨hm₁,hm₂⟩ := stripOp_spec (m := m) (ae_iff.mp hm) h
  obtain ⟨hn₁,hn₂⟩ := stripOp_spec (m := ν) (ae_iff.mp hν) h
  refine (stripOp_spec (m := m+ν) (ae_iff.mp ha) h).2.trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_add (stripOp m h) (stripOp ν h)).symm
  filter_upwards [hm₁,hm₂,hn₁,hn₂] with x hx hy hz hw
  rw [Pi.add_apply,hy,hw,integral_add_measure hx hz]

theorem stripOp_scale {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ioo 0 1)ᶜ = 0)
    {c : ℝ} (hc : 0 ≤ c) :
    stripOp (ENNReal.ofReal c • m) = (c : ℂ) • stripOp m := by
  have hs : (ENNReal.ofReal c • m) (Set.Ioo 0 1)ᶜ = 0 := by simp [hm]
  have : IsFiniteMeasure (ENNReal.ofReal c • m) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  ext h
  filter_upwards [(stripOp_spec hs h).2, (stripOp_spec hm h).2,
    Lp.coeFn_smul (c : ℂ) (stripOp m h)] with x hx hy hz
  rw [hx, smul_apply, hz, Pi.smul_apply, hy, integral_smul_measure,
    ENNReal.toReal_ofReal hc, Complex.coe_smul]

theorem strip_mix {a ε : ℝ} {g : ℝ → ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hε : ε ∈ Set.Ioo (0:ℝ) 1) (hg : IsUnitDensity g) :
    stripOp (mixLaw ε (Measure.dirac a) g) = (ε:ℂ) • stripOp (Measure.dirac a) +
      ((1-ε:ℝ):ℂ) • stripOp (densityLaw g) := by
  have := densityLaw_prob hg
  have hd : Measure.dirac a (Set.Ioo 0 1)ᶜ = 0 := by simp [ha]
  have ht : densityLaw g (Set.Ioo 0 1)ᶜ = 0 := ae_iff.mp (densityLaw_ae g)
  have hf (c : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
      IsFiniteMeasure (ENNReal.ofReal c • μ) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul]; finiteness⟩
  have := hf ε (Measure.dirac a)
  have := hf (1-ε) (densityLaw g)
  rw [mixLaw,strip_add,stripOp_scale hd hε.1.le,stripOp_scale ht (sub_nonneg.mpr hε.2.le)]
  · rw [ae_iff,Measure.smul_apply]
    change _ • Measure.dirac a (Set.Ioo 0 1)ᶜ = 0
    rw [hd,smul_zero]
  · rw [ae_iff,Measure.smul_apply]
    change _ • densityLaw g (Set.Ioo 0 1)ᶜ = 0
    rw [ht,smul_zero]

end SpectralPhaseTransitionGeneralizedHermiteLaw
