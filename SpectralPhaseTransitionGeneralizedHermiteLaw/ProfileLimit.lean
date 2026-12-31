/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.WoldOrbit
public import SpectralPhaseTransitionGeneralizedHermiteLaw.WoldParseval
public import SpectralPhaseTransitionGeneralizedHermiteLaw.WoldReal
public import SpectralPhaseTransitionGeneralizedHermiteLaw.WoldSummable
public import SpectralPhaseTransitionGeneralizedHermiteLaw.EnergyGain

/-!
# Scattering for a supercritical atom with an Lᵖ density remainder
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

local notation "π" => Real.pi
variable {a ε : ℝ} {g : ℝ → ℝ}

theorem profile_energy (ha : a ∈ Set.Ioo (0:ℝ) 1) (ha' : a ≠ 1/2)
    (hε : ε ∈ Set.Ioo (0:ℝ) 1) (hg : IsUnitDensity g)
    (hh : Summable fun r => ‖woldCoeff a r gapSeed‖)
    (hf : Summable (fun i : ℕ × ℕ => ‖woldCoeff a i.2 (scatterTerm a ε g i.1)‖)) :
    Tendsto (fun n : ℕ => ‖orbit (mixLaw ε (Measure.dirac a) g) ε n‖^2)
      atTop (𝓝 ((2*π)⁻¹ * ∫ θ in (-π)..π, ‖woldProfile a ε g θ‖^2)) := by
  let f := scatterTerm a ε g
  have hc (n : ℕ) : Continuous (response a f n) :=
    ((wave_continuous (n+1)).comp continuous_neg).smul
      (woldSum_continuous (h:=f n) (hf.prod_factor n))
  have ht := angle_energy_limit (woldSum_continuous hh) hc
    (woldSum_bound hh) hf.prod (response_bound hf)
  simp_rw [intervalIntegral.integral_of_le (show -π ≤ π by linarith [Real.pi_pos]),
    profile_response]
  refine (tendsto_const_nhds (x:=(2*π)⁻¹) |>.mul ht).congr' (Eventually.of_forall fun n => ?_)
  have ho := wold_orbit ha ha' hε hg hh hf n
  change (2*π)⁻¹ * (∫ θ, ‖woldSum a gapSeed θ +
    ∑ i ∈ Finset.range n, response a (scatterTerm a ε g) i θ‖^2 ∂angleMeasure) = _
  simp_rw [← ho.2,norm_smul,wave_norm,one_mul]
  rw [wold_parseval ha ha' ho.1,inv_mul_cancel_left₀ (by positivity : 2*π ≠ 0)]

theorem profile_even (ha : a ∈ Set.Ioo (0:ℝ) 1) (ha' : a ≠ 1/2)
    (hε : ε ∈ Set.Ioo (0:ℝ) 1) (hg : IsUnitDensity g)
    (hh : Summable fun r => ‖woldCoeff a r gapSeed‖)
    (hf : Summable (fun i : ℕ × ℕ => ‖woldCoeff a i.2 (scatterTerm a ε g i.1)‖))
    (θ : ℝ) : ‖woldProfile a ε g (-θ)‖^2 = ‖woldProfile a ε g θ‖^2 := by
  have := mixLaw_prob (κ:=Measure.dirac a) hε hg
  have ht (t : ℝ) : Tendsto (fun n => ‖woldSum a (orbit
      (mixLaw ε (Measure.dirac a) g) ε n) t‖^2) atTop (𝓝 (‖woldProfile a ε g t‖^2)) := by
    rw [profile_response]
    refine (((tendsto_const_nhds (x:=woldSum a gapSeed t)).add
      (response_summable (f:=scatterTerm a ε g) hf t).hasSum.tendsto_sum_nat).norm.pow 2).congr'
        (Eventually.of_forall fun n => ?_)
    rw [← (wold_orbit ha ha' hε hg hh hf n).2 t,norm_smul,wave_norm,one_mul]
  exact tendsto_nhds_unique ((ht (-θ)).congr' (Eventually.of_forall fun n =>
    wold_even ha (orbit_conj (mixed_atom_ae ha ε g) ε n)
      (wold_orbit ha ha' hε hg hh hf n).1 θ)) (ht θ)


/-- **Theorem 2(1), scattering.** In the supercritical regime `‖F̃ Ũ^n g_0‖ = O(θ_*^n)` for some
`θ_* < 1`. The Fourier coefficients of the series defining `Φ_∞` are absolutely summable, so `Φ_∞` is
continuous on the circle, with values in `ker V_a^*`. Its squared norm is even in `θ`, and the mean of
that over the circle is `c_sup = lim_n ‖T_n^{(1)}‖²_HS / (2ε²)^n`, which is greater than `1`. -/
theorem supercritical_scattering (a ε : ℝ) (g : ℝ → ℝ) (p : ℝ≥0∞) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (ha : a ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (hg : IsUnitDensity g)
    (hp : 1 < p) (hgp : MemLp g p unitMeasure) (hν : ν = mixLaw ε (Measure.dirac a) g)
    (hsup : growthFactor ν < √2 * ε) :
    (∃ τ ∈ Set.Ioo (0 : ℝ) 1, (fun n => ‖scatterTerm a ε g n‖) =O[atTop] fun n => τ ^ n) ∧
    Summable (fun r => ‖woldCoeff a r gapSeed‖) ∧
    Summable (fun i : ℕ × ℕ => ‖woldCoeff a i.2 (scatterTerm a ε g i.1)‖) ∧
    Continuous (woldProfile a ε g) ∧ Function.Periodic (woldProfile a ε g) (2 * Real.pi) ∧
    (∀ θ, (shiftV a).adjoint (woldProfile a ε g θ) = 0) ∧
    (∀ θ, ‖woldProfile a ε g (-θ)‖ ^ 2 = ‖woldProfile a ε g θ‖ ^ 2) ∧
    1 < (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, ‖woldProfile a ε g θ‖ ^ 2 ∧
    Tendsto (fun n : ℕ => (hsNormSq (forestOp 1 ν n)).toReal / (2 * ε ^ 2) ^ n) atTop
      (𝓝 ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, ‖woldProfile a ε g θ‖ ^ 2)) := by
  subst ν
  have ha' := ((supercritical_iff a ε g ha hε hg).mp hsup).1
  have hh := seed_summable ha ha'
  have hf := scatter_summable ha hε hg hp hgp hsup
  obtain ⟨hc,hp',hw⟩ := profile_regular ha ha' hh hf
  have ht : Tendsto (fun n : ℕ =>
      (hsNormSq (forestOp 1 (mixLaw ε (Measure.dirac a) g) n)).toReal / (2*ε^2)^n)
      atTop (𝓝 ((2*π)⁻¹ * ∫ θ in (-π)..π, ‖woldProfile a ε g θ‖^2)) := by
    simp_rw [orbit_forest hε.1 (mixed_atom_ae ha ε g)]
    exact profile_energy ha ha' hε hg hh hf
  refine ⟨scatter_decay ha hε hg hp hgp hsup,hh,hf,hc,hp',hw,
    profile_even ha ha' hε hg hh hf,?_,ht⟩
  have hu := ht.comp (tendsto_add_atTop_nat 1)
  have hb := ge_of_tendsto hu (Eventually.of_forall (energy_gain ha hε hg rfl))
  have := sub_pos.mpr hε.2
  have := hε.1
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hb

end SpectralPhaseTransitionGeneralizedHermiteLaw
