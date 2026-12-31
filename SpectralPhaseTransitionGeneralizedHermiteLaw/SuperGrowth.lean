/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.StripLinear

/-!
# Subexponential growth after normalization at the atomic rate
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {a ε : ℝ} {g : ℝ → ℝ}

theorem singular_atom_mix (a ε : ℝ) (hg : IsUnitDensity g) :
    (mixLaw ε (Measure.dirac a) g).singularPart volume = ENNReal.ofReal ε • Measure.dirac a := by
  have := densityLaw_prob hg
  have hsing : ENNReal.ofReal ε • Measure.dirac a ⟂ₘ (volume : Measure ℝ) :=
    (mutuallySingular_dirac _ _).smul _
  have hac : ENNReal.ofReal (1-ε) • densityLaw g ≪ (volume : Measure ℝ) :=
    ((withDensity_absolutelyContinuous unitMeasure _).trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)).smul_left _
  rw [mixLaw, Measure.singularPart_add, Measure.singularPart_eq_self.mpr hsing,
    Measure.singularPart_eq_zero_of_ac hac, add_zero]

theorem super_radius (ha : a ∈ Set.Ioo (0:ℝ) 1) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (hg : IsUnitDensity g) (hν : ν = mixLaw ε (Measure.dirac a) g)
    (hs : growthFactor ν < √2 * ε) :
    spectralRadius ℂ (transferOp 0 ν) ≤ ENNReal.ofReal (√2 * ε) := by
  have hm : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1 := hν.symm ▸ mixed_atom_ae ha ε g
  refine (spectral_radius_bound hm 0).trans (max_le (ENNReal.ofReal_le_ofReal hs.le) ?_)
  rw [singularRadius,hν,singular_atom_mix _ _ hg]
  have : Nontrivial (Lp ℂ 2 unitMeasure) := ⟨⟨_, _, unitOne_ne_zero⟩⟩
  have hd : (ENNReal.ofReal ε • Measure.dirac a) (Set.Ioo 0 1)ᶜ = 0 := by simp [ha]
  have : IsFiniteMeasure (ENNReal.ofReal ε • Measure.dirac a) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul]; finiteness⟩
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun z hz => ?_
  change ‖z‖ₑ ≤ _
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((spectrum.norm_le_norm_of_mem hz).trans
    ((transfer_norm_le hd 0).trans_eq (by rw [Measure.smul_apply,smul_eq_mul,measure_univ,
      mul_one,ENNReal.toReal_ofReal hε.1.le])))

theorem super_growth (ha : a ∈ Set.Ioo (0:ℝ) 1) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (hg : IsUnitDensity g) (hν : ν = mixLaw ε (Measure.dirac a) g)
    (hs : growthFactor ν < √2 * ε) {R : ℝ} (hR : √2 * ε < R) :
    ∀ᶠ n : ℕ in atTop, ‖((stripOp ν)^n) gapSeed‖ ≤ (√2 * ‖unitOne‖) * R^n := by
  let T := transferOp 0 ν
  have hm : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1 := hν.symm ▸ mixed_atom_ae ha ε g
  have hr : 0 < R := by have := hε.1; exact lt_trans (by positivity) hR
  have ht := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T
  have he := (super_radius ha hε hg hν hs).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hR)
  filter_upwards [ht.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with n hn hn'
  have hn₁ : ‖T^n‖ ^ (1 / (n:ℝ)) < R := (ENNReal.ofReal_lt_ofReal_iff hr).mp hn
  have hn₂ := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hn₁.le n
  rw [← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg _),one_div_mul_cancel (by positivity : (n:ℝ) ≠ 0),Real.rpow_one] at hn₂
  refine (envelope_section hm n).norm_le.trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((T^n).le_opNorm unitOne) (Real.sqrt_nonneg 2)).trans ?_
  rw [mul_right_comm (√2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn₂ (norm_nonneg _)) (by positivity)

end SpectralPhaseTransitionGeneralizedHermiteLaw
