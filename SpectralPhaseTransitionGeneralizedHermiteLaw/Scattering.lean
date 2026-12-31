/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.ScatterBound

/-!
# Normalized evolution and exponential decay of the density contribution
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {a ε : ℝ} {g : ℝ → ℝ} {p : ℝ≥0∞}

/-- The strip orbit after dividing by the exponential rate for the atom. -/
noncomputable def orbit (ν : Measure ℝ) (ε : ℝ) (n : ℕ) :=
  (((((√2 * ε)⁻¹ : ℝ) : ℂ) • stripOp ν) ^ n) gapSeed

theorem orbit_eq (ν : Measure ℝ) (ε : ℝ) (n : ℕ) :
    orbit ν ε n = (((√2 * ε)⁻¹ : ℝ) : ℂ) ^ n • ((stripOp ν)^n) gapSeed := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    unfold orbit at *
    rw [pow_succ',mul_apply_eq_comp,smul_apply,ih,map_smul,smul_smul,
      pow_succ' (stripOp ν),mul_apply_eq_comp,pow_succ']

theorem orbit_norm (ν : Measure ℝ) (hε : 0 < ε) (n : ℕ) :
    ‖orbit ν ε n‖ = (√2 * ε)⁻¹ ^ n * ‖((stripOp ν)^n) gapSeed‖ := by
  rw [orbit_eq,norm_smul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

theorem orbit_forest {ν : Measure ℝ} [IsProbabilityMeasure ν] (hε : 0 < ε)
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    (hsNormSq (forestOp 1 ν n)).toReal / (2*ε^2)^n = ‖orbit ν ε n‖^2 := by
  rw [forest_one_norm hν,orbit_norm _ hε,mul_pow _ _ 2,inv_pow,inv_pow,pow_right_comm,
    mul_pow _ _ 2,Real.sq_sqrt (by norm_num),div_eq_inv_mul]

theorem orbit_step (ha : a ∈ Set.Ioo (0:ℝ) 1) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (hg : IsUnitDensity g) (n : ℕ) :
    orbit (mixLaw ε (Measure.dirac a) g) ε (n+1) =
      shiftV a (orbit (mixLaw ε (Measure.dirac a) g) ε n) + scatterTerm a ε g n := by
  let u := orbit (mixLaw ε (Measure.dirac a) g) ε n
  rw [orbit,pow_succ',mul_apply_eq_comp]
  change (((√2 * ε)⁻¹ : ℝ) : ℂ) • stripOp (mixLaw ε (Measure.dirac a) g) u =
    (((√2)⁻¹ : ℝ) : ℂ) • stripOp (Measure.dirac a) u +
      (((1 - ε)/(√2 * ε) : ℝ) : ℂ) • stripOp (densityLaw g) u
  rw [strip_mix ha hε hg,add_apply,smul_apply,smul_apply,smul_add,smul_smul,smul_smul,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,mul_inv, mul_assoc,inv_mul_cancel₀ hε.1.ne',
    mul_one,← mul_inv,← div_eq_inv_mul]

theorem scatter_decay (ha : a ∈ Set.Ioo (0:ℝ) 1) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (hg : IsUnitDensity g) (hp : 1 < p) (hgp : MemLp g p unitMeasure)
    (hs : growthFactor (mixLaw ε (Measure.dirac a) g) < √2 * ε) :
    ∃ τ ∈ Set.Ioo (0 : ℝ) 1, (fun n => ‖scatterTerm a ε g n‖) =O[atTop] fun n => τ ^ n := by
  have := mixLaw_prob (κ:=Measure.dirac a) hε hg
  obtain ⟨K,L,hK,hL,hl,hk⟩ := scatter_bound ha hε hg hp hgp rfl hs
  have he := hε.1
  have hr := sub_pos.mpr hε.2
  refine ⟨L/(√2*ε),⟨by positivity,(div_lt_one (by positivity)).mpr hl⟩,
    IsBigO.of_bound ((1-ε)/(√2*ε)*K) ?_⟩
  filter_upwards [hk] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _),Real.norm_of_nonneg (by positivity : 0 ≤ (L/(√2*ε))^n),
    scatterTerm,smul_apply,← orbit,orbit_eq,map_smul,norm_smul,norm_smul,norm_pow,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn
    (by positivity : 0 ≤ (√2*ε)⁻¹ ^ n)) (by positivity : 0 ≤ (1-ε)/(√2*ε))) ?_
  rw [div_pow,inv_pow,div_eq_mul_inv (L^n)]
  exact le_of_eq (by ring)

end SpectralPhaseTransitionGeneralizedHermiteLaw
