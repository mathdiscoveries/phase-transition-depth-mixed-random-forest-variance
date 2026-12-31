/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.ProfileTail
public import SpectralPhaseTransitionGeneralizedHermiteLaw.WoldInner

/-!
# Approximation of normalized overlaps by angular moments
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

open scoped ComplexConjugate
local notation "Strip" => Lp ℂ 2 stripMeasure
local notation "π" => Real.pi

/-- Angular energy per unit length. -/
noncomputable def profileWeight (v : ℝ → Strip) (θ : ℝ) : ℝ := (2*π)⁻¹ * ‖v θ‖^2

/-- Fourier integrand for a pair of normalized depths. -/
noncomputable def profileMoment (v : ℝ → Strip) (m n : ℕ) (θ : ℝ) : ℂ :=
  (profileWeight v θ : ℂ) * wave m θ * conj (wave n θ)

theorem profileMoment_continuous {v : ℝ → Strip} (hv : Continuous v) (m n : ℕ) :
    Continuous (profileMoment v m n) := by
  unfold profileMoment profileWeight
  have := wave_continuous m
  have := wave_continuous n
  fun_prop

theorem angle_estimate {f : ℝ → ℂ} {K : ℝ} (h : ∀ θ, ‖f θ‖ ≤ K) :
    ‖((2*π:ℝ):ℂ)⁻¹ * (∫ θ, f θ ∂angleMeasure)‖ ≤ K := by
  have : IsFiniteMeasure angleMeasure := by unfold angleMeasure; infer_instance
  have hm : angleMeasure.real Set.univ = 2*π := by
    rw [Measure.real,angleMeasure,Measure.restrict_apply_univ,Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const
    (μ:=angleMeasure) (Eventually.of_forall h)) (by positivity : 0 ≤ (2*π)⁻¹)).trans_eq ?_
  rw [hm]
  field_simp

theorem profile_product_error {v : ℝ → Strip} {f : ℕ → ℝ → Strip} {t C : ℝ}
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (hC : 0 ≤ C)
    (he : ∀ n θ, ‖f n θ - wave n θ • v θ‖ ≤ C*t^n)
    {A : ℝ} (hA : ∀ θ, ‖f 0 θ‖ ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m n θ,
      ‖inner ℂ (f n θ) (f m θ)‖ ≤ B ∧
      ‖inner ℂ (f n θ) (f m θ) - inner ℂ (wave n θ • v θ) (wave m θ • v θ)‖ ≤
        B * (t^m + t^n) := by
  have ha := (norm_nonneg _).trans (hA 0)
  have ht' := ht.1
  let L := A + C + C
  have hl : 0 ≤ L := by unfold L; positivity
  have hv (θ) : ‖v θ‖ ≤ A+C := by
    have h := norm_sub_norm_le (wave 0 θ • v θ) (f 0 θ)
    rw [norm_smul,wave_norm,one_mul,norm_sub_rev] at h
    linarith [hA θ, he 0 θ]
  have hf (n θ) : ‖f n θ‖ ≤ L := by
    have h := norm_sub_norm_le (f n θ) (wave n θ • v θ)
    rw [norm_smul,wave_norm,one_mul] at h
    unfold L
    linarith [hv θ,he n θ,mul_le_of_le_one_right hC (pow_le_one₀ ht'.le ht.2.le (n:=n))]
  refine ⟨L*L+C*L,by positivity,fun m n θ => ⟨?_,?_⟩⟩
  · exact (norm_inner_le_norm _ _).trans ((mul_le_mul (hf _ _) (hf _ _) (norm_nonneg _) hl).trans
      (le_add_of_nonneg_right (by positivity)))
  rw [← sub_add_sub_cancel _ (inner ℂ (f n θ) (wave m θ • v θ)),← inner_sub_right,
    ← inner_sub_left]
  refine (norm_add_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
    (norm_inner_le_norm _ _)).trans ?_)
  have hu : ‖wave m θ • v θ‖ ≤ L := by
    rw [norm_smul,wave_norm,one_mul]
    exact (hv θ).trans (le_add_of_nonneg_right hC)
  refine (add_le_add (mul_le_mul (hf n θ) (he m θ) (norm_nonneg _) hl)
    (mul_le_mul (he n θ) hu (norm_nonneg _) (by positivity))).trans ?_
  nlinarith [show 0 ≤ L * L * (t^m + t^n) by positivity]


/-- Strip overlap after removing the exponential growth in each depth. -/
noncomputable def scaledPair (ν : Measure ℝ) (ε : ℝ) (m n : ℕ) : ℂ :=
  (((√2*ε)⁻¹:ℝ):ℂ)^m * (((√2*ε)⁻¹:ℝ):ℂ)^n * (pairOverlap ν m n).toReal

theorem scaledPair_eq {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Ioo (0:ℝ) 1) (ε : ℝ) (m n : ℕ) :
    scaledPair ν ε m n = inner ℂ (orbit ν ε n) (orbit ν ε m) := by
  have hp := strip_overlap hν m n
  rw [scaledPair,orbit_eq,orbit_eq,inner_smul_left,inner_smul_right,
    ← inner_conj_symm, hp.1,← hp.2,toReal_enorm,map_pow,Complex.conj_ofReal,
    Complex.conj_ofReal]
  ring

theorem profile_pair {a ε : ℝ} {g : ℝ → ℝ} {p : ℝ≥0∞}
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (hg : IsUnitDensity g) (hp : 1 < p) (hgp : MemLp g p unitMeasure)
    (hs : growthFactor (mixLaw ε (Measure.dirac a) g) < √2 * ε) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, ∃ B : ℝ, 0 ≤ B ∧ ∀ m n,
      ‖scaledPair (mixLaw ε (Measure.dirac a) g) ε m n‖ ≤ B ∧
      ‖scaledPair (mixLaw ε (Measure.dirac a) g) ε m n -
        ∫ θ, profileMoment (woldProfile a ε g) m n θ ∂angleMeasure‖ ≤ B * (t^m + t^n) := by
  let ν := mixLaw ε (Measure.dirac a) g
  have : IsProbabilityMeasure ν := mixLaw_prob hε hg
  have ha' := ((supercritical_iff a ε g ha hε hg).mp hs).1
  obtain ⟨t,ht,C,hC,he⟩ := profile_tail ha hε hg hp hgp hs
  have hh := seed_summable ha ha'
  have hf := scatter_summable ha hε hg hp hgp hs
  have ho (n) := (wold_orbit ha ha' hε hg hh hf n).1
  let f := fun n => woldSum a (orbit ν ε n)
  let v := woldProfile a ε g
  have hv : Continuous v := (profile_regular ha ha' hh hf).1
  obtain ⟨B,hB,h⟩ := profile_product_error (f:=f) ht hC he (woldSum_bound (ho 0))
  refine ⟨t,ht,B,hB,fun m n => ?_⟩
  have hn : ((2*π:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h1 : scaledPair ν ε m n = ((2*π:ℝ):ℂ)⁻¹ *
      (∫ θ, inner ℂ (f n θ) (f m θ) ∂angleMeasure) := by
    rw [scaledPair_eq (mixed_atom_ae ha ε g),wold_inner ha ha' (ho n) (ho m),
      inv_mul_cancel_left₀ hn]
  have h2 (θ) : profileMoment v m n θ = ((2*π:ℝ):ℂ)⁻¹ *
      inner ℂ (wave n θ • v θ) (wave m θ • v θ) := by
    rw [profileMoment,profileWeight,inner_smul_left,inner_smul_right,
      inner_self_eq_norm_sq_to_K,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv]
    change _ = _ * (_ * (_ * (‖v θ‖:ℂ)^2))
    ring
  change ‖scaledPair ν ε m n‖ ≤ B ∧ ‖scaledPair ν ε m n -
    ∫ θ, profileMoment v m n θ ∂angleMeasure‖ ≤ _
  rw [h1]
  refine ⟨angle_estimate fun θ => (h m n θ).1,?_⟩
  simp_rw [h2,integral_const_mul,← mul_sub]
  have hi : Integrable (fun θ => inner ℂ (f n θ) (f m θ)) angleMeasure :=
    angle_integrable ((woldSum_continuous (ho n)).inner (woldSum_continuous (ho m)))
  have hj : Integrable (fun θ => inner ℂ (wave n θ • v θ) (wave m θ • v θ)) angleMeasure :=
    angle_integrable (((wave_continuous n).smul hv).inner ((wave_continuous m).smul hv))
  rw [← integral_sub hi hj]
  exact angle_estimate fun θ => (h m n θ).2


end SpectralPhaseTransitionGeneralizedHermiteLaw
