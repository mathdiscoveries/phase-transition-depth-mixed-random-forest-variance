/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.ProfileLimit

/-!
# Geometric control of the scattering profile remainder
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

local notation "Strip" => Lp ℂ 2 stripMeasure
variable {a ε : ℝ} {g : ℝ → ℝ} {p : ℝ≥0∞}

theorem weighted_scatter (ha : a ∈ Set.Ioo (0:ℝ) 1) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (hg : IsUnitDensity g) (hp : 1 < p) (hgp : MemLp g p unitMeasure)
    (hs : growthFactor (mixLaw ε (Measure.dirac a) g) < √2 * ε) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, Summable (fun i : ℕ × ℕ =>
      t⁻¹ ^ i.1 * ‖woldCoeff a i.2 (scatterTerm a ε g i.1)‖) := by
  have ha' := ((supercritical_iff a ε g ha hε hg).mp hs).1
  obtain ⟨τ,ht,ho⟩ := scatter_decay ha hε hg hp hgp hs
  obtain ⟨t,ht',ht₁⟩ := exists_between ht.2
  have ht₀ := ht.1.trans ht'
  have he : τ/t ∈ Set.Ioo (0:ℝ) 1 := ⟨div_pos ht.1 ht₀,(div_lt_one ht₀).mpr ht'⟩
  obtain ⟨q,hq,K,R,hK,hR,hf⟩ := scatter_moments ha hε hg hp hgp
  obtain ⟨b,C,L,hb,hC,hL,h⟩ := coeff_family_decay ha ha' hq hK hR hf
  have hu : (fun n => t⁻¹ ^ n * ‖scatterTerm a ε g n‖) =O[atTop]
      fun n => (τ/t)^n := by
    simp only [div_eq_inv_mul,mul_pow]
    exact (isBigO_refl _ _).mul ho
  refine ⟨t,⟨ht₀,ht₁⟩,geometric_interpolation (fun n => by positivity) he hu hb hC
    (show 0 < t⁻¹*L by positivity)
    (f:=fun n r => t⁻¹ ^ n * ‖woldCoeff a r (scatterTerm a ε g n)‖)
    (by intros; positivity) (fun n r => mul_le_mul_of_nonneg_left
      (coeff_le_norm ha r _) (by positivity)) ?_⟩
  intro n r
  refine (mul_le_mul_of_nonneg_left (h n r) (by positivity : 0 ≤ t⁻¹^n)).trans_eq ?_
  rw [mul_pow]
  ring

theorem tail_bound {E : Type} [NormedAddCommGroup E] [CompleteSpace E] {t : ℝ}
    (ht : t ∈ Set.Ioo (0:ℝ) 1) {v : ℕ → ℝ} (hv : Summable v)
    {x : ℕ → E} (h : ∀ i, ‖x i‖ ≤ t^i * v i) (n : ℕ) :
    ‖(∑' i, x i) - ∑ i ∈ Finset.range n, x i‖ ≤ (∑' i, v i) * t^n := by
  have ht' := ht.1
  have hv' (i) : 0 ≤ v i := nonneg_of_mul_nonneg_right
    ((norm_nonneg _).trans (h i)) (pow_pos ht' i)
  have hb (i) : ‖x i‖ ≤ v i := (h i).trans (mul_le_of_le_one_left (hv' i)
    (pow_le_one₀ ht'.le ht.2.le))
  have hs := Summable.of_norm_bounded hv hb
  rw [← hs.sum_add_tsum_nat_add n,add_sub_cancel_left,mul_comm]
  have ha : Summable (fun i => v (i+n)) := (summable_nat_add_iff n).mpr hv
  have hc (i) : ‖x (i+n)‖ ≤ t^n * v (i+n) :=
    (h _).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one ht'.le ht.2.le (Nat.le_add_left _ _)) (hv' _))
  have hd := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hc (ha.mul_left (t^n))
  refine (norm_tsum_le_tsum_norm hd).trans ((hd.tsum_le_tsum hc (ha.mul_left _)).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (by
    rw [← hv.sum_add_tsum_nat_add n]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hv' i)) (by positivity)


theorem profile_tail (ha : a ∈ Set.Ioo (0:ℝ) 1) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (hg : IsUnitDensity g) (hp : 1 < p) (hgp : MemLp g p unitMeasure)
    (hs : growthFactor (mixLaw ε (Measure.dirac a) g) < √2 * ε) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ n θ,
      ‖woldSum a (orbit (mixLaw ε (Measure.dirac a) g) ε n) θ -
        wave n θ • woldProfile a ε g θ‖ ≤ C * t^n := by
  obtain ⟨t,ht,hw⟩ := weighted_scatter ha hε hg hp hgp hs
  have ht₀ := ht.1
  have ha' := ((supercritical_iff a ε g ha hε hg).mp hs).1
  have hh := seed_summable ha ha'
  have hf := scatter_summable ha hε hg hp hgp hs
  let v := fun i => ∑' r, t⁻¹ ^ i * ‖woldCoeff a r (scatterTerm a ε g i)‖
  have hv : Summable v := hw.prod
  refine ⟨t,ht,∑' i, v i,tsum_nonneg (fun i => tsum_nonneg fun r => by positivity),?_⟩
  intro n θ
  have hb (i) : ‖response a (scatterTerm a ε g) i θ‖ ≤ t^i * v i := by
    unfold v
    rw [tsum_mul_left,inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ ht₀.ne')]
    exact response_bound hf i θ
  have he : wave n (-θ) * wave n θ = 1 := by
    rw [wave,wave,← Complex.exp_add,Complex.ofReal_neg,mul_neg,neg_mul,neg_add_cancel,
      Complex.exp_zero]
  have ho := wold_orbit ha ha' hε hg hh hf n
  rw [← one_mul ‖_ - _‖,← wave_norm n (-θ),← norm_smul,smul_sub,smul_smul,he,one_smul,
    ho.2,profile_response,add_sub_add_left_eq_sub,norm_sub_rev]
  exact tail_bound ht hv hb n

end SpectralPhaseTransitionGeneralizedHermiteLaw
