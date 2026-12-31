/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.MeanPower

/-!
# Propagation of geometric errors through coordinate averaging
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

noncomputable section
variable {d : ℕ}

/-- Sum of the geometric remainders in the coordinates. -/
def loss (t : ℝ) (k : Fin d → ℕ) : ℝ := ∑ i, t^(k i)

/-- Contraction of the expected remainder after one axis choice. -/
def lossRate (d : ℕ) (t : ℝ) : ℝ := ((d:ℝ)-1+t)/d

theorem sum_loss (t : ℝ) (k : Fin d → ℕ) :
    ∑ i, loss t (bump k i) = ((d:ℝ)-1+t) * loss t k := by
  unfold loss
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h (i) : t^(bump k i j) = t^(k j) + if j = i then (t-1)*t^(k j) else 0 := by
    unfold bump
    split <;> simp [pow_succ]; ring
  simp_rw [h]
  simp [Finset.sum_add_distrib]
  ring

theorem prod_bump (z : Fin d → ℂ) (k : Fin d → ℕ) (i : Fin d) :
    (∏ j, z j ^ bump k i j) = (∏ j, z j ^ k j) * z i := by
  have h (j) : z j ^ bump k i j = z j ^ k j * (if j = i then z i else 1) := by
    by_cases h : j = i <;> simp [bump,h,pow_succ]
  simp only [h,Finset.prod_mul_distrib]
  simp

variable [NeZero d]

theorem lossRate_mem {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    lossRate d t ∈ Set.Ioo (0:ℝ) 1 := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd' : 0 < (d:ℝ) := by positivity
  exact ⟨div_pos (by linarith [ht.1]) hd',(div_lt_one hd').mpr (by linarith [ht.2])⟩

theorem mean_error {x y : Fin d → ℂ} {K b t : ℝ} (D : ℕ) (k : Fin d → ℕ)
    (h : ∀ i, ‖x i - y i‖ ≤ K * (loss t (bump k i)*lossRate d t^D+b)) :
    ‖(∑ i, x i) / d - (∑ i, y i) / d‖ ≤ K * (loss t k*lossRate d t^(D+1)+b) := by
  rw [← sub_div,← Finset.sum_sub_distrib,norm_div,Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum
    fun i _ => h i)) (by positivity : 0 ≤ (d:ℝ))).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,sum_loss,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ]
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  unfold lossRate
  field_simp

theorem axisMean_power_error {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : (Fin d → ℕ) → ℝ≥0∞} {K b t : ℝ} {z : ℂ} (c : (Fin d → ℕ) → ℂ)
    (hc : ∀ k i, c (bump k i) = c k * z)
    (F : (Fin d → ℕ) → X → ℂ) (Z : Fin d → X → ℂ) (A : X → ℂ)
    (hf : ∀ k, f k ≠ ∞)
    (he : ∀ k, ‖c k * ((f k).toReal : ℂ) - ∫ x, F k x ∂μ‖ ≤ K * (loss t k+b))
    (hm : ∀ k i x, F (bump k i) x = F k x * Z i x)
    (ha : ∀ x, A x = (∑ i, Z i x) / (d:ℂ))
    (hi : ∀ k (n : ℕ), Integrable (fun x => F k x * (A x)^n) μ) (D : ℕ) (k : Fin d → ℕ) :
    ‖c k * z^D * ((axisMean f D k).toReal : ℂ) - ∫ x, F k x * (A x)^D ∂μ‖ ≤
      K * (loss t k * lossRate d t^D + b) := by
  induction D generalizing k with
  | zero => simpa [axisMean] using he k
  | succ D ih =>
    have h := mean_error D k (fun i => ih (bump k i))
    simp_rw [hc,mul_assoc _ z (z^D),← pow_succ' z] at h
    rw [axisMean_succ_complex hf]
    convert h using 3
    · simp only [← mul_assoc,← Finset.mul_sum,pow_succ]
      ring
    · rw [← integral_finsetSum _ (fun i _ => hi (bump k i) D),← integral_div]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      simp only [hm,← Finset.sum_mul,← Finset.mul_sum,ha x,pow_succ]
      ring
end

end SpectralPhaseTransitionGeneralizedHermiteLaw
