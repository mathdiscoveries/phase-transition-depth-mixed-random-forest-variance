/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.HermiteGram

/-!
# Real parts of products of imaginary powers in the limiting Gram matrix
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


open scoped ComplexConjugate

/-- The real component of the product of the two root factors. -/
noncomputable def phaseProduct (m i j : ℕ) (z : ℂ) : ℝ :=
  (conj (z^(m+i)) * z^(m+j)).re

theorem imaginary_power (ν : Measure ℝ) (x : ℝ) (i : ℕ) :
    ((↑(√(gapConst ν) * x) : ℂ) * Complex.I)^i =
      ↑(phaseScale ν i * x^i) * Complex.I^(i%2) := by
  have h : Complex.I^i = (-1 : ℂ)^(i/2) * Complex.I^(i%2) := by
    calc
      _ = Complex.I^(2*(i/2) + i%2) := by rw [Nat.div_add_mod]
      _ = _ := by rw [pow_add,pow_mul,Complex.I_sq]
  rw [mul_pow,h,phaseScale]
  push_cast
  ring

theorem parity_product (ν : Measure ℝ) (hc : 0 < gapConst ν) (x : ℝ) (m i j : ℕ) :
    phaseProduct m i j (↑(√(gapConst ν) * x) * Complex.I) =
      (if i%2 = j%2 then gapConst ν ^ m * phaseScale ν i * phaseScale ν j else 0) *
        x^(j+i+2*m) := by
  let z := (↑(√(gapConst ν) * x) : ℂ) * Complex.I
  have hz : conj (z^m) * z^m = ↑(gapConst ν ^ m * x^(2*m)) := by
    rw [map_pow,← mul_pow,show conj z * z = ↑(gapConst ν * x^2) by
      unfold z
      rw [map_mul,Complex.conj_ofReal,Complex.conj_I, show ∀ a : ℂ,
        a * -Complex.I * (a * Complex.I) = a^2 from fun a => by
          linear_combination -a^2 * Complex.I_sq,← Complex.ofReal_pow,mul_pow,Real.sq_sqrt hc.le]]
    rw [← Complex.ofReal_pow,mul_pow,pow_mul]
  have h : conj (z^(m+i)) * z^(m+j) = ↑(gapConst ν ^ m * x^(2*m)) * (conj (z^i) * z^j) := by
    rw [pow_add,pow_add,map_mul,← hz]
    ring
  rw [phaseProduct,h]
  unfold z
  rw [imaginary_power ν x i,imaginary_power ν x j,map_mul,Complex.conj_ofReal]
  have hi : i%2 = 0 ∨ i%2 = 1 := by omega
  have hj : j%2 = 0 ∨ j%2 = 1 := by omega
  rcases hi with hi|hi <;> rcases hj with hj|hj <;>
    simp [-Complex.ofReal_pow,-Complex.ofReal_mul,hi,hj,Complex.mul_re,Complex.mul_im,pow_add] <;> ring

theorem hermiteGram_entry (ν : Measure ℝ) (k m : ℕ) (i j : Fin (k+1)) :
    hermiteGram ν k m i j =
      (if i.val%2 = j.val%2 then gapConst ν ^ m * phaseScale ν i * phaseScale ν j else 0) /
        √(2 * Real.pi) * (∫ x : ℝ, Real.exp (-x^2/2) * x^(j.val+i.val+2*m)) := by
  simp only [hermiteGram,Matrix.of_apply]
  have he (x : ℝ) : x^j.val * x^i.val * (x^(2*m) * Real.exp (-x^2/2)) =
      Real.exp (-x^2/2) * x^(j.val+i.val+2*m) := by rw [pow_add,pow_add]; ring
  simp_rw [he]
  split_ifs with h
  · ring
  · have ho : Odd (j.val+i.val+2*m) := by rw [Nat.odd_iff]; omega
    simp_rw [mul_comm (Real.exp _) (_ ^ _),gaussian_odd_moment ho]
    ring


end SpectralPhaseTransitionGeneralizedHermiteLaw
