/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.PureAtom
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Legendre
public import SpectralPhaseTransitionGeneralizedHermiteLaw.ForestZero

/-!
# The unmixed asymptotic at an arbitrary deterministic cut
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem dimConst_pos (d : ℕ) [NeZero d] : 0 < dimConst d := by
  unfold dimConst
  have hd := NeZero.pos d
  positivity

theorem atom_equivalent (d : ℕ) [NeZero d] {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun D : ℕ => f D / (2 ^ D * (D : ℝ) ^ (-((d : ℝ) - 1) / 2))) atTop
      (𝓝 (dimConst d * c))) :
    f ~[atTop] fun D : ℕ => (d : ℝ) ^ ((d : ℝ) / 2) * c /
      (4 * Real.pi * D) ^ (((d : ℝ) - 1) / 2) * 2 ^ D := by
  apply isEquivalent_of_tendsto_one
  have ht := h.div_const (dimConst d * c)
  rw [div_self (mul_pos (dimConst_pos d) hc).ne'] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with D hD
  simp only [Pi.div_apply,dimConst,neg_div,Real.rpow_neg (by positivity : 0 ≤ (D:ℝ)),
    Real.mul_rpow (by positivity : 0 ≤ 4*Real.pi) (by positivity : 0 ≤ (D:ℝ))]
  field_simp

/-- For the unmixed forest in any positive dimension the multiplier in the
equivalent is the Legendre polynomial evaluated at three, with the four
initial values displayed in Theorem 3(2). -/
theorem pure_atom_legendre (d : ℕ) [NeZero d] (a : ℝ) (ha : a ∈ Set.Ioo 0 1) :
    ((fun D : ℕ => (hsNormSq (forestOp d (Measure.dirac a) D)).toReal) ~[atTop] fun D : ℕ =>
      (d : ℝ) ^ ((d : ℝ) / 2) * (legendrePoly (d - 1)).eval 3 /
        (4 * Real.pi * D) ^ (((d : ℝ) - 1) / 2) * 2 ^ D) ∧
    (legendrePoly 0).eval 3 = 1 ∧ (legendrePoly 1).eval 3 = 3 ∧ (legendrePoly 2).eval 3 = 13 ∧
    (legendrePoly 3).eval 3 = 63 := by
  have he := atomForm_legendre (d-1)
  rw [Nat.sub_add_cancel (NeZero.pos d)] at he
  refine ⟨?_,legendre_three_values⟩
  rw [← he]
  apply atom_equivalent d (atomForm_pos d one_ne_zero)
  simpa only [forestVar,shiftComb_one] using (pure_atom_variance_law d a ha).2 1

end SpectralPhaseTransitionGeneralizedHermiteLaw
