/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Defs

/-!
# Continuity of normalized solutions of Gram systems
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Use the adjugate to avoid any invertibility requirement at small depths. -/
theorem constrained_adjugate {M : Matrix ι ι ℝ} {a v : ι → ℝ} {r : ℝ}
    (h : M.mulVec a = r • v) (he : dotProduct v a = 1) :
    M.det = r * dotProduct v (M.adjugate.mulVec v) ∧
    ∀ i, M.det * a i = r * (M.adjugate.mulVec v) i := by
  have hh := congrArg (fun x => M.adjugate.mulVec x) h
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul] at hh
  refine ⟨?_, fun i => congrFun hh i⟩
  have ht := congrArg (dotProduct v) hh
  rwa [dotProduct_smul, dotProduct_smul, he, smul_eq_mul, mul_one, smul_eq_mul] at ht

theorem quotient_limit {x y z : ℕ → ℝ} {a b c : ℝ}
    (hy : Tendsto y atTop (𝓝 b)) (hz : Tendsto z atTop (𝓝 c)) (hn : c ≠ 0)
    (he : b = a * c) (hx : ∀ᶠ n in atTop, y n = x n * z n) :
    Tendsto x atTop (𝓝 a) := by
  have hu := hy.div hz hn
  rw [(div_eq_iff hn).mpr he] at hu
  refine hu.congr' ?_
  filter_upwards [hx, hz.eventually_ne hn] with n h hne
  exact (div_eq_iff hne).mpr h

theorem joint_tendsto {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : ℕ → X} {g : ℕ → Y} {x : X} {y : Y} (H : X → Y → Z)
    (h : Continuous fun p : X × Y => H p.1 p.2) (hf : Tendsto f atTop (𝓝 x))
    (hg : Tendsto g atTop (𝓝 y)) : Tendsto (fun n => H (f n) (g n)) atTop (𝓝 (H x y)) :=
  (h.tendsto (x,y)).comp (hf.prodMk_nhds hg)

theorem adjugate_vector_limit {G : ℕ → Matrix ι ι ℝ} {M : Matrix ι ι ℝ}
    {w : ℕ → ι → ℝ} {v : ι → ℝ}
    (hG : Tendsto G atTop (𝓝 M)) (hw : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun n => (G n).adjugate.mulVec (w n)) atTop (𝓝 (M.adjugate.mulVec v)) := by
  have hc : Continuous (fun p : Matrix ι ι ℝ × (ι → ℝ) => p.1.adjugate.mulVec p.2) :=
    continuous_fst.matrix_adjugate.matrix_mulVec continuous_snd
  exact joint_tendsto (fun (A : Matrix ι ι ℝ) (b : ι → ℝ) => A.adjugate.mulVec b) hc hG hw

/-- The multiplier and the coefficients converge together for a moving affine constraint. -/
theorem constrained_limit {G : ℕ → Matrix ι ι ℝ} {M : Matrix ι ι ℝ}
    {x w : ℕ → ι → ℝ} {a v : ι → ℝ} {s : ℕ → ℝ} {r : ℝ}
    (hG : Tendsto G atTop (𝓝 M)) (hw : Tendsto w atTop (𝓝 v))
    (hn : M.det ≠ 0) (h : M.mulVec a = r • v) (he : dotProduct v a = 1)
    (hx : ∀ᶠ n in atTop, (G n).mulVec (x n) = s n • w n ∧ dotProduct (w n) (x n) = 1) :
    Tendsto s atTop (𝓝 r) ∧ ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (a i)) := by
  have hd : Tendsto (fun n => (G n).det) atTop (𝓝 M.det) :=
    (continuous_id.matrix_det.tendsto M).comp hG
  have hv := adjugate_vector_limit hG hw
  have hb : Tendsto (fun n => dotProduct (w n) ((G n).adjugate.mulVec (w n))) atTop
      (𝓝 (dotProduct v (M.adjugate.mulVec v))) :=
    tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp hw i).mul (tendsto_pi_nhds.mp hv i)
  obtain ⟨h1,h2⟩ := constrained_adjugate h he
  have hn' := right_ne_zero_of_mul (ne_of_eq_of_ne h1.symm hn)
  have hs : Tendsto s atTop (𝓝 r) := quotient_limit hd hb hn' h1
    (hx.mono fun _ hnn => (constrained_adjugate hnn.1 hnn.2).1)
  refine ⟨hs, fun i => ?_⟩
  apply quotient_limit (hs.mul (tendsto_pi_nhds.mp hv i)) hd hn
  · exact (h2 i).symm.trans (mul_comm _ _)
  · exact hx.mono fun _ hnn => ((constrained_adjugate hnn.1 hnn.2).2 i).symm.trans (mul_comm _ _)

end SpectralPhaseTransitionGeneralizedHermiteLaw
