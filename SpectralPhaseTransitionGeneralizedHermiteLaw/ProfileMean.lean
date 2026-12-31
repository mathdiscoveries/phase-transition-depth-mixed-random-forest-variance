/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.ProfileTorus
public import SpectralPhaseTransitionGeneralizedHermiteLaw.TensorOverlap

/-!
# A uniform torus approximation to normalized forest overlaps
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

open scoped ComplexConjugate
local notation "Strip" => Lp ℂ 2 stripMeasure
local notation "π" => Real.pi
variable {r : ℕ} {v : ℝ → Strip} {ν : Measure ℝ} [IsProbabilityMeasure ν]
noncomputable section

/-- Product of the coordinate overlaps at prescribed counts. -/
def countPair (ν : Measure ℝ) (k l : Fin (r+1) → ℕ) : ℝ≥0∞ :=
  ∏ i, pairOverlap ν (k i) (l i)

theorem countPair_finite (hν : ∀ᵐ x ∂ν, x ∈ Set.Ioo (0:ℝ) 1)
    (k l : Fin (r+1) → ℕ) : countPair ν k l ≠ ∞ :=
  ENNReal.prod_ne_top fun i _ => by rw [← (strip_overlap hν (k i) (l i)).2]; exact enorm_ne_top

/-- Exponential normalization for prescribed counts. -/
def countsScale (z : ℂ) (k : Fin (r+1) → ℕ) : ℂ := ∏ i, z^(k i)

theorem countsScale_bump (z : ℂ) (k : Fin (r+1) → ℕ) (i) :
    countsScale z (bump k i) = countsScale z k * z := prod_bump (fun _ => z) k i

theorem profile_mean (hν : ∀ᵐ x ∂ν, x ∈ Set.Ioo (0:ℝ) 1)
    (hv : Continuous v) {K t : ℝ} {z : ℂ}
    (h : ∀ k l : Fin (r+1) → ℕ,
      ‖countsScale z k * countsScale z l * ((countPair ν k l).toReal:ℂ) -
        ∫ p, jointProfile v k l p ∂torusMeasure r‖ ≤ K * (loss t k + loss t l)) (D E : ℕ) :
    ‖z^E * z^D * (hsInner (forestOp (r+1) ν D) (forestOp (r+1) ν E) : ℂ) -
      ∫ p, jointProfile v 0 0 p * conj (phaseMean p)^E * phaseMean p^D ∂torusMeasure r‖ ≤
      K * (((r+1:ℕ):ℝ)*lossRate (r+1) t^D + ((r+1:ℕ):ℝ)*lossRate (r+1) t^E) := by
  have hz : countsScale z (0 : Fin (r+1) → ℕ) = 1 := by simp [countsScale]
  have hl : loss t (0 : Fin (r+1) → ℕ) = ((r+1:ℕ):ℝ) := by simp [loss]
  have h1 (k : Fin (r+1) → ℕ) :
      ‖(countsScale z k * z^E) * ((axisMean (countPair ν k) E 0).toReal:ℂ) -
        ∫ p, jointProfile v k 0 p * conj (phaseMean p)^E ∂torusMeasure r‖ ≤
        K * (loss t k + ((r+1:ℕ):ℝ)*lossRate (r+1) t^E) := by
    rw [add_comm (loss t k)]
    have he := axisMean_power_error (μ:=torusMeasure r) (z:=z) (K:=K) (t:=t) (b:=loss t k)
      (fun l => countsScale z k * countsScale z l)
      (fun l i => by rw [countsScale_bump,mul_assoc])
      (jointProfile v k) (fun i p => conj (wave 1 (angles p i))) (fun p => conj (phaseMean p))
      (countPair_finite hν k) (fun l => by rw [add_comm]; exact h k l)
      (jointProfile_right k) (fun p => by rw [phaseMean,map_div₀,map_sum,map_natCast])
      (fun l n => torus_integrable ((jointProfile_continuous hv k l).mul
        ((Complex.continuous_conj.comp phaseMean_continuous).pow n))) E 0
    simpa only [hz,mul_one,hl] using he
  have he := axisMean_power_error (μ:=torusMeasure r) (z:=z) (K:=K) (t:=t)
    (b:=((r+1:ℕ):ℝ)*lossRate (r+1) t^E)
    (fun k => countsScale z k * z^E)
    (fun k i => by rw [countsScale_bump,mul_right_comm])
    (fun k p => jointProfile v k 0 p * conj (phaseMean p)^E)
    (fun i p => wave 1 (angles p i)) phaseMean
    (fun k => axisMean_finite (countPair_finite hν k) E 0) h1
    (fun k i p => by rw [jointProfile_left,mul_right_comm]) (fun _ => rfl)
    (fun k n => torus_integrable (((jointProfile_continuous hv k 0).mul
      ((Complex.continuous_conj.comp phaseMean_continuous).pow E)).mul
      (phaseMean_continuous.pow n))) D 0
  rw [hz,one_mul,hl] at he
  rw [← ENNReal.toReal_ofReal (forest_overlap_nonneg hν D E),forest_overlap hν]
  exact he

theorem profile_overlap (r : ℕ) {a ε : ℝ} {g : ℝ → ℝ} {p : ℝ≥0∞}
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (hg : IsUnitDensity g) (hp : 1 < p) (hgp : MemLp g p unitMeasure)
    (hν : ν = mixLaw ε (Measure.dirac a) g) (hs : growthFactor ν < √2 * ε) :
    ∃ q ∈ Set.Ioo (0:ℝ) 1, ∃ K : ℝ, ∀ D E : ℕ,
      ‖(((√2*ε)⁻¹:ℝ):ℂ)^E * (((√2*ε)⁻¹:ℝ):ℂ)^D *
          (hsInner (forestOp (r+1) ν D) (forestOp (r+1) ν E) : ℂ) -
        ∫ x, jointProfile (woldProfile a ε g) 0 0 x * conj (phaseMean x)^E *
          phaseMean x^D ∂torusMeasure r‖ ≤ K * (q^D + q^E) := by
  subst ν
  obtain ⟨t,ht,B,hB,h⟩ := profile_pair ha hε hg hp hgp hs
  have ha' := ((supercritical_iff a ε g ha hε hg).mp hs).1
  obtain ⟨hv,hper,_⟩ := profile_regular ha ha' (seed_summable ha ha')
    (scatter_summable ha hε hg hp hgp hs)
  refine ⟨_,lossRate_mem (d:=r+1) ht,(3*B)^(r+1)*((r+1:ℕ):ℝ),fun D E => ?_⟩
  rw [mul_assoc ((3*B)^(r+1)),mul_add]
  refine profile_mean (mixed_atom_ae ha ε g) hv ?_ D E
  intro k l
  simpa only [scaledPair,Finset.prod_mul_distrib,countsScale,countPair,ENNReal.toReal_prod,
    Complex.ofReal_prod] using jointProfile_error hv hper ht hB h k l

end

end SpectralPhaseTransitionGeneralizedHermiteLaw
