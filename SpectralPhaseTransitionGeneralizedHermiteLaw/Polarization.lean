/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.KernelNorm

/-!
# Polarization of square-integrable integral kernels
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  [SecondCountableTopology (Lp ℝ 2 μ)] {K L : X → X → ℝ}
  {T S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

theorem hsInner_kernel (hK : MemLp (fun p : X × X => K p.1 p.2) 2 (μ.prod μ))
    (hT : ∀ h, T h =ᵐ[μ] fun x => ∫ y, K x y * h y ∂μ)
    (hL : MemLp (fun p : X × X => L p.1 p.2) 2 (μ.prod μ))
    (hS : ∀ h, S h =ᵐ[μ] fun x => ∫ y, L x y * h y ∂μ) :
    hsInner T S = ∫ p, K p.1 p.2 * L p.1 p.2 ∂μ.prod μ := by
  have ha (h : Lp ℝ 2 μ) : (T+S) h =ᵐ[μ] fun x => ∫ y, (K x y + L x y) * h y ∂μ := by
    refine (Lp.coeFn_add (T h) (S h)).trans ?_
    filter_upwards [hT h,hS h,kernel_rows hK,kernel_rows hL] with x ht hs hk hl
    simp only [Pi.add_apply,ht,hs,add_mul]
    exact (integral_add (hk.integrable_mul (Lp.memLp h)) (hl.integrable_mul (Lp.memLp h))).symm
  have hb (h : Lp ℝ 2 μ) : (T-S) h =ᵐ[μ] fun x => ∫ y, (K x y - L x y) * h y ∂μ := by
    refine (Lp.coeFn_sub (T h) (S h)).trans ?_
    filter_upwards [hT h,hS h,kernel_rows hK,kernel_rows hL] with x ht hs hk hl
    simp only [Pi.sub_apply,ht,hs,sub_mul]
    exact (integral_sub (hk.integrable_mul (Lp.memLp h)) (hl.integrable_mul (Lp.memLp h))).symm
  rw [hsInner,hsNormSq_kernel (K:=fun x y => K x y + L x y) (hK.add hL) ha,
    hsNormSq_kernel (K:=fun x y => K x y - L x y) (hK.sub hL) hb,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have h₁ : Integrable (fun p : X × X => (K p.1 p.2 + L p.1 p.2)^2) (μ.prod μ) :=
    (hK.add hL).integrable_sq
  have h₂ : Integrable (fun p : X × X => (K p.1 p.2 - L p.1 p.2)^2) (μ.prod μ) :=
    (hK.sub hL).integrable_sq
  rw [← integral_sub h₁ h₂,← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun p => by ring)

end SpectralPhaseTransitionGeneralizedHermiteLaw
