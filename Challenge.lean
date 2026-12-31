/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.ProductMeasure

/-!
# Spectral phase transition and generalized Hermite law for depth-mixed random forests

This file states the results. Every proof here is a placeholder; the proofs are in the library
`SpectralPhaseTransitionGeneralizedHermiteLaw`. The definitions come first and are repeated word for word
in `Defs.lean` of that library. Theorems 1 to 3 and their parts are numbered here as in
`sources/target.md`.
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-! ## Conventions

A split law is a probability measure `ν` on `ℝ` with `ν (0, 1) = 1`. The dimension `d` is a natural
number with `d ≠ 0`, written `[NeZero d]`. The space `L²([0,1]^d)` is taken with real scalars, because
the forest operators and the noise are real; the spaces `L²(0,1)` and `L²((0,1) × ℝ)` of the transfer
operators are taken with complex scalars. Spectral radii are elements of `[0, ∞]`. -/

/-- Lebesgue measure on the open interval `(0, 1)`. -/
noncomputable def unitMeasure : Measure ℝ := volume.restrict (Set.Ioo 0 1)

/-- Lebesgue measure on the cube `(0, 1)^d`. The boundary of `[0, 1]^d` is a null set, so
`Lp ℝ 2 (cube d)` is `L²([0, 1]^d)`. -/
noncomputable def cube (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi fun _ => unitMeasure

open Classical in
/-- The element of `L²(μ)` given by a square-integrable function, and `0` for any other function. -/
noncomputable def classOf.{u, v} {X : Type u} [MeasurableSpace X] {F : Type v} [NormedAddCommGroup F]
    (μ : Measure X) (f : X → F) : Lp F 2 μ :=
  if h : MemLp f 2 μ then h.toLp f else 0

open Classical in
/-- The bounded linear operator with the values `F x`, and `0` if no bounded linear operator has these
values. `forest_operator_setup` and `transfer_operator_setup` show that it has the intended values
wherever it is used below. -/
noncomputable def clmOf.{u, v} (𝕜 : Type u) [RCLike 𝕜] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (F : E → E) : E →L[𝕜] E :=
  if h : ∃ T : E →L[𝕜] E, ∀ x, T x = F x then h.choose else 0

/-! ## The random partition tree and the forest operators

A node of the infinite binary tree is a list of Booleans, the latest step first: the root is `[]` and
the two children of `w` are `false :: w` and `true :: w`. A sample `ω` gives each node `w` its split
`ω w = (J, V)`, a coordinate and a relative cut position. A box is the pair of its lowest and its highest
corner. -/

/-- The child of the box `B` on one side of the split `c = (J, V)`. The cut in coordinate `J` is at
`a_J + V (b_J - a_J)`. The side `false` is the part below the cut and the side `true` the part above. -/
noncomputable def cutBox {d : ℕ} (side : Bool) (c : Fin d × ℝ) (B : (Fin d → ℝ) × (Fin d → ℝ)) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  if side then (Function.update B.1 c.1 (B.1 c.1 + c.2 * (B.2 c.1 - B.1 c.1)), B.2)
  else (B.1, Function.update B.2 c.1 (B.1 c.1 + c.2 * (B.2 c.1 - B.1 c.1)))

/-- The box of a node: the unit cube at the root, and at each later node a child of its parent's box. -/
noncomputable def nodeBox {d : ℕ} (ω : List Bool → Fin d × ℝ) :
    List Bool → (Fin d → ℝ) × (Fin d → ℝ)
  | [] => (fun _ => 0, fun _ => 1)
  | b :: w => cutBox b (ω w) (nodeBox ω w)

/-- The open box of the node `w`. The leaves of the depth-`D` tree are the boxes of the `2^D` nodes
of length `D`. They cover the cube up to the null set of their boundaries. -/
def leaf {d : ℕ} (ω : List Bool → Fin d × ℝ) (w : List Bool) : Set (Fin d → ℝ) :=
  Set.univ.pi fun j => Set.Ioo ((nodeBox ω w).1 j) ((nodeBox ω w).2 j)

/-- The square-integrable functions that are almost everywhere constant on each leaf of the depth-`D`
tree. -/
def leafConstant {d : ℕ} (ω : List Bool → Fin d × ℝ) (D : ℕ) : Set (Lp ℝ 2 (cube d)) :=
  {f | ∀ w : List Bool, w.length = D → ∃ c : ℝ, ∀ᵐ x ∂cube d, x ∈ leaf ω w → f x = c}

/-- The orthogonal projection of `L²([0,1]^d)` onto the functions constant on each leaf of the depth-`D`
tree. The set `leafConstant ω D` is already a closed linear subspace, so its span and the closure of the
span add nothing to it. -/
noncomputable def leafProj {d : ℕ} (ω : List Bool → Fin d × ℝ) (D : ℕ) :
    Lp ℝ 2 (cube d) →L[ℝ] Lp ℝ 2 (cube d) :=
  (Submodule.span ℝ (leafConstant ω D)).topologicalClosure.starProjection

/-- The law of the split at one node: a uniform coordinate and an independent cut position of law `ν`. -/
noncomputable def nodeLaw (d : ℕ) [NeZero d] (ν : Measure ℝ) : Measure (Fin d × ℝ) :=
  (uniformOn (Set.univ : Set (Fin d))).prod ν

instance instIsProbabilityMeasureNodeLaw (d : ℕ) [NeZero d] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (nodeLaw d ν) :=
  Measure.prod.instIsProbabilityMeasure (uniformOn (Set.univ : Set (Fin d))) ν

/-- The law of the tree: independent splits of law `nodeLaw d ν` at all nodes. -/
noncomputable def treeLaw (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measure (List Bool → Fin d × ℝ) :=
  Measure.infinitePi fun _ => nodeLaw d ν

/-- The forest operator `T_D = 𝔼[Π_{𝒯_D}]`, whose value at `h` is the mean of `Π_{𝒯_D} h`. -/
noncomputable def forestOp (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν] (D : ℕ) :
    Lp ℝ 2 (cube d) →L[ℝ] Lp ℝ 2 (cube d) :=
  clmOf ℝ fun h => ∫ ω, leafProj ω D h ∂treeLaw d ν

/-- `P(S) T_D = ∑_j p_j T_{D+j}` for a real polynomial `P = ∑_j p_j z^j`. -/
noncomputable def shiftComb (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν] (D : ℕ)
    (P : ℝ[X]) : Lp ℝ 2 (cube d) →L[ℝ] Lp ℝ 2 (cube d) :=
  ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • forestOp d ν (D + j)

/-- The squared Hilbert–Schmidt norm of a bounded operator, in `[0, ∞]`: the supremum of `∑ ‖T e‖²`
over the finite orthonormal sets. It equals the sum over any orthonormal basis. -/
noncomputable def hsNormSq.{u} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) : ℝ≥0∞ :=
  ⨆ (s : Finset E) (_ : Orthonormal ℝ (fun e : s => (e : E))), ∑ e ∈ s, ‖T e‖ₑ ^ 2

/-- The Hilbert–Schmidt inner product, from the norm by polarization. -/
noncomputable def hsInner.{u} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S T : E →L[ℝ] E) : ℝ :=
  ((hsNormSq (S + T)).toReal - (hsNormSq (S - T)).toReal) / 4

/-- `‖P(S) T_D‖²_HS` as a real number. It is finite by `forest_operator_setup`. -/
noncomputable def forestVar (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν] (D : ℕ)
    (P : ℝ[X]) : ℝ :=
  (hsNormSq (shiftComb d ν D P)).toReal

/-- Gaussian white noise on a real Hilbert space `E`: `W h` is centred Gaussian with variance `‖h‖²` for
every `h`, and `W` is almost surely linear in each linear combination. -/
def IsWhiteNoise.{u, v} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Type v}
    [MeasurableSpace Ω] (P : Measure Ω) (W : E → Ω → ℝ) : Prop :=
  (∀ h, HasLaw (W h) (gaussianReal 0 (‖h‖₊ ^ 2)) P) ∧
    ∀ (a b : ℝ) (h h' : E), W (a • h + b • h') =ᵐ[P] fun ω => a * W h ω + b * W h' ω

/-! ## Minimization over depth-mixing polynomials -/

/-- The real polynomials `q` with `deg q ≤ k` and `q(1) = 1`. -/
def admissible (k : ℕ) : Set ℝ[X] := {q | q.natDegree ≤ k ∧ q.eval 1 = 1}

/-- The infimum of `Q(H q)` over the admissible `q`. In every use below it is attained. -/
noncomputable def mixMin (Q : ℝ[X] → ℝ) (H : ℝ[X]) (k : ℕ) : ℝ :=
  sInf ((fun q => Q (H * q)) '' admissible k)

/-- `q` is admissible and minimizes `Q(H q)` over the admissible polynomials. -/
def IsMixMinimizer (Q : ℝ[X] → ℝ) (H : ℝ[X]) (k : ℕ) (q : ℝ[X]) : Prop :=
  q ∈ admissible k ∧ ∀ p ∈ admissible k, Q (H * q) ≤ Q (H * p)

/-- `V_{D,k}(H)`, the least value of `‖(H q)(S) T_D‖²_HS` over the admissible `q`. -/
noncomputable def depthVar (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν] (D k : ℕ)
    (H : ℝ[X]) : ℝ :=
  mixMin (forestVar d ν D) H k

/-! ## Transfer operators on `L²(0,1)` -/

/-- The integrand of `(U_t[m] h)(x)` at the cut position `v`. -/
noncomputable def branchValue (t : ℝ) (h : ℝ → ℂ) (x v : ℝ) : ℂ :=
  (if x < v then (v : ℂ) ^ (-(1 / 2) + Complex.I * t : ℂ) * h (x / v) else 0) +
    (if v < x then ((1 - v : ℝ) : ℂ) ^ (-(1 / 2) + Complex.I * t : ℂ) * h ((x - v) / (1 - v)) else 0)

/-- The transfer operator `U_t[m]` on `L²(0,1)` of a finite measure `m` on `(0,1)`. -/
noncomputable def transferOp (t : ℝ) (m : Measure ℝ) :
    Lp ℂ 2 unitMeasure →L[ℂ] Lp ℂ 2 unitMeasure :=
  clmOf ℂ fun h => classOf unitMeasure fun x => ∫ v, branchValue t h x v ∂m

/-- `r_s`, the spectral radius of `U_0[ν_s]`, where `ν_s` is the part of `ν` singular to Lebesgue
measure. -/
noncomputable def singularRadius (ν : Measure ℝ) : ℝ≥0∞ :=
  spectralRadius ℂ (transferOp 0 (ν.singularPart volume))

/-- `∫ f dv` for the Lebesgue decomposition `ν = ν_s + f dv`: the mass of the absolutely continuous
part. -/
noncomputable def acMass (ν : Measure ℝ) : ℝ≥0∞ := ∫⁻ v, ν.rnDeriv volume v

/-- The spectrum of the image of `T` in the Calkin algebra: the `z` for which `z - T` has no two-sided
inverse modulo compact operators. -/
def essSpectrum.{u} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E) : Set ℂ :=
  {z | ¬ ∃ S : E →L[ℂ] E, IsCompactOperator (S * (z • 1 - T) - 1 : E →L[ℂ] E) ∧
    IsCompactOperator ((z • 1 - T) * S - 1 : E →L[ℂ] E)}

/-- The essential spectral radius: the supremum of `‖z‖` over `essSpectrum T`. -/
noncomputable def essRadius.{u} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) : ℝ≥0∞ :=
  ⨆ z ∈ essSpectrum T, (‖z‖₊ : ℝ≥0∞)

/-! ## The tilted law, its moments and the stationary law -/

/-- The growth factor `A = ∫ (√v + √(1-v)) ν(dv)`. -/
noncomputable def growthFactor (ν : Measure ℝ) : ℝ := ∫ v, (√v + √(1 - v)) ∂ν

/-- The tilted law `ℙ_*` of the pair `(B, L)`: with density `√v / A` the pair `(0, v)`, and with density
`√(1-v) / A` the pair `(v, 1-v)`, for `v` under `ν`. -/
noncomputable def tiltedLaw (ν : Measure ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (growthFactor ν)⁻¹ •
    ((ν.withDensity fun v => ENNReal.ofReal √v).map (fun v => ((0 : ℝ), v)) +
      (ν.withDensity fun v => ENNReal.ofReal √(1 - v)).map (fun v => (v, 1 - v)))

/-- `μ = 𝔼_*[-log L]`. -/
noncomputable def meanLog (ν : Measure ℝ) : ℝ := ∫ p, -Real.log p.2 ∂tiltedLaw ν

/-- `v = Var_*(-log L)`. -/
noncomputable def varLog (ν : Measure ℝ) : ℝ := Var[fun p => -Real.log p.2; tiltedLaw ν]

/-- `Σ = Cov_*((-log L) e_J)`, where `J` is uniform on the `d` coordinates and independent of
`(B, L)`. -/
noncomputable def covMatrix (d : ℕ) [NeZero d] (ν : Measure ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    cov[fun p => if p.2 = i then -Real.log p.1.2 else 0,
      fun p => if p.2 = j then -Real.log p.1.2 else 0;
      (tiltedLaw ν).prod (uniformOn (Set.univ : Set (Fin d)))]

/-- `C = A² μ² / (2 v (A - 1)²)`. -/
noncomputable def gapConst (ν : Measure ℝ) : ℝ :=
  growthFactor ν ^ 2 * meanLog ν ^ 2 / (2 * varLog ν * (growthFactor ν - 1) ^ 2)

/-- `μ'` is a probability measure on `[0,1]` that solves `X = B + L X'` in law, with `X'` distributed as
`X` and independent of `(B, L)`. -/
def IsStationary (ν μ' : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ' ∧ μ' (Set.Icc 0 1) = 1 ∧
    ((tiltedLaw ν).prod μ').map (fun p => p.1.1 + p.1.2 * p.2) = μ'

open Classical in
/-- The stationary law `μ_*`. It exists and is unique by `tilted_law_setup`. -/
noncomputable def stationaryLaw (ν : Measure ℝ) : Measure ℝ :=
  if h : ∃ μ', IsStationary ν μ' then h.choose else 0

/-- The Radon–Nikodym derivative, with respect to Lebesgue measure, of the absolutely continuous part of the
stationary law, as a real number. Under the hypotheses of `gap_stationary_density` it represents the whole
stationary law and is its Lebesgue density `ρ`. -/
noncomputable def statDensity (ν : Measure ℝ) (x : ℝ) : ℝ :=
  ((stationaryLaw ν).rnDeriv volume x).toReal

/-- The real integral of `statDensity ν ^ 2` over `(0,1)`. Under the hypotheses of `gap_stationary_density`
it equals `‖ρ‖₂²`. If the square is not integrable, Lean gives it the value `0`. -/
noncomputable def densitySq (ν : Measure ℝ) : ℝ := ∫ x, statDensity ν x ^ 2 ∂unitMeasure

/-! ## Generalized Hermite constants and polynomials -/

/-- `γ_{k,m} = 2^{k+m} π^{-1/2} ⌊k/2⌋! Γ(⌈k/2⌉ + m + 1/2)`. -/
noncomputable def hermiteConst (k m : ℕ) : ℝ :=
  2 ^ (k + m) / √Real.pi * (k / 2)! * Real.Gamma (((k + 1) / 2 : ℕ) + m + 1 / 2)

/-- The binomial coefficient `x (x - 1) ⋯ (x - n + 1) / n!` of a real number `x`. -/
noncomputable def realChoose (x : ℝ) (n : ℕ) : ℝ := (∏ i ∈ Finset.range n, (x - i)) / n !

/-- The generalized Laguerre polynomial `L_r^{(α)}`. -/
noncomputable def laguerre (r : ℕ) (α : ℝ) : ℝ[X] :=
  ∑ s ∈ Finset.range (r + 1), C ((-1) ^ s * realChoose (r + α) (r - s) / s !) * X ^ s

/-- The generalized Hermite polynomial `P_{k,m}`: `(-2)^r r! L_r^{(m-1/2)}(x²/2)` for `k = 2r` and
`(-2)^r r! x L_r^{(m+1/2)}(x²/2)` for `k = 2r + 1`. -/
noncomputable def genHermite (k m : ℕ) : ℝ[X] :=
  if k % 2 = 0 then
    C ((-2) ^ (k / 2) * ((k / 2)! : ℝ)) * (laguerre (k / 2) (m - 1 / 2)).comp (C (1 / 2) * X ^ 2)
  else
    C ((-2) ^ (k / 2) * ((k / 2)! : ℝ)) * X * (laguerre (k / 2) (m + 1 / 2)).comp (C (1 / 2) * X ^ 2)

/-- The polynomial `(z - A) / (1 - A)`. -/
noncomputable def rootFactor (A : ℝ) : ℝ[X] := C (1 - A)⁻¹ * (X - C A)

/-- `(1 - A)^m H^{(m)}(A) / m!`, where `m` is the multiplicity of `A` as a root of `H`. -/
noncomputable def leadValue (A : ℝ) (H : ℝ[X]) : ℝ :=
  (1 - A) ^ H.rootMultiplicity A * (derivative^[H.rootMultiplicity A] H).eval A /
    (H.rootMultiplicity A)!

/-- The limit `a_{∞,j}` of the rescaled coefficients of the optimal polynomial. -/
noncomputable def limitCoeff (ν : Measure ℝ) (k m j : ℕ) : ℝ :=
  if j % 2 = k % 2 then
    (-1) ^ ((k - j) / 2) * gapConst ν ^ ((k - j) / 2) * (genHermite k m).coeff j
  else 0

/-! ## Mixtures with a density -/

/-- `g` is a probability density on `(0,1)`. -/
def IsUnitDensity (g : ℝ → ℝ) : Prop :=
  Integrable g unitMeasure ∧ (∀ᵐ v ∂unitMeasure, 0 ≤ g v) ∧ ∫ v, g v ∂unitMeasure = 1

/-- The measure `g dv` on `(0,1)`. -/
noncomputable def densityLaw (g : ℝ → ℝ) : Measure ℝ :=
  unitMeasure.withDensity fun v => ENNReal.ofReal (g v)

/-- The mixture `ε κ + (1 - ε) g dv`. -/
noncomputable def mixLaw (ε : ℝ) (κ : Measure ℝ) (g : ℝ → ℝ) : Measure ℝ :=
  ENNReal.ofReal ε • κ + ENNReal.ofReal (1 - ε) • densityLaw g

/-- The symmetric two-atom law `(δ_a + δ_{1-a}) / 2`. -/
noncomputable def mirrorLaw (a : ℝ) : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac a + Measure.dirac (1 - a))

/-- The threshold `ε_c = A_g / (A_g + √2 - √a - √(1-a))`, with `A_g = ∫ (√v + √(1-v)) g(v) dv`. -/
noncomputable def criticalWeight (a : ℝ) (g : ℝ → ℝ) : ℝ :=
  growthFactor (densityLaw g) / (growthFactor (densityLaw g) + √2 - √a - √(1 - a))

/-! ## The log-gap half-strip and the Wold profile -/

/-- Lebesgue measure on `Ω = (0,1) × ℝ`. -/
noncomputable def stripMeasure : Measure (ℝ × ℝ) := unitMeasure.prod volume

/-- The value of `U_v g` at the point `p = (x, s)`. -/
noncomputable def stripValue (g : ℝ × ℝ → ℂ) (p : ℝ × ℝ) (v : ℝ) : ℂ :=
  (if p.1 < v then (((√v)⁻¹ : ℝ) : ℂ) * g (p.1 / v, p.2 + Real.log v) else 0) +
    (if v < p.1 then
      (((√(1 - v))⁻¹ : ℝ) : ℂ) * g ((p.1 - v) / (1 - v), p.2 + Real.log (1 - v)) else 0)

/-- The operator `∫ U_v m(dv)` on `L²(Ω)` of a finite measure `m` on `(0,1)`. For `m = δ_v` it is `U_v`,
and for `m = ν` it is `U`. -/
noncomputable def stripOp (m : Measure ℝ) : Lp ℂ 2 stripMeasure →L[ℂ] Lp ℂ 2 stripMeasure :=
  clmOf ℂ fun g => classOf stripMeasure fun p => ∫ v, stripValue g p v ∂m

open Classical in
/-- `g_0(x, s) = √2 e^{-s/2}` where `s > 0` and `x + e^{-s} < 1`, and `0` elsewhere. -/
noncomputable def gapSeed : Lp ℂ 2 stripMeasure :=
  classOf stripMeasure fun p =>
    if 0 < p.2 ∧ p.1 + Real.exp (-p.2) < 1 then ((√2 * Real.exp (-p.2 / 2) : ℝ) : ℂ) else 0

/-- `V_a = U_a / √2`. -/
noncomputable def shiftV (a : ℝ) : Lp ℂ 2 stripMeasure →L[ℂ] Lp ℂ 2 stripMeasure :=
  (((√2)⁻¹ : ℝ) : ℂ) • stripOp (Measure.dirac a)

/-- The Wold coefficient `W_⊥ V_a^{*r} h`, where `W_⊥ = 1 - V_a V_a^*`. -/
noncomputable def woldCoeff (a : ℝ) (r : ℕ) (h : Lp ℂ 2 stripMeasure) : Lp ℂ 2 stripMeasure :=
  (1 - shiftV a * (shiftV a).adjoint) (((shiftV a).adjoint ^ r) h)

/-- The pointwise sum `∑_r e^{irθ} W_⊥ V_a^{*r} h` at the angle `θ`. It is an unconditional sum, and Lean gives
it the value `0` if the family is not summable. Let `0 < a < 1` and `a ≠ 1/2`. For a general `h` the Wold
transform `ĥ` is an `L²` boundary value on the circle, which this sum need not give: if the coefficients are
`u / (r + 1)` for a fixed nonzero `u` in `ker V_a^*`, the family is summable at no `θ`. If the norms of the
coefficients are summable, as for the vectors in `supercritical_scattering`, the sum is `ĥ(e^{iθ})`. -/
noncomputable def woldSum (a : ℝ) (h : Lp ℂ 2 stripMeasure) (θ : ℝ) : Lp ℂ 2 stripMeasure :=
  ∑' r : ℕ, Complex.exp (r * θ * Complex.I) • woldCoeff a r h

/-- `F̃ Ũ^n g_0` for `ν = ε δ_a + (1 - ε) g dv`, with `Ũ = U / (√2 ε)` and
`F̃ = (1 - ε) / (√2 ε) ∫ U_v g(v) dv`. -/
noncomputable def scatterTerm (a ε : ℝ) (g : ℝ → ℝ) (n : ℕ) : Lp ℂ 2 stripMeasure :=
  ((((1 - ε) / (√2 * ε) : ℝ) : ℂ) • stripOp (densityLaw g))
    ((((((√2 * ε)⁻¹ : ℝ) : ℂ) • stripOp (mixLaw ε (Measure.dirac a) g)) ^ n) gapSeed)

/-- The Wold scattering profile
`Φ_∞(e^{iθ}) = ĝ_0(e^{iθ}) + ∑_n e^{-i(n+1)θ} (F̃ Ũ^n g_0)^(e^{iθ})`. -/
noncomputable def woldProfile (a ε : ℝ) (g : ℝ → ℝ) (θ : ℝ) : Lp ℂ 2 stripMeasure :=
  woldSum a gapSeed θ +
    ∑' n : ℕ, Complex.exp (-((n + 1) * θ * Complex.I)) • woldSum a (scatterTerm a ε g n) θ

/-- `∫_{-π}^{π} |P(R e^{iθ})|² w(θ) dθ / 2π`. -/
noncomputable def circleForm (R : ℝ) (w : ℝ → ℝ) (P : ℝ[X]) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ θ in (-Real.pi)..Real.pi, ‖aeval ((R : ℂ) * Complex.exp (θ * Complex.I)) P‖ ^ 2 * w θ

/-- The limit form of the supercritical phase in dimension `d`: the radius is `√2 ε` and the weight
is `‖Φ_∞(e^{iθ})‖^{2d}`. -/
noncomputable def superForm (d : ℕ) (a ε : ℝ) (g : ℝ → ℝ) : ℝ[X] → ℝ :=
  circleForm (√2 * ε) fun θ => ‖woldProfile a ε g θ‖ ^ (2 * d)

/-- The limit form for a pure atom in dimension `d`: the radius is `√2` and the weight is
`(3 - 2√2 cos θ)^{-d}`. -/
noncomputable def atomForm (d : ℕ) : ℝ[X] → ℝ :=
  circleForm √2 fun θ => ((3 - 2 * √2 * Real.cos θ) ^ d)⁻¹

/-- `d^{d/2} / (4π)^{(d-1)/2}`. -/
noncomputable def dimConst (d : ℕ) : ℝ :=
  (d : ℝ) ^ ((d : ℝ) / 2) / (4 * Real.pi) ^ (((d : ℝ) - 1) / 2)

/-- The Legendre polynomial `P_n`, by Rodrigues' formula. -/
noncomputable def legendrePoly (n : ℕ) : ℝ[X] :=
  C ((2 ^ n * (n ! : ℝ))⁻¹) * derivative^[n] ((X ^ 2 - 1) ^ n)

/-! ## The objects of the setup are well defined -/

/-- **Forest operators.** For every split law, `T_D h` is the mean of the leaf projections `Π_{𝒯_D} h`,
with an integrable integrand; `T_0` is the projection onto constants; and
`‖T_D‖²_HS ≤ 2^D`, so that every `‖P(S) T_D‖²_HS` is finite. -/
theorem forest_operator_setup (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1) = 1) :
    (∀ (D : ℕ) (h : Lp ℝ 2 (cube d)),
      Integrable (fun ω => leafProj ω D h) (treeLaw d ν) ∧
        forestOp d ν D h = ∫ ω, leafProj ω D h ∂treeLaw d ν) ∧
    (∀ h : Lp ℝ 2 (cube d), forestOp d ν 0 h =ᵐ[cube d] fun _ => ∫ y, h y ∂cube d) ∧
    (∀ D : ℕ, hsNormSq (forestOp d ν D) ≤ 2 ^ D) ∧
    ∀ (D : ℕ) (P : ℝ[X]), hsNormSq (shiftComb d ν D P) < ∞ := by
  sorry

/-- **White-noise variance.** `P(S) T_D` is an integral operator with a square-integrable kernel `K`.
If `Y = f_true dx + (σ/√n) dW` is observed, with `n > 0` and `σ ≥ 0`, the estimate at `x` is `Y` applied
to `K(x, ·)`, and its variance integrated over the cube is `(σ²/n) ‖P(S) T_D‖²_HS`. -/
theorem white_noise_variance.{u} (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1) = 1) (D : ℕ) (P : ℝ[X]) :
    ∃ K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ,
      MemLp (fun p : (Fin d → ℝ) × (Fin d → ℝ) => K p.1 p.2) 2 ((cube d).prod (cube d)) ∧
      (∀ h : Lp ℝ 2 (cube d), shiftComb d ν D P h =ᵐ[cube d] fun x => ∫ y, K x y * h y ∂cube d) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
        (W : Lp ℝ 2 (cube d) → Ω → ℝ), IsWhiteNoise Pr W →
        ∀ (fTrue : Lp ℝ 2 (cube d)) (n σ : ℝ), 0 < n → 0 ≤ σ →
          ∫ x, variance (fun ω => inner ℝ fTrue (classOf (cube d) (K x)) +
              σ / √n * W (classOf (cube d) (K x)) ω) Pr ∂cube d =
            σ ^ 2 / n * forestVar d ν D P := by
  sorry

/-- **Transfer operators.** For a finite measure `m` on `(0,1)` the operators `U_t[m]` on `L²(0,1)` and
`∫ U_v m(dv)` on `L²(Ω)` are bounded and given by their branch integrals, which converge absolutely
almost everywhere. -/
theorem transfer_operator_setup (m : Measure ℝ) [IsFiniteMeasure m] (hm : m (Set.Ioo 0 1)ᶜ = 0) :
    (∀ (t : ℝ) (h : Lp ℂ 2 unitMeasure),
      (∀ᵐ x ∂unitMeasure, Integrable (branchValue t h x) m) ∧
        transferOp t m h =ᵐ[unitMeasure] fun x => ∫ v, branchValue t h x v ∂m) ∧
    ∀ g : Lp ℂ 2 stripMeasure,
      (∀ᵐ p ∂stripMeasure, Integrable (stripValue g p) m) ∧
        stripOp m g =ᵐ[stripMeasure] fun p => ∫ v, stripValue g p v ∂m := by
  sorry

/-- **Tilted law and stationary law.** For every split law: `1 < A ≤ √2`; the tilted law is a probability
measure with the stated expectations of bounded Borel functions; `0 < μ`, and `-log L` has a finite second
moment; and the stationary law exists and is unique. If moreover `ν ≠ δ_{1/2}`, then `v > 0`, the
determinant of `Σ` is `(v/d) ((v + μ²)/d)^{d-1} > 0` in every dimension, and `C > 0`. -/
theorem tilted_law_setup (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Ioo 0 1) = 1) :
    (1 < growthFactor ν ∧ growthFactor ν ≤ √2) ∧
    IsProbabilityMeasure (tiltedLaw ν) ∧ tiltedLaw ν (Set.Ico 0 1 ×ˢ Set.Ioo 0 1) = 1 ∧
    (∀ G : ℝ × ℝ → ℝ, Measurable G → (∃ c, ∀ p, |G p| ≤ c) →
      ∫ p, G p ∂tiltedLaw ν =
        (growthFactor ν)⁻¹ * ∫ v, (√v * G (0, v) + √(1 - v) * G (v, 1 - v)) ∂ν) ∧
    MemLp (fun p : ℝ × ℝ => -Real.log p.2) 2 (tiltedLaw ν) ∧ 0 < meanLog ν ∧
    (∃! μ' : Measure ℝ, IsStationary ν μ') ∧ IsStationary ν (stationaryLaw ν) ∧
    (ν ≠ Measure.dirac (1 / 2) →
      0 < varLog ν ∧ 0 < gapConst ν ∧
      ∀ (d : ℕ) [NeZero d],
        (covMatrix d ν).det =
            varLog ν / d * ((varLog ν + meanLog ν ^ 2) / d) ^ (d - 1) ∧
          0 < (covMatrix d ν).det) := by
  sorry

/-- **Generalized Hermite polynomials.** `P_{k,m}` is the only monic polynomial of degree `k` that is
orthogonal to all polynomials of smaller degree for the weight `x^{2m} e^{-x²/2}` on `ℝ`. Also
`γ_{k,0} = k!`. -/
theorem genHermite_characterization (k m : ℕ) :
    ((genHermite k m).Monic ∧ (genHermite k m).natDegree = k ∧
      ∀ q : ℝ[X], q.degree < k →
        ∫ x : ℝ, (genHermite k m).eval x * q.eval x * (x ^ (2 * m) * Real.exp (-x ^ 2 / 2)) = 0) ∧
    (∀ p : ℝ[X], p.Monic → p.natDegree = k →
      (∀ q : ℝ[X], q.degree < k →
        ∫ x : ℝ, p.eval x * q.eval x * (x ^ (2 * m) * Real.exp (-x ^ 2 / 2)) = 0) →
      p = genHermite k m) ∧
    hermiteConst k 0 = k ! := by
  sorry

/-- **The optimal mixture exists and is unique at every depth.** For every split law, `D`, `k` and `H`
with `H(1) = 1`, the minimum `V_{D,k}(H)` is positive and attained by exactly one admissible `q`. -/
theorem optimal_mixture_unique (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1) = 1) (D k : ℕ) (H : ℝ[X]) (hH : H.eval 1 = 1) :
    0 < depthVar d ν D k H ∧
      ∃ q : ℝ[X], IsMixMinimizer (forestVar d ν D) H k q ∧
        forestVar d ν D (H * q) = depthVar d ν D k H ∧
        ∀ p : ℝ[X], IsMixMinimizer (forestVar d ν D) H k p → p = q := by
  sorry

/-! ## Theorem 1 -/

/-- **Theorem 1(1).** For every split law, `r(U_0[ν]) = max(A, r_s)`, `r_ess(U_t[ν]) ≤ max(1, r_s)` and
`r(U_t[ν]) ≤ max(A, r_s)` for all real `t`, and in every dimension
`limsup_D (‖T_D‖²_HS)^{1/D} ≤ max(A, r_s)²`. -/
theorem spectral_radius_identity (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1) = 1) :
    spectralRadius ℂ (transferOp 0 ν) =
        max (ENNReal.ofReal (growthFactor ν)) (singularRadius ν) ∧
    (∀ t : ℝ, essRadius (transferOp t ν) ≤ max 1 (singularRadius ν)) ∧
    (∀ t : ℝ, spectralRadius ℂ (transferOp t ν) ≤
        max (ENNReal.ofReal (growthFactor ν)) (singularRadius ν)) ∧
    ∀ (d : ℕ) [NeZero d],
      limsup (fun D : ℕ => hsNormSq (forestOp d ν D) ^ (1 / (D : ℝ))) atTop ≤
        max (ENNReal.ofReal (growthFactor ν)) (singularRadius ν) ^ 2 := by
  sorry

/-- **Theorem 1(2), stationary density.** If `∫ f dv > 0` and `r_s < A`, then `ν ≠ δ_{1/2}`, and the
stationary law has a Lebesgue density `ρ` in `L²(0,1)` with `‖ρ‖₂² ≥ 1`. -/
theorem gap_stationary_density (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1) = 1) (hf : 0 < acMass ν)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν)) :
    ν ≠ Measure.dirac (1 / 2) ∧
    stationaryLaw ν = unitMeasure.withDensity (fun x => ENNReal.ofReal (statDensity ν x)) ∧
    MemLp (statDensity ν) 2 unitMeasure ∧ 1 ≤ densitySq ν := by
  sorry

/-- **Theorem 1(2)(a), the generalized Hermite variance law.** Assume `∫ f dv > 0` and `r_s < A`, and let
`m` be the multiplicity of `A` as a root of `H`, where `H(1) = 1`. Then
`H = ((z-A)/(1-A))^m H̃` with `H̃(A) = (1-A)^m H^{(m)}(A)/m! ≠ 0`, and as `D → ∞`
`V_{D,k}(H) ∼ (32‖ρ‖²/9)^d H̃(A)² A^{2D} γ_{k,m} (C/D)^{k+m} / ((4πD)^{d/2} √det Σ)`. -/
theorem gap_variance_law (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1) = 1) (hf : 0 < acMass ν)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν))
    (k m : ℕ) (H : ℝ[X]) (hH : H.eval 1 = 1) (hm : H.rootMultiplicity (growthFactor ν) = m) :
    (∃ Ht : ℝ[X], H = rootFactor (growthFactor ν) ^ m * Ht ∧
      Ht.eval (growthFactor ν) = leadValue (growthFactor ν) H ∧
      leadValue (growthFactor ν) H ≠ 0) ∧
    (fun D : ℕ => depthVar d ν D k H) ~[atTop] fun D : ℕ =>
      (32 * densitySq ν / 9) ^ d * leadValue (growthFactor ν) H ^ 2 * growthFactor ν ^ (2 * D) *
        (hermiteConst k m * (gapConst ν / D) ^ (k + m)) *
        (1 / ((4 * Real.pi * D) ^ ((d : ℝ) / 2) * √(covMatrix d ν).det)) := by
  sorry

/-- **Theorem 1(2)(b), limit of the optimal polynomials.** Let `q_D` be the minimizer at depth `D`. For
`D ≥ 1` it has exactly one expansion `q_D = D^{-k/2} ∑_{j ≤ k} a_{D,j} (√D (z-A)/(1-A))^j`; its
coefficients satisfy `a_{D,j} → a_{∞,j}` for every `j ≤ k`; and `q_D → ((z-A)/(1-A))^k`
coefficientwise. -/
theorem gap_optimal_polynomial_limit (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1) = 1) (hf : 0 < acMass ν)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν))
    (k m : ℕ) (H : ℝ[X]) (hH : H.eval 1 = 1) (hm : H.rootMultiplicity (growthFactor ν) = m)
    (q : ℕ → ℝ[X]) (hq : ∀ D, IsMixMinimizer (forestVar d ν D) H k (q D)) :
    (∀ D : ℕ, 1 ≤ D → ∃! a : Fin (k + 1) → ℝ,
      q D = C ((D : ℝ) ^ (-(k : ℝ) / 2)) *
        ∑ j : Fin (k + 1), C (a j) * (C √D * rootFactor (growthFactor ν)) ^ (j : ℕ)) ∧
    (∀ a : ℕ → Fin (k + 1) → ℝ,
      (∀ D : ℕ, 1 ≤ D → q D = C ((D : ℝ) ^ (-(k : ℝ) / 2)) *
        ∑ j : Fin (k + 1), C (a D j) * (C √D * rootFactor (growthFactor ν)) ^ (j : ℕ)) →
      ∀ j : Fin (k + 1), Tendsto (fun D => a D j) atTop (𝓝 (limitCoeff ν k m j))) ∧
    ∀ j : ℕ, Tendsto (fun D => (q D).coeff j) atTop
      (𝓝 ((rootFactor (growthFactor ν) ^ k).coeff j)) := by
  sorry

/-- **Theorem 1(2)(c), depth-independent weights.** Among the admissible polynomials `q` that do not
depend on `D`, only `q = ((z-A)/(1-A))^k` reaches the order `A^{2D} D^{-d/2-k-m}`. Its variance divided by
`V_{D,k}(H)` tends to `(2k+2m-1)!!/γ_{k,m}`, where `(-1)!! = 1`. -/
theorem gap_fixed_weights (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1) = 1) (hf : 0 < acMass ν)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν))
    (k m : ℕ) (H : ℝ[X]) (hH : H.eval 1 = 1) (hm : H.rootMultiplicity (growthFactor ν) = m) :
    (∀ q ∈ admissible k,
      ((fun D : ℕ => forestVar d ν D (H * q)) =O[atTop] fun D : ℕ =>
          growthFactor ν ^ (2 * D) * (D : ℝ) ^ (-(d : ℝ) / 2 - k - m)) ↔
        q = rootFactor (growthFactor ν) ^ k) ∧
    rootFactor (growthFactor ν) ^ k ∈ admissible k ∧
    Tendsto (fun D : ℕ =>
        forestVar d ν D (H * rootFactor (growthFactor ν) ^ k) / depthVar d ν D k H) atTop
      (𝓝 (((2 * k + 2 * m - 1)‼ : ℝ) / hermiteConst k m)) := by
  sorry

/-- **The price of depth-independent weights.** The ratio `(2k+2m-1)!!/γ_{k,m}` equals
`(1/⌊k/2⌋!) ∏_{j=1}^{⌊k/2⌋} (⌈k/2⌉ + m + j - 1/2)`. It is `1` for `k ≤ 1`. For `k ≥ 2` it is greater
than `1` and strictly increasing in `m`. -/
theorem fixed_weight_price (k : ℕ) :
    (∀ m : ℕ, ((2 * k + 2 * m - 1)‼ : ℝ) / hermiteConst k m =
      1 / ((k / 2)! : ℝ) *
        ∏ j ∈ Finset.Icc 1 (k / 2), ((((k + 1) / 2 : ℕ) : ℝ) + m + j - 1 / 2)) ∧
    (k ≤ 1 → ∀ m : ℕ, ((2 * k + 2 * m - 1)‼ : ℝ) / hermiteConst k m = 1) ∧
    (2 ≤ k → (∀ m : ℕ, 1 < ((2 * k + 2 * m - 1)‼ : ℝ) / hermiteConst k m) ∧
      StrictMono fun m : ℕ => ((2 * k + 2 * m - 1)‼ : ℝ) / hermiteConst k m) := by
  sorry

/-- **The gain in the gap phase.** Under the hypotheses of Theorem 1(2),
`V_{D,k}(H) / V_{D,0}(H) ∼ (γ_{k,m}/γ_{0,m}) (C/D)^k`, and `V_{D,k}(H) / V_{D,0}(1)` has the exact order
`D^{-(k+m)}`. -/
theorem gap_mixing_gain (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1) = 1) (hf : 0 < acMass ν)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν))
    (k m : ℕ) (H : ℝ[X]) (hH : H.eval 1 = 1) (hm : H.rootMultiplicity (growthFactor ν) = m) :
    ((fun D : ℕ => depthVar d ν D k H / depthVar d ν D 0 H) ~[atTop] fun D : ℕ =>
      hermiteConst k m / hermiteConst 0 m * (gapConst ν / D) ^ k) ∧
    (fun D : ℕ => depthVar d ν D k H / depthVar d ν D 0 1) =Θ[atTop] fun D : ℕ =>
      (D : ℝ) ^ (-((k : ℝ) + m)) := by
  sorry

/-- **Theorem 1(3), beyond the singular mass.** For `0 < a ≤ 1/3` the operator `U_0` of the symmetric
two-atom law has norm at most `√((5+2√2)/4) < √2`. If `g` is a probability density, `0 < ε < 1` and
`ε √((5+2√2)/4) < A` for `ν = (ε/2)(δ_a + δ_{1-a}) + (1-ε) g dv`, then `ν` satisfies all hypotheses of
Theorem 1(2), so all its conclusions hold for `ν`; the variance law is repeated here. -/
theorem beyond_singular_mass (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 3) :
    ‖transferOp 0 (mirrorLaw a)‖ ≤ √((5 + 2 * √2) / 4) ∧ √((5 + 2 * √2) / 4) < √2 ∧
    ∀ (g : ℝ → ℝ) (ε : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν], IsUnitDensity g → 0 < ε → ε < 1 →
      ν = mixLaw ε (mirrorLaw a) g → ε * √((5 + 2 * √2) / 4) < growthFactor ν →
      ν (Set.Ioo 0 1) = 1 ∧ 0 < acMass ν ∧ singularRadius ν < ENNReal.ofReal (growthFactor ν) ∧
      ∀ (d : ℕ) [NeZero d] (k : ℕ) (H : ℝ[X]), H.eval 1 = 1 →
        (fun D : ℕ => depthVar d ν D k H) ~[atTop] fun D : ℕ =>
          (32 * densitySq ν / 9) ^ d * leadValue (growthFactor ν) H ^ 2 *
            growthFactor ν ^ (2 * D) *
            (hermiteConst k (H.rootMultiplicity (growthFactor ν)) *
              (gapConst ν / D) ^ (k + H.rootMultiplicity (growthFactor ν))) *
            (1 / ((4 * Real.pi * D) ^ ((d : ℝ) / 2) * √(covMatrix d ν).det)) := by
  sorry

/-- **Theorem 1(3), an explicit law above the singular-mass threshold.** For `a = 1/3`, `g = 1` and
`ε = 99/100`, the split law satisfies the hypotheses of Theorem 1(2), although
`√2 ν_s((0,1)) = 99√2/100` is larger than `A = (99/100)(1+√2)/√3 + 1/75`. -/
theorem explicit_law_beyond_singular_mass :
    ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν),
      ν = mixLaw (99 / 100) (mirrorLaw (1 / 3)) (fun _ => 1) ∧
      ν (Set.Ioo 0 1) = 1 ∧ 0 < acMass ν ∧
      singularRadius ν ≤ ENNReal.ofReal (99 / 100 * √((5 + 2 * √2) / 4)) ∧
      99 / 100 * √((5 + 2 * √2) / 4) < growthFactor ν ∧
      growthFactor ν = 99 / 100 * ((1 + √2) / √3) + 1 / 75 ∧
      growthFactor ν < 99 * √2 / 100 ∧
      √2 * (ν.singularPart volume (Set.Ioo 0 1)).toReal = 99 * √2 / 100 := by
  sorry

/-! ## Theorem 2

Here `ν = ε δ_a + (1 - ε) g dv` with `0 < a < 1`, `0 < ε < 1` and a probability density `g` on `(0,1)`.
The supercritical regime is `A < √2 ε`. The scattering theorem, the variance law and the collapse of the
gain assume this regime and that `g` lies in `L^p(0,1)` for some `p > 1`. The threshold equivalence holds
for every probability density `g`, and the purity of the shift needs only `0 < a < 1` and `a ≠ 1/2`. -/

/-- **The supercritical regime.** `√2 ε > A` holds exactly when `a ≠ 1/2` and `ε > ε_c`. -/
theorem supercritical_iff (a ε : ℝ) (g : ℝ → ℝ) (ha : a ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1)
    (hg : IsUnitDensity g) :
    growthFactor (mixLaw ε (Measure.dirac a) g) < √2 * ε ↔ a ≠ 1 / 2 ∧ criticalWeight a g < ε := by
  sorry

/-- **The shift `V_a`.** For `0 < a < 1` with `a ≠ 1/2`, the operator `V_a` is an isometry and no nonzero
vector lies in the range of every power of it. The Wold coefficients of `h` lie in the wandering subspace
`ker V_a^*`, and the sum of their squared norms is `‖h‖²`. -/
theorem shift_is_pure (a : ℝ) (ha : a ∈ Set.Ioo 0 1) (ha' : a ≠ 1 / 2) :
    (shiftV a).adjoint * shiftV a = 1 ∧
    (∀ h : Lp ℂ 2 stripMeasure, (∀ n : ℕ, ∃ u, (shiftV a ^ n) u = h) → h = 0) ∧
    (∀ (r : ℕ) (h : Lp ℂ 2 stripMeasure), (shiftV a).adjoint (woldCoeff a r h) = 0) ∧
    ∀ h : Lp ℂ 2 stripMeasure, HasSum (fun r : ℕ => ‖woldCoeff a r h‖ ^ 2) (‖h‖ ^ 2) := by
  sorry

/-- **Theorem 2(1), scattering.** In the supercritical regime `‖F̃ Ũ^n g_0‖ = O(θ_*^n)` for some
`θ_* < 1`. The Fourier coefficients of the series defining `Φ_∞` are absolutely summable, so `Φ_∞` is
continuous on the circle, with values in `ker V_a^*`. Its squared norm is even in `θ`, and the mean of
that over the circle is `c_sup = lim_n ‖T_n^{(1)}‖²_HS / (2ε²)^n`, which is greater than `1`. -/
theorem supercritical_scattering (a ε : ℝ) (g : ℝ → ℝ) (p : ℝ≥0∞) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (ha : a ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (hg : IsUnitDensity g)
    (hp : 1 < p) (hgp : MemLp g p unitMeasure) (hν : ν = mixLaw ε (Measure.dirac a) g)
    (hsup : growthFactor ν < √2 * ε) :
    (∃ τ ∈ Set.Ioo (0 : ℝ) 1, (fun n => ‖scatterTerm a ε g n‖) =O[atTop] fun n => τ ^ n) ∧
    Summable (fun r => ‖woldCoeff a r gapSeed‖) ∧
    Summable (fun i : ℕ × ℕ => ‖woldCoeff a i.2 (scatterTerm a ε g i.1)‖) ∧
    Continuous (woldProfile a ε g) ∧ Function.Periodic (woldProfile a ε g) (2 * Real.pi) ∧
    (∀ θ, (shiftV a).adjoint (woldProfile a ε g θ) = 0) ∧
    (∀ θ, ‖woldProfile a ε g (-θ)‖ ^ 2 = ‖woldProfile a ε g θ‖ ^ 2) ∧
    1 < (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, ‖woldProfile a ε g θ‖ ^ 2 ∧
    Tendsto (fun n : ℕ => (hsNormSq (forestOp 1 ν n)).toReal / (2 * ε ^ 2) ^ n) atTop
      (𝓝 ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, ‖woldProfile a ε g θ‖ ^ 2)) := by
  sorry

/-- **Theorem 2(2), the supercritical variance law.** In every dimension `d ≥ 1` and for every real
polynomial `P`, `‖P(S) T_D‖²_HS / ((2ε²)^D D^{-(d-1)/2})` tends to
`d^{d/2} (4π)^{-(d-1)/2} ∫ |P(√2 ε e^{iθ})|² ‖Φ_∞(e^{iθ})‖^{2d} dθ/2π`. -/
theorem supercritical_variance_law (d : ℕ) [NeZero d] (a ε : ℝ) (g : ℝ → ℝ) (p : ℝ≥0∞)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (ha : a ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1)
    (hg : IsUnitDensity g) (hp : 1 < p) (hgp : MemLp g p unitMeasure)
    (hν : ν = mixLaw ε (Measure.dirac a) g) (hsup : growthFactor ν < √2 * ε) (P : ℝ[X]) :
    Tendsto (fun D : ℕ =>
        forestVar d ν D P / ((2 * ε ^ 2) ^ D * (D : ℝ) ^ (-((d : ℝ) - 1) / 2))) atTop
      (𝓝 (dimConst d * superForm d a ε g P)) := by
  sorry

/-- **Theorem 2(3), collapse of the gain.** In the supercritical regime `V_{D,k}(H)`, divided by
`(2ε²)^D D^{-(d-1)/2}`, tends to `d^{d/2} (4π)^{-(d-1)/2} c^sup_{d,k}(H) > 0`. The minimum `c^sup` is
attained by exactly one polynomial, to which the depth-`D` minimizers converge coefficientwise. Hence
`V_{D,k}(H) / V_{D,0}(H)` tends to a positive constant: no power of `D` is gained. -/
theorem supercritical_collapse (d : ℕ) [NeZero d] (a ε : ℝ) (g : ℝ → ℝ) (p : ℝ≥0∞)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (ha : a ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1)
    (hg : IsUnitDensity g) (hp : 1 < p) (hgp : MemLp g p unitMeasure)
    (hν : ν = mixLaw ε (Measure.dirac a) g) (hsup : growthFactor ν < √2 * ε)
    (k : ℕ) (H : ℝ[X]) (hH : H.eval 1 = 1) :
    0 < mixMin (superForm d a ε g) H k ∧
    Tendsto (fun D : ℕ =>
        depthVar d ν D k H / ((2 * ε ^ 2) ^ D * (D : ℝ) ^ (-((d : ℝ) - 1) / 2))) atTop
      (𝓝 (dimConst d * mixMin (superForm d a ε g) H k)) ∧
    (∃ qs : ℝ[X], IsMixMinimizer (superForm d a ε g) H k qs ∧
      superForm d a ε g (H * qs) = mixMin (superForm d a ε g) H k ∧
      (∀ q, IsMixMinimizer (superForm d a ε g) H k q → q = qs) ∧
      ∀ q : ℕ → ℝ[X], (∀ D, IsMixMinimizer (forestVar d ν D) H k (q D)) →
        ∀ j : ℕ, Tendsto (fun D => (q D).coeff j) atTop (𝓝 (qs.coeff j))) ∧
    Tendsto (fun D : ℕ => depthVar d ν D k H / depthVar d ν D 0 H) atTop
      (𝓝 (mixMin (superForm d a ε g) H k / mixMin (superForm d a ε g) H 0)) ∧
    mixMin (superForm d a ε g) H k / mixMin (superForm d a ε g) H 0 ∈ Set.Ioc 0 1 := by
  sorry

/-! ## Theorem 3 -/

/-- **Theorem 3(1).** For `ν = δ_a` with `0 < a < 1`, the Hilbert–Schmidt inner products of the forest
operators do not depend on `a`, and for every real polynomial `P` the variance
`‖P(S) T_D‖²_HS / (2^D D^{-(d-1)/2})` tends to
`d^{d/2} (4π)^{-(d-1)/2} ∫ |P(√2 e^{iθ})|² (3 - 2√2 cos θ)^{-d} dθ/2π`. -/
theorem pure_atom_variance_law (d : ℕ) [NeZero d] (a : ℝ) (ha : a ∈ Set.Ioo 0 1) :
    (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ D₁ D₂ : ℕ,
      hsInner (forestOp d (Measure.dirac a) D₁) (forestOp d (Measure.dirac a) D₂) =
        hsInner (forestOp d (Measure.dirac b) D₁) (forestOp d (Measure.dirac b) D₂)) ∧
    ∀ P : ℝ[X], Tendsto (fun D : ℕ =>
        forestVar d (Measure.dirac a) D P / (2 ^ D * (D : ℝ) ^ (-((d : ℝ) - 1) / 2))) atTop
      (𝓝 (dimConst d * atomForm d P)) := by
  sorry

/-- **Theorem 3(2).** For `ν = δ_a` with `0 < a < 1`,
`‖T_D‖²_HS ∼ d^{d/2} P_{d-1}(3) (4πD)^{-(d-1)/2} 2^D`, where `P_n` is the Legendre polynomial; its first
values at `3` are `1, 3, 13, 63`. -/
theorem pure_atom_legendre (d : ℕ) [NeZero d] (a : ℝ) (ha : a ∈ Set.Ioo 0 1) :
    ((fun D : ℕ => (hsNormSq (forestOp d (Measure.dirac a) D)).toReal) ~[atTop] fun D : ℕ =>
      (d : ℝ) ^ ((d : ℝ) / 2) * (legendrePoly (d - 1)).eval 3 /
        (4 * Real.pi * D) ^ (((d : ℝ) - 1) / 2) * 2 ^ D) ∧
    (legendrePoly 0).eval 3 = 1 ∧ (legendrePoly 1).eval 3 = 3 ∧ (legendrePoly 2).eval 3 = 13 ∧
    (legendrePoly 3).eval 3 = 63 := by
  sorry

/-- **Theorem 3(3), saturation at `k = d - 1`.** For `ν = δ_a` with `0 < a < 1` and `H = 1`,
`V_{D,k}(1) ∼ d^{d/2} c_{d,k} (4πD)^{-(d-1)/2} 2^D`, where `c_{d,k}` is the minimum of the limit form,
attained by exactly one polynomial, to which the depth-`D` minimizers converge. Moreover
`c_{d,0} = P_{d-1}(3)`. For every `k ≥ d - 1` one has `c_{d,k} = 2^{d-1}`, attained by `(2 - z)^{d-1}`. For
`d ≥ 2` this is less than `P_{d-1}(3)`, and for `d = 1` the two are equal. -/
theorem pure_atom_saturation (d : ℕ) [NeZero d] (a : ℝ) (ha : a ∈ Set.Ioo 0 1) :
    (∀ k : ℕ,
      0 < mixMin (atomForm d) 1 k ∧
      ((fun D : ℕ => depthVar d (Measure.dirac a) D k 1) ~[atTop] fun D : ℕ =>
        (d : ℝ) ^ ((d : ℝ) / 2) * mixMin (atomForm d) 1 k /
          (4 * Real.pi * D) ^ (((d : ℝ) - 1) / 2) * 2 ^ D) ∧
      ∃ qs : ℝ[X], IsMixMinimizer (atomForm d) 1 k qs ∧ atomForm d qs = mixMin (atomForm d) 1 k ∧
        (∀ q, IsMixMinimizer (atomForm d) 1 k q → q = qs) ∧
        ∀ q : ℕ → ℝ[X], (∀ D, IsMixMinimizer (forestVar d (Measure.dirac a) D) 1 k (q D)) →
          ∀ j : ℕ, Tendsto (fun D => (q D).coeff j) atTop (𝓝 (qs.coeff j))) ∧
    mixMin (atomForm d) 1 0 = (legendrePoly (d - 1)).eval 3 ∧
    (∀ k : ℕ, d - 1 ≤ k →
      mixMin (atomForm d) 1 k = 2 ^ (d - 1) ∧ IsMixMinimizer (atomForm d) 1 k ((2 - X) ^ (d - 1))) ∧
    (2 ≤ d → (2 : ℝ) ^ (d - 1) < (legendrePoly (d - 1)).eval 3) ∧
    (d = 1 → (2 : ℝ) ^ (d - 1) = (legendrePoly (d - 1)).eval 3) := by
  sorry

/-! ## The main result in one statement -/

/-- **Spectral phase transition and generalized Hermite law for depth-mixed random forests.** Let
`d ≥ 1`, `k ≥ 0`, let `ν` be a split law and `H` a real polynomial with `H(1) = 1`.
1. `r(U_0[ν]) = max(A, r_s)`.
2. If `∫ f dv > 0` and `r_s < A`, the stationary law has a density in `L²(0,1)`, and `V_{D,k}(H)` follows
   the generalized Hermite law. Here `m ≥ 0` is the multiplicity of `A` as a root of `H`. Compared with the
   plain forest, `V_{D,0}(1)`, the variance falls by a factor of order `(C/D)^{k+m}`. Compared with
   `V_{D,0}(H)`, for the same `H` without extra depths, the gain is of order `(C/D)^k`.
3. This reaches strictly past the singular-mass barrier: some split law satisfies the hypotheses of 2 and
   `A < √2 ν_s((0,1))`.
4. If `ν = ε δ_a + (1-ε) g dv`, where `0 < a < 1`, `0 < ε < 1` and `g` is a probability density in
   `L^p(0,1)` for some `p > 1`, and if `√2 ε > A`, then `V_{D,k}(H) / ((2ε²)^D D^{-(d-1)/2})` tends to a
   positive constant for every `k`.
5. If `ν = δ_a` with `0 < a < 1` and `H = 1`, then `V_{D,k}(1) / (2^D D^{-(d-1)/2})` tends to
   `d^{d/2} (4π)^{-(d-1)/2} c_{d,k}`, and `c_{d,k} = 2^{d-1}` as soon as `k ≥ d - 1`. -/
theorem forest_optimal_depth_mixing_variance_synthesis (d k : ℕ) [NeZero d] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : ν (Set.Ioo 0 1) = 1) (H : ℝ[X]) (hH : H.eval 1 = 1) :
    spectralRadius ℂ (transferOp 0 ν) =
        max (ENNReal.ofReal (growthFactor ν)) (singularRadius ν) ∧
    (0 < acMass ν → singularRadius ν < ENNReal.ofReal (growthFactor ν) →
      stationaryLaw ν = unitMeasure.withDensity (fun x => ENNReal.ofReal (statDensity ν x)) ∧
      MemLp (statDensity ν) 2 unitMeasure ∧
      (fun D : ℕ => depthVar d ν D k H) ~[atTop] fun D : ℕ =>
        (32 * densitySq ν / 9) ^ d * leadValue (growthFactor ν) H ^ 2 * growthFactor ν ^ (2 * D) *
          (hermiteConst k (H.rootMultiplicity (growthFactor ν)) *
            (gapConst ν / D) ^ (k + H.rootMultiplicity (growthFactor ν))) *
          (1 / ((4 * Real.pi * D) ^ ((d : ℝ) / 2) * √(covMatrix d ν).det))) ∧
    (∃ (ν' : Measure ℝ) (_ : IsProbabilityMeasure ν'), ν' (Set.Ioo 0 1) = 1 ∧ 0 < acMass ν' ∧
      singularRadius ν' < ENNReal.ofReal (growthFactor ν') ∧
      growthFactor ν' < √2 * (ν'.singularPart volume (Set.Ioo 0 1)).toReal) ∧
    (∀ (a ε : ℝ) (g : ℝ → ℝ) (p : ℝ≥0∞), a ∈ Set.Ioo 0 1 → ε ∈ Set.Ioo 0 1 → IsUnitDensity g →
      1 < p → MemLp g p unitMeasure → ν = mixLaw ε (Measure.dirac a) g → growthFactor ν < √2 * ε →
      0 < dimConst d * mixMin (superForm d a ε g) H k ∧
      Tendsto (fun D : ℕ =>
          depthVar d ν D k H / ((2 * ε ^ 2) ^ D * (D : ℝ) ^ (-((d : ℝ) - 1) / 2))) atTop
        (𝓝 (dimConst d * mixMin (superForm d a ε g) H k))) ∧
    ∀ a : ℝ, a ∈ Set.Ioo 0 1 → ν = Measure.dirac a → H = 1 →
      Tendsto (fun D : ℕ =>
          depthVar d ν D k 1 / (2 ^ D * (D : ℝ) ^ (-((d : ℝ) - 1) / 2))) atTop
        (𝓝 (dimConst d * mixMin (atomForm d) 1 k)) ∧
      (d - 1 ≤ k → mixMin (atomForm d) 1 k = 2 ^ (d - 1)) := by
  sorry

end SpectralPhaseTransitionGeneralizedHermiteLaw
