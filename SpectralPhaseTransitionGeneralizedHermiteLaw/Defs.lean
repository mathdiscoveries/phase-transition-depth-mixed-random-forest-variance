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
# The definitions of the package

The text between the two rules below is the same as in `Challenge.lean`.
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

-- BEGIN SHARED DEFINITIONS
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
-- END SHARED DEFINITIONS

end SpectralPhaseTransitionGeneralizedHermiteLaw
