# Phase Transition in Depth-Mixed Random-Forest Variance

This Lean 4 project accompanies the [paper](https://mathdiscoveries.org/results/phase-transition-depth-mixed-random-forest-variance).
[BARRIERS.md](BARRIERS.md) indexes the proofs of all 24 theorem groups.

For every Borel probability split law on the open unit interval, in every positive
dimension, the library constructs the expected leaf projection at each natural depth,
bounds its squared Hilbert–Schmidt norm by two to the power of the depth and proves
the integrated variance formula for polynomial combinations under shared Gaussian
white noise. Every internal node draws a uniform coordinate and an independent relative
cut from the split law, independently of all other nodes. The sample size is positive and the noise scale is nonnegative.

The finite-depth minimizer is unique for each natural degree bound and fixed real
polynomial normalized at one. The proof tests the combined kernel against products of
powers of coordinate distances. Each test evaluates the depth polynomial at a different
positive real argument. See [the proof correspondence](sources/lean-proof.md) for this
argument and the proofs of the tilted-law, polynomial and single-cut results.

For every such split law, the zero-frequency transfer operator has $L^2$ spectral
radius $\max(A,r_s)$, where $A$ is the growth factor and $r_s$ is the spectral
radius for the singular part. At every real frequency, the essential radius is at
most $\max(1,r_s)$ and the spectral radius is at most $\max(A,r_s)$. The limsup
of the $D$-th root of the squared Hilbert–Schmidt norm of the depth-$D$ forest is at
most $\max(A,r_s)^2$.

If the split law has positive absolutely continuous mass and the singular part has
$L^2$ spectral radius strictly below the growth factor, the stationary law has a
Lebesgue density in $L^2(0,1)$ with squared norm at least one. The proof estimates
truncated inverse square roots at both endpoints and solves a linear equation
for the contribution of a bounded part of the split density.

Under the same two gap assumptions, fix a natural degree bound $k$ and
a real polynomial $H$ with $H(1)=1$. Let $m$ be its root multiplicity at
$A$. The optimized variance objective has order
$A^{2D}D^{-d/2-k-m}$. Theorem `gap_variance_law` gives the exact
equivalent, including the generalized Hermite constant. The minimizing
polynomials converge coefficientwise to $((z-A)/(1-A))^k$. Among fixed
admissible weights only that polynomial attains the optimal order.
Its asymptotic variance ratio to the optimum is one for $k\le 1$ and
strictly greater than one for $k\ge 2$. A symmetric pair of atoms at
$1/3$ and $2/3$ with combined mass $99/100$ and uniform remainder
satisfies the gap assumptions even though $99\sqrt2/100>A$.

For one interior atom of mass $0<\varepsilon<1$ and remaining split law
with probability density $g\in L^p(0,1)$ for some $p>1$, assume
$A<\sqrt 2\,\varepsilon$. The library proves absolute summability of
the Wold coefficients for the seed and the double series for the perturbation.
The profile is continuous and periodic, with even squared norm. Its mean
squared norm exceeds one and is the limit of the one-dimensional squared
Hilbert–Schmidt norm divided by $(2\varepsilon^2)^D$.
In every positive dimension the library proves the variance limit for
each fixed real depth polynomial. For a fixed real polynomial $H$ with
$H(1)=1$ and a fixed degree bound $k$, the ratio of the minimum variance
to that for $H$ alone tends to a constant in $(0,1]$. The optimizers
converge coefficientwise to the unique minimizer of the limiting form.

For a deterministic cut anywhere in the open unit interval the library proves
cut independence of all forest inner products and the asymptotic formula for
every fixed real polynomial in the depth shift. In particular, the unmixed
constant after removing the common dimension factor is $P_{d-1}(3)$. With
$H=1$, the optimizing polynomials converge coefficientwise for each fixed
degree bound $k$. For $k\ge d-1$ the limiting polynomial is $(2-z)^{d-1}$
and the limiting constant is $2^{d-1}$.

## Layout

Lean and Mathlib are pinned to v4.35.0. The library is in
`SpectralPhaseTransitionGeneralizedHermiteLaw/`. The root module exports `Main` and
`Sanity`. The formal specification in `Challenge.lean` uses proof placeholders.
`Solution.lean` imports the implementation. The list in `comparator.json` retains all
24 statements. `Verify.lean` requests the axioms of
each declaration explicitly listed there.

The proof library uses the standard Lean axioms. The mathematical specifications
and proof are in [target.md](sources/target.md) and [proof.md](sources/proof.md).
[Prior work](sources/litsearch.md) discusses the separate question of comparing
the midpoint constant with the centered forest literature.

Licensed under Apache 2.0. AI systems drafted the formalization. No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- **Moria Mayala, Erwan Scornet, Charles Tillier, and Olivier Wintenberger**, *"Asymptotic Normality of Infinite Centered Random Forests – Application to Imbalanced Classification"* (`https://arxiv.org/abs/2506.08548`) — Group 22 (`pure_atom_legendre`) extends the single-depth midpoint growth rate to every fixed interior cut by an independent overlap calculation. The theorem concerns the squared Hilbert–Schmidt norm of the expected projection. It does not formalize the classification central limit theorem or assume the prefactor in equation (85).
- **Gerold Alsmeyer, Alex Iksanov, and Uwe Roesler**, *"On distributional properties of perpetuities"* (`arXiv:0803.3716`) — Perpetuities provide context for the tilted stationary equation.
- **Balazs Barany and Tomas Persson**, *"The absolute continuity of the invariant measure of random iterated function systems with overlaps"* (`arXiv:0903.2166`) — Discusses absolute continuity for random iterated maps with overlaps.
- **Tomas Persson**, *"Random iterated function systems with smooth invariant densities"* (`arXiv:0903.2905`) — Studies smoothness of invariant densities in random iterated systems.
- **Robin Genuer**, *"Risk bounds for purely uniformly random forests"* (`arXiv:1006.2980`) — Studies risk for uniform random splits.
- **Sylvain Arlot and Robin Genuer**, *"Analysis of purely random forests bias"* (`arXiv:1407.3939`) — Studies bias in purely random forests.
- **Erwan Scornet**, *"Random forests and kernel methods"* (`arXiv:1502.03836`) — Describes connections between forests and kernel estimators.
- **Shaun McKinlay**, *"On beta distributed limits of iterated linear random functions"* (`arXiv:1508.00600`) — Studies stationary limits for random affine maps.
- **Indrayudh Ghosal and Giles Hooker**, *"Boosting Random Forests to Reduce Bias; One-Step Boosted Forest and its Variance Estimate"* (`arXiv:1803.08000`) — Uses boosting for bias reduction in forests.
- **Jason M. Klusowski**, *"Sharp Analysis of a Simple Model for Random Forests"* (`arXiv:1805.02587`) — Studies the statistical performance of a simple random forest model.
- **Xinyu Chen, Dalei Yu, and Xinyu Zhang**, *"Optimal Weighted Random Forests"* (`arXiv:2305.10042`) — Studies optimization of forest weights.
- **Matias D. Cattaneo, Jason M. Klusowski, and William G. Underwood**, *"Inference with Mondrian Random Forests"* (`arXiv:2310.09702`) — Equation (8) combines different Mondrian lifetimes for bias reduction.
- **Natalie Neumeyer, Jan Rabe, and Mathias Trabs**, *"Asymptotic confidence bands for centered purely random forests"* (`arXiv:2511.13199`) — Studies confidence bands in the centered split model.
- **Nathaniel S. O'Connell**, *"Random Forests as Statistical Procedures: Design, Variance, and Dependence"* (`arXiv:2602.13104`) — Discusses variance and dependence in forests.
- **Robin Genuer**, *"Variance reduction in purely random forests"* (`doi:10.1080/10485252.2012.677843`) — Studies variance reduction for purely random forests. Only the abstract was consulted.
- **Pablo Shmerkin and Boris Solomyak**, *"Absolute continuity of self-similar measures, their projections and convolutions"* (`arXiv:1406.0204`, `doi:10.1090/tran6696`) — Background on absolute continuity of self-similar measures.
- **Yuchao Cai, Yuheng Ma, Yiwei Dong, and Hanfang Yang**, *"Extrapolated Random Tree for Regression"* (`https://proceedings.mlr.press/v202/cai23d.html`) — Background on extrapolating random tree estimates across homothetic ratios. Only the abstract was consulted.
- **Vilmos Totik**, *"Asymptotics for Christoffel Functions with Varying Weights"* (`doi:10.1006/aama.2000.0698`, `Zbl 0970.42016`) — Background on varying-weight Christoffel function asymptotics. Only the zbMATH review was consulted.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
