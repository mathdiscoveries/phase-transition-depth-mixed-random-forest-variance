# Prior work on random forests and related extremal problems

## Signed combinations and weights

The debiased estimator in [Inference with Mondrian Random Forests](https://arxiv.org/abs/2310.09702),
equation (8), combines forests at different lifetimes. Its bias constraints motivate a comparison with
signed weights. Here the indices are consecutive integer depths of binary partition trees, all depths
act on the same observation, and the objective is integrated variance. The polynomial constraint is
$q(1)=1$ with a separate fixed factor $H$ satisfying $H(1)=1$.

Related weighting and extrapolation problems appear in
[Optimal Weighted Random Forests](https://arxiv.org/abs/2305.10042),
[Boosting Random Forests to Reduce Bias; One-Step Boosted Forest and its Variance Estimate](https://arxiv.org/abs/1803.08000) and
*Extrapolated Random Tree for Regression* (ICML 2023).

## Centered splits and variance

Theorems are numbered here as in [target.md](target.md). Theorem 3(2) there is Theorem 22 in the
companion paper. The closest overlap for Theorem 3(2) is the single-depth midpoint rate
$2^D D^{-(d-1)/2}$ in
[Asymptotic Normality of Infinite Centered Random Forests – Application to Imbalanced Classification](https://arxiv.org/abs/2506.08548),
Theorem 2.4 and equation (85). The finding records a discrepancy at $d=2$ between a prefactor
of about $1.15$ read from that work and $3/\sqrt{\pi}$ (about $1.69$) here. Section 6 of the
companion paper compares the constants and traces the difference to the scale of a Gaussian vector and
to an integral in place of a lattice sum. Theorem 3 uses the latter value for the squared Hilbert–Schmidt
norm of the expected projection. Its proof starts with the exact overlap of nested one-dimensional
partitions and treats all fixed cuts $0<a<1$.

Other related work includes [Asymptotic confidence bands for centered purely random forests](https://arxiv.org/abs/2511.13199),
[Sharp Analysis of a Simple Model for Random Forests](https://arxiv.org/abs/1805.02587),
[Random forests and kernel methods](https://arxiv.org/abs/1502.03836),
[Analysis of purely random forests bias](https://arxiv.org/abs/1407.3939),
[Risk bounds for purely uniformly random forests](https://arxiv.org/abs/1006.2980) and
[Variance reduction in purely random forests](https://doi.org/10.1080/10485252.2012.677843).

## Approximation theory and stationary laws

The finite-depth objective is a quadratic form on polynomials with a prescribed value at one point.
The search for related Christoffel functions and varying weights included
[Asymptotics for Christoffel functions with varying weights](https://zbmath.org/0970.42016).
Here the polynomial degree bound is fixed as depth tends to infinity. In the gap phase
$\int f>0$, $r_s<A$, separating even and odd coefficients in the limiting quadratic form
gives the weight $x^{2m}e^{-x^2/2}$, where $m$ is the multiplicity of $A$ in $H$.

The tilted stationary equation connects this problem with perpetuities and random affine maps.
Relevant literature includes [On distributional properties of perpetuities](https://arxiv.org/abs/0803.3716),
[The absolute continuity of the invariant measure of random iterated function systems with overlaps](https://arxiv.org/abs/0903.2166),
[Random iterated function systems with smooth invariant densities](https://arxiv.org/abs/0903.2905) and
[On beta distributed limits of iterated linear random functions](https://arxiv.org/abs/1508.00600).
The spectral question here concerns the transfer operator on complex $L^2(0,1)$ and the effect
of the singular component of the cut distribution on its radius.

This summary draws on the finding's literature search. Access to *Variance reduction in purely random forests*
was limited to its abstract, and access to *Asymptotics for Christoffel functions with varying weights*
to the zbMATH review. The mathematical statements in this package assume no results from these papers.
