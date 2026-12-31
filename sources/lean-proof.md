# Correspondence with the written proof

The statements in `Challenge.lean` are specifications. Theorem names in the last
column refer to library declarations in the namespace `SpectralPhaseTransitionGeneralizedHermiteLaw`.

Throughout, a split law is a Borel probability measure concentrated on $(0,1)$.
The dimension $d$ is positive. The depth $D$ and mixing degree $k$ are natural numbers.
The gap phase requires $\int f>0$ and $r_s<A$. In Section 6 the split law is
$\varepsilon\delta_a+(1-\varepsilon)g\,dv$ with $0<a,\varepsilon<1$, a probability density
$g\in L^p(0,1)$ for some $p>1$, and $A<\sqrt2\,\varepsilon$ for the scattering and limit
arguments. Section 7 uses $\delta_a$ with $0<a<1$.

| Written step | Library proof or replacement |
| --- | --- |
| Setup, shared Gaussian white noise | `exists_whiteNoise` constructs the process on a complete real inner product space. `white_noise_row` and `integrated_noise` give the variance for a square-integrable kernel. `variance_kernel` uses the kernel isometry with a second-countable real $L^2$ space. `white_noise_variance` applies this to a polynomial shift. |
| Lemma 1.1(1), growth factor | `one_lt_growthFactor` and `growthFactor_le` give both bounds. |
| Lemma 1.1(2), tilt and moments | `lintegral_tiltedLaw` and `tilted_expectation` give the nonnegative measurable and bounded Borel test identities respectively. `isProbabilityMeasure_tiltedLaw` and `ae_tiltedLaw` give normalization and support bounds. `log_moment_finite` covers every positive integer moment. `logLength_moments` gives all natural orders for the law of log length. `child_phase_exp` and `massFactor_charFun` identify its characteristic function with the mass multiplier divided by the growth factor. `smooth_logLength` proves smoothness for this function and its axis average. `logLength_taylor` gives the quadratic expansion at zero. |
| Lemma 1.1(3–4), mean, variance and covariance | `meanLog_pos`, `varLog_pos` (away from the midpoint law), `varLog_zero_iff`, `covariance_entry` and `covariance_det`. The determinant proof replaces diagonalization with `det_scalar_sub_constant`. `covariance_action` and `covariance_constant` give the action on general and constant vectors. `covariance_bound` gives a lower bound by $v/d$ times the sum of squares, `covariance_posDef` proves positive definiteness away from the midpoint law and `covariance_inverse_mean` computes the inverse applied to the mean and the corresponding quadratic form in that case. |
| Lemma 1.1(5), affine fixed point | `prepend_law`, `affineIter_limit` and `stationary_exists` give existence. `mean_length_lt_one`, `stationary_lipschitz` and `stationary_unique` give contraction and uniqueness. `tilted_law_setup` assembles the assertions of C4. |
| Lemma 1.2, leaf projection and kernel bound | `validTree_ae`, `child_mem`, `leaf_unique` and `leaf_cover` yield a partition up to null sets. `projection_formula` identifies the cell averages. `integrable_leafProj`, `forest_expectation`, `treeKernel_energy`, `mean_memLp`, `mean_kernel_rep`, `forest_kernel`, `comb_kernel` and `forest_operator_setup` give the expected operator and bounds. `kernel_basis_sum`, `hsNormSq_of_basis_sums` and `hsNormSq_kernel` identify the squared Hilbert–Schmidt norm. Theorems `cell_swap` and `forest_swap` prove pointwise symmetry under exchanging the two inputs independently on each coordinate. |
| Lemma 1.2(1), recursion in log coordinates | `coeFn_gapSeed` identifies the one-coordinate seed almost everywhere and `norm_gapSeed` gives its unit norm. `continued_axis`, `continued_succ`, `continued_forest`, `continued_axisMean` and `forest_axisMean` replace root conditioning and multinomial grouping with the pair recursion below. `pairDepth_symm`, `triangle_integral`, `log_subst`, `lifted_overlap`, `gapLift_branch`, `stripStep_gapLift`, `gapLift_succ`, `represents_step`, `strip_iterate` and `strip_overlap` identify the one-coordinate log representation and its inner products. `axisMean_one`, `forest_one_overlap` and `forest_one_norm` specialize to one-dimensional forests. `pairDepth_mass` integrates the pair kernel on the square. Theorems `stripValue_lintegral`, `stripValue_integrable`, `strip_integrable`, `gapSeed_integrable` and `iterate_integrable` give absolute integrability along each coordinate. This replaces the use of the exact multidimensional $L^1$ norm for Fubini. |
| Lemma 1.2(2–3), Fourier representation | Theorems `seed_transform`, `seed_frequency_mass`, `seed_frequency_zero`, `seed_frequency_norm` and `seed_frequency_mem` give the angular-frequency transform on the open interval, its mass, the squared modulus $32/9$ of the mass at zero, the pointwise norm and membership in the spatial $L^2$ space. Theorems `transform_translate`, `transform_split`, `stripFourier_step` and `iterate_transform` give the one-coordinate recursion at every frequency. Theorems `fourier_agrees`, `angular_frequency`, `angular_plancherel`, `angular_energy`, `strip_sections`, `stripFourier_mem`, `stripFourier_inner`, `strip_plancherel` and `fiberPair_integral` identify each one-coordinate overlap with the integral of the spatial inner product divided by $2\pi$. The proof replaces multidimensional Plancherel with this identity, averaging over coordinate counts, then `kernel_pair_sum` for the polynomial shifts. |
| Lemma 2.1(1), branch integrals | `lintegral_branch` and `lintegral_strip_branch` give changes of variables. `exists_branchOp` constructs a bounded operator under its measurable weight, measurable map and integral bound assumptions. `transfer_operator_setup` gives both almost-everywhere formulas with integrable cut integrands for every finite measure concentrated on $(0,1)$. `average_bound`, `transfer_norm_le` and `strip_norm_le` give the $\sqrt{2}$ times total mass norm bounds. |
| Lemma 2.1(2–3) | `branch_domination`, `transfer_domination`, `power_domination`, `power_norm_le` and `radius_domination` give the pointwise, norm and radius comparisons, including comparison with a larger finite cut measure on $(0,1)$. `phaseChange_energy`, `average_norm_lintegral`, `transfer_variation` and `transfer_continuous` give the norm variation estimate and continuity in frequency. |
| Lemma 2.1(4–5) | `integral_branch`, `integral_branchValue`, `integrable_branchValue` and `transfer_mass` prove the mass identity at zero frequency for a split law. `integral_affine_test`, `integral_test_branch` and `transfer_test` establish duality at zero frequency for real bounded measurable tests against the real part of a complex input and output. `stationary_test` tests the stationary equation. `phase_test_branch`, `phase_test` and `frequency_mass` give affine duality for bounded measurable complex tests and the mass identity at every frequency on the $L^2$ domain. Replaced the separate $L^1$ extension and density equivalence by constructing an $L^2$ representative directly in Proposition 3.2, then proving the eigenvector identity with `stationary_eigenvector`. Replaced the general iterated test identity by the one-step estimate `test_step` iterated in `mass_detects` for eigenvectors of eigenvalue modulus greater than one and integral zero. |
| Lemma 2.2 | `cutoff_domination`, `cutoff_tail` and `transfer_add` give truncation and the operator decomposition. Replaced the power approximation by the resolvent argument below. `cutoff_resolvent_at`, `corner_contraction`, `central_compact`, `transfer_fredholm`, `inverse_mod_compact` and `essential_radius_bound` give the bound at every real frequency. |
| Theorem 1(1) | `growth_mem_spectrum` and `growth_le_radius` prove spectrum membership and the lower bound by $A$ at frequency zero. `spectral_comparisons` gives both lower bounds and domination by the zero-frequency radius. `essential_le_radius`, `radius_le_sqrt` and `plain_growth_le_two` give universal bounds. `maximal_singular_radius` proves the full result for $r_s=\sqrt2$, including pure atoms by `dirac_norm`, `dirac_radius` and `singularRadius_dirac`. `eigenvalue_le_growth`, `unit_sub_compact`, `spectral_radius_bound` and `spectral_identity` give the general operator conclusions. For the last assertion the row argument below replaces the use of Lemma 1.2 in log coordinates. `hs_growth`, `rate_of_bounds` and `spectral_radius_identity` complete the proof. |
| Lemma 3.1 | Replaced the bound for every word length by one strictly contracting power relative to $A$. Theorems `nonzero_central_mass`, `density_piece`, `narrow_cut`, `cut_mass` and `opposite_mass` select two opposite branches which together detect the stationary vector. Theorems `single_phase`, `logit_decay`, `logit_weak`, `compact_oscillation` and `opposite_decay` give norm decay of this product. Theorems `side_controls`, `square_simple`, `block_injective`, `block_radius` and `strict_block` treat the remainder. See the two-step argument below. |
| Proposition 3.2 | Replaced the stationary density proof with `stationary_endpoint_bound`, `stationary_smoothing`, `represent_smooth`, `cutoff_resolvent`, `growth_remainder`, `solve_shift`, `transfer_test`, `solution_test`, `residual_zero`, `stationary_represent`, `represented_density`, `stationary_density_sq` and `gap_stationary_density`. Replaced the peripheral eigenfunction argument by `zero_of_lipschitz_tests`, `paired_bound`, `test_step` and `mass_detects`. An eigenvector with eigenvalue of modulus greater than one is determined by its integral. `frequency_radius_bound` bounds the radius by the maximum of $1$, $r_s$ and the modulus of the mass multiplier. `countable_child_phase`, `acMass_not_countable`, `childPhase_rigid` and `massFactor_strict` rule out equality of the latter modulus with $A$ for nonzero frequencies and positive absolutely continuous mass. `strict_frequency_radius` applies this under the gap hypotheses. `equal_of_real_tests`, `complex_transfer_test`, `stationary_eigenvector`, `localVector_zero` and `localVector_norm` identify the normalized vector at zero with the stationary density and give its squared norm under $r_s<A$. `mass_simple` proves algebraic simplicity of the mass multiplier whenever its modulus exceeds both $1$ and $r_s$. |
| Proposition 3.3 | `massFree_radius` bounds the radius after a rank-one subtraction by $\max(1,r_s)$. `vector_region`, `vector_equations`, `localVector_continuousAt` and `transfer_decompose` replace contour integration by a resolvent formula for the mass-normalized vector near zero and an exact power decomposition. `block_power`, `exists_block`, `compact_powers`, `compact_remainder` and `compact_away` give uniform power estimates on compact frequency sets, excluding zero for the estimate on the full transfer operator below rate $A$. Theorems `exterior_of_block` and `exterior_bound` extend the bound below $A$ to the complement of any closed ball about zero of positive radius. With this bound, `norm_scaled_power` and `fiber_estimate` give a one-coordinate approximation with geometric error times the norm of the transformed seed, for sufficiently small positive frequency cutoffs. Theorems `leading_bound`, `inner_approx`, `leading_pair`, `normalized_pair` and `axis_estimate` pass the estimate to integrated overlaps. Theorems `gapJoint_left`, `gapJoint_right`, `gapJoint_continuous`, `gapJoint_integral`, `gapJoint_error`, `logSymbol_mean`, `gap_mean`, `pairMoment_eq` and `pair_error_of_axis` replace a tensor operator expansion with products of local one-coordinate moments and two applications of `axisMean_power_error`. |
| Lemma 4.1 | Replaced the Fourier test by `interval_moment`, `leaf_moment`, `tree_moment`, `path_moment`, `volume_moments`, `forest_moment`, `comb_moment`, `gapRate_pos`, `gapRate_strict` and `kernelMap_injective`. `forestVar_eq_sq`, `forestVar_pos`, `polynomial_projection`, `polynomial_minimum` and `optimal_mixture_unique` give positivity and unique attainment for all depths. |
| Proposition 4.2 | The cubic expansion is replaced by the second-order little-o estimate `logLength_taylor`. Theorems `scale_remainder`, `logLength_scaled`, `symbol_parts` and `symbol_limit` give the pointwise Gaussian limit. Theorems `logLength_loss`, `logLength_bound`, `symbol_jensen`, `symbol_bound` and `symbol_scaled_bound` use a scalar quadratic bound in place of half the covariance form. Theorems `gaussian_weight` and `symbol_integral` justify the local rescaling on a measurable neighborhood with that bound, for measurable weights with a pointwise limit and the stated polynomial bound after rescaling. Theorems `rankOne_square`, `rankOne_integral`, `covariance_square` and `covariance_integral` give the Gaussian normalization for the nondegenerate covariance. Theorems `moments_by_translation`, `standard_moment_deriv`, `mean_shift` and `mean_moment` replace Gaussian projection by translation and differentiation of the moment generating function in the standardized mean direction. Theorems `symbol_linear`, `symbolRoot_bound`, `gap_sqrt` and `symbolRoot_limit` treat the rescaled polynomial root. Theorems `imaginary_power`, `parity_product` and `hermiteGram_entry` identify the phases and odd-moment cancellations. Theorems `phaseProduct_bound`, `mean_gram` and `dominant_gram` evaluate the local limit for a bounded measurable amplitude continuous at zero, on a measurable neighborhood satisfying the quadratic and linear bounds in `dominant_gram`. Theorems `extend_vector`, `seed_mass_continuous`, `projectionWeight_continuous` and `projectionWeight_zero` supply such an amplitude on small closed balls under the gap hypotheses, for any fixed residual polynomial. Theorems `gaussian_volume_factor`, `local_projection_limit`, `phaseProduct_scale` and `projectedPair_limit` give the exact leading local integral limit for any fixed residual polynomial on sufficiently small closed balls of positive radius. Theorems `scaledRoot_mul`, `rescale_depth` and `depthGram_entry` extract the depth factors. Theorems `shift_pair_sum`, `root_pair_eval`, `projectedPair_sum`, `shifted_pair_error`, `gram_of_pair_error` and `gram_of_moments` propagate a geometric bound on normalized two-depth errors to the Gram matrix limit. Theorem `gram_of_exterior` derives this limit from the uniform estimate proved in `exterior_bound`. |
| Theorem 1(2)(a–b) | `leadValue_factorization` removes the normalized root. The Laguerre argument is replaced by `lagCoeff_gamma`, `lagCoeff_sum`, `lagCoeff_sum_top`, `gaussian_even_moment` and `gaussian_odd_moment`, yielding `genHermite_characterization` and `hermite_norm`. `affine_expansion` and `root_expansion` give uniqueness and existence of the scaled expansion for every positive depth. `leading_limit`, `scale_limit` and `unscale_limit` give the ordinary coefficient limits assuming the scaled limits. `hermite_column_lt`, `hermite_column_diag` and `hermiteGram_det` establish the limiting normal equations and nonsingularity for $C>0$. `projection_normal` and `depth_normal` give the finite-depth equations. `constrained_adjugate`, `adjugate_vector_limit`, `constrained_limit`, `scaled_of_gram`, `choose_expansion` and `equivalent_of_gram` give the scaled coefficient limits and variance equivalent assuming the rescaled Gram matrix convergence of Proposition 4.2. Theorems `gap_equivalent`, `gap_variance_law` and `gap_optimal_polynomial_limit` apply this argument with `gram_of_exterior` and `exterior_bound`. |
| Theorem 1(2)(c) | `hermiteConst_zero_left`, `gammaHalf_prod`, `price_product` and `fixed_weight_price` prove the numerical penalty and monotonicity. `root_power_admissible`, `maximal_vanishing` and `leadValue_mul_root_power` give the polynomial facts. `gapScale_strict`, `gap_ratio`, `fixed_of_equivalents` and `gain_of_equivalents` give the order criterion, cost limit and comparisons with both baselines from instances of the variance equivalent. Theorems `gap_fixed_weights` and `gap_mixing_gain` supply these instances using `gap_equivalent`. |
| Theorem 1(3) | `weighted_branch`, `edge_sq`, `middle_sq`, `mirror_norm_le` and `mirror_strict` give the norm comparison. `singular_mirror_mix`, `mirror_mix_support`, `mirror_radius_le`, `mirror_gap` and `explicit_law_beyond_singular_mass` cover the gap hypotheses and explicit witness. Theorem `beyond_singular_mass` applies `gap_variance_law` to the mirrored mixtures under the stated strict inequality. |
| Section 6, threshold | `growthFactor_mixLaw` and `supercritical_iff` prove the threshold equivalence. |
| Lemma 6.1, steps 1–2 | `envelope_mass` and `envelope_pos` give the scalar mass and positivity before normalization. `singular_atom_mix`, `super_radius` and `super_growth` bound the strip orbit eventually at every rate above $\sqrt2\varepsilon$ in the supercritical regime. The weighted $L^2$ argument is replaced by `edge_integral`, `endpoint_integral`, `envelope_edge_step` and `envelope_edge` for truncated endpoint tests. |
| Lemma 6.1, steps 3–5 | Replaced by `vertical_branch`, `section_average`, `SectionBound.step`, `seed_section`, `envelope_section`, `norm_of_tests`, `smooth_bound`, `strip_smooth`, `density_tail`, `strip_cut_bound`, `balancing_rates`, `scatter_bound` and `scatter_decay`. The last result bounds the normalized strip term. The separate scalar decay conclusion is replaced. |
| Theorem 2(1), shift | `shift_moment`, `shift_norm`, `mixedOne_shift`, `shift_range_zero`, `adjoint_decay` and `shift_is_pure` prove isometry, contraction in the mixed norm at exponent one, purity and the coefficient energy identity for non-midpoint cuts. Replaced the Hardy space identification by `wold_shift` and `wold_parseval` on vectors with absolutely summable coefficients. |
| Theorem 2(1), scattering profile | `strip_add`, `stripOp_scale`, `strip_mix` and `orbit_step` give the orbit recursion. `orbit_forest` gives the normalized energy identity. `pairOverlap_lb`, `mixed_depth`, `energy_step` and `energy_gain` give a uniform lower bound strictly above one at all positive depths for the one-atom mixture. `split_moment`, `moment_average` and `scatter_moments` control the higher mixed moment. `inner_moments`, `shift_contraction`, `adjoint_test`, `coeff_moment_decay` and `coeff_family_decay` give decay in the Fourier index. `geometric_interpolation`, `seed_summable` and `scatter_summable` give absolute summability. `profile_regular` gives continuity, periodicity and the wandering-space condition. `wold_orbit`, `wave_orthogonal`, `wave_finite`, `angle_energy_limit` and `profile_energy` give the energy limit. `orbit_conj`, `coeff_conj`, `wold_even` and `profile_even` give reflection symmetry. `supercritical_scattering` combines these results. |
| Theorem 2(2) | Replaced the tensor orbit estimate by `weighted_scatter`, `tail_bound`, `profile_tail`, `wold_inner`, `profile_product_error`, `scaledPair_eq` and `profile_pair` for the one-coordinate Gram entries, then `jointProfile_integral`, `product_error`, `jointProfile_error`, `sum_loss`, `axisMean_power_error`, `profile_mean` and `profile_overlap` for products and count averages. `profile_summation`, `profileIntegral_sum`, `negligible_geometric` and `profile_polynomial_error` handle polynomial shifts. `phaseMean_factor`, `profileAverage_zero`, `profile_integral_box`, `laplace_box`, `profile_laplace` and `supercritical_variance_law` give the limit. |
| Theorem 2(3) | `forest_minimum_limit` treats optimization and coefficient convergence given a normalized polynomial limit represented by a squared norm with injective map after multiplication by the fixed polynomial. `circleForm_positive`, `profile_positive` and `profile_embedding` give the injective realization. `profile_minimum` proves positivity and unique attainment. `collapse_of_variance` gives the optimized results given the fixed-polynomial limit in Theorem 2(2). `supercritical_collapse` supplies that limit and concludes the proof. |
| Theorem 3(1) | Replaced nested projection traces by `square_integral`, `pairStep_mass`, `pairStep_inner`, `atom_mass` and `atom_overlap`. `dirac_forest_overlap` replaces (7.1) with iterated uniform axis choices and `pure_atom_independence` proves cut independence for all depths. `poisson_power`, `moment_integral`, `jointMoment_integral`, `moment_power`, `forest_gram`, `atom_integral` and `atom_integral_box` give the angular formula. `laplace_box`, `angleAverage_zero`, `dimConst_succ`, `atom_limit_succ` and `pure_atom_variance_law` give the limit. |
| Theorem 3(2) | Replaced the integral evaluation with `circle_primitive`, `circle_recurrence`, `legendre_recurrence` and `atomForm_legendre`. `legendre_three_values` checks degrees zero through three at $3$. `shiftComb_one`, `atom_equivalent` and `pure_atom_legendre` give the plain-forest asymptotic. |
| Theorem 3(3) | `atomForm_pos`, `poisson_mean`, `atom_excess`, `atom_limit_saturation` and `atom_strict_improvement` replace the Hardy argument for $k\ge d-1$. `circleForm_norm` and `atom_minimum` give positivity and unique attainment for every $k$. `atom_constants` proves the unmixed and saturated values and their strict comparison for $d\ge2$, with equality in dimension one. `relative_estimate`, `projection_limit`, `forest_minimum_limit` and `pure_atom_saturation` give the equivalent and coefficientwise convergence. |
| Section 8 | The symbolic and numerical tests are supplementary. The analytic argument uses no numerical premise. |

## Representation choices

The operator construction in `Basic.lean` starts from the product measure on points and cuts.
A bound for the weighted pullback of nonnegative functions yields a square-integrability
estimate for each branch. This gives a pointwise integral representative and avoids requiring
a norm-valued integral in a space of operators. The branch congruence lemmas in `Congr.lean`
permit replacement of measurable representatives equal almost everywhere.

For stationary uniqueness, `stationary_lipschitz` tests continuous functions bounded in
absolute value by one with a nonnegative Lipschitz bound. In `stationary_unique` the tests
are cosine and sine, so equality of characteristic functions identifies the two laws.

For existence of the stationary law the affine iterates start at zero. Clipping the slope
below at zero and the output to $[0,1]$ gives a monotone bounded sequence on every input
sequence. The clipping has no effect on the tilted support. Prepending an independent pair
preserves the product law, so the limit solves the distributional equation.

The generalized Hermite proof uses the explicit Laguerre coefficients. With $k=2r+b$,
$b\in\{0,1\}$, only the moments against $x^{2l+b}$ need computation. The opposite parity
vanishes by reflection. After cancelling gamma factors, the sum is a constant times
the $r$th forward difference of a monic rising factorial of degree $l$. It vanishes for
$l<r$ and contributes $r!$ for $l=r$. Subtracting the leading monomial reduces the squared
norm to this last moment. This replaces the integral orthogonality formula for general
Laguerre parameters by identities for the two families used here.

For mirrored atoms, `mirror_norm_le` applies Young's inequality with reciprocal
weights on the two outer intervals and equal weights in the middle. After the affine
changes of variable, the two larger outer contributions cannot occur together for
$0<a\le1/3$. This replaces the optimization over three interval energies.

For the pure cut, put $n=d-1$ and $q(1)=1$. The Poisson formula on the circle of
radius $\sqrt2$ applied to the real part of $2q(z)/(2-z)^n-1$ gives the difference
between the energies of $q$ and $q-(2-X)^n$. It equals $2^n$. The residual has
strictly positive energy unless it is zero, so the candidate is the unique minimizer
as soon as the degree bound permits it.

For the kernel isometry, each row is in $L^2$ almost everywhere. The basis is countable
by separability of the cube space, so the row action holds simultaneously almost everywhere
for all basis vectors. Parseval and Tonelli give a sum independent of the basis. Any finite
orthonormal system extends to such a basis, and the basis has finite subsums among the
systems in the supremum. This proves both bounds for `hsNormSq`.

For Lemma 4.1, integrate the forest kernel against $\prod_i |x_i-y_i|^n$ for natural $n$.
On each cell the affine rescaling yields its volume to the power $n+1$ times the $d$th
power of the positive one-dimensional moment $u_n$ on the unit square. Along a path,
independent splits multiply the volume by the selected child proportions. Summing over
paths gives the test value $u_n^d r_n^D$ with
$r_n=\int(v^{n+1}+(1-v)^{n+1})\,d\nu(v)$. Hence the test of the combined kernel is
$u_n^d r_n^D P(r_n)$. As $r_n$ is positive and strictly decreasing, a zero kernel forces
$P=0$. For normalized $H$, multiplication by $H$ preserves injectivity. Project the image
of the constant one onto the finite-dimensional image of the perturbations of degree at most
$k$ vanishing at one. Subtraction gives the unique optimizer by the Pythagorean identity.

## Direct stationary density argument

Write $A$ for the growth factor. For $e>0$ use the bounded test
$R_e(x)=\max(e,x)^{-1/2}+\max(e,1-x)^{-1/2}$. For a stationary input and a cut
$v\in(0,1)$, the two terms at the outer endpoints after splitting are bounded
in sum by $R_e(x)$ when weighted by the unnormalized tilt. The two other terms
together cost at most another $R_e(x)$, or at most $2/\sqrt\delta$ for
$v\in[\delta,1-\delta]$. This is `edgeCharge_bound`. The mean charge, counting
one on the central interval and two outside, tends to one as $\delta$ tends to
zero along $1/(n+1)$. Since $A>1$, choose the mean charge below $A$ and use
stationarity to obtain a uniform bound on the expectations of $R_e$.

For a cut submeasure dominated by $M$ times unit Lebesgue measure, a bounded
Borel test $f$ with $|f|\le C$ contributes in absolute value at most
$M R_e(x)(\|f\|_2+\sqrt e C)$ to the unnormalized pullback at $x\in[0,1]$.
Indeed, the two affine maps in the cut variable have slopes $x$ and $1-x$.
For slopes at least $e$ use Cauchy–Schwarz and substitution. For smaller slopes
use the pointwise bound. Integrate against the stationary law and let $e$ tend
to zero. The resulting functional descends to the image of bounded measurable
tests in real $L^2$. Hahn–Banach and the Hilbert space representation theorem
give a representing function $w$ in `represent_tests` and `represent_smooth`.

Under $r_s<A$, the shift $A-U_0[\nu_s]$ is invertible. The part of the density
above level $n$ has vanishing mass, so adding it to the singular measure preserves
invertibility of the shift for sufficiently large $n$. Call the resulting measure
$m$ and the bounded remainder $g$. The remainder is nonzero since $A$ is in the
spectrum for the original law. Hence the unnormalized tilt weight of $m$ is
strictly below $A$. Use the preceding representation for $g$ and solve
$(A-U_0[m])h=w$ in complex $L^2$. Subtracting the action of $\operatorname{Re}h$
from stationary expectation gives a discrepancy $R$ with
$A R(f)=R(\mathrm{pullTest}(m,f))$. The pullback has supremum norm bound
strictly below $A$ on tests bounded by one. Iteration gives $R(f)=0$ for all
bounded Borel tests. Indicators then identify the Radon–Nikodym derivative
on the unit interval. Cauchy–Schwarz gives the squared norm lower bound.

## A resolvent argument for the essential spectrum

Fix a probability split law on the open interval and a real frequency $t$.
For $|z|>\max(1,r_s)$, domination by the untwisted singular transfer gives
invertibility of the shift by $z$ on the singular part. By truncating the
absolutely continuous density at a sufficiently high level, write $\nu=m+g$
with $g$ of bounded density and $B=zI-U_t[m]$ invertible. Put
$R=B^{-1}U_t[g]$. Write $P_c$ for multiplication by the indicator of the
complement of $[c,1-c]$ in the unit interval.

For $0<b\le 1/2$ and $\delta>0$, `corner_preimages`, `corner_energy` and
`corner_step` give
$$
\|P_{\delta b}U_t[m]h\|_2
\le m((0,1))\|P_bh\|_2+2m([\delta,1-\delta]^c)\|h\|_2.
$$
The same bound holds for $g$. Apply these to $zR=U_t[m]R+U_t[g]$.
By `small_corner_mass`, choose $0<\delta<1$ so the sum of the two error
terms in `restricted_resolvent` is less than $|z|-1$.
If $\|P_bR\|\ge1$ at each $b=\delta^n/2$, the main terms sum to at most
$\|P_bR\|$ since the two masses sum to one. Taking the infimum along this
sequence contradicts the error bound. Thus `corner_contraction` supplies
$c>0$ with $\|P_cR\|<1$.

For $x\in(0,1)$, `central_left` and `central_right` change the cut variable
to the input coordinate. Each branch with input restricted to $[c,1-c]$
has squared integral in the Lebesgue cut variable at most $c^{-1}\|h\|_2^2$.
The bounded density then gives uniformly bounded evaluation functionals for
$U_t[g](I-P_c)$ by `central_energy`, `central_congr`, `central_bound` and
`central_functional`. The weak subsequence and dominated convergence argument
in `weak_subsequence`, `bounded_ae_limit` and `compact_of_evaluations` yields
`central_compact`. This proves compactness directly for this part of the
operator.

By `unit_reverse`, $I-RP_c$ is invertible. Hence
$$zI-U_t[\nu]=B(I-RP_c)-U_t[g](I-P_c)$$
is an invertible operator minus a compact operator (`transfer_fredholm`).
The two-sided inverse modulo compact operators follows from
`inverse_mod_compact`. For $|z|>\max(A,r_s)$, `eigenvalue_le_growth`
excludes a nontrivial kernel, so `unit_sub_compact` gives invertibility.

## A two-step argument for high frequencies

Under the gap hypotheses, write $U_t$ for the transfer operator. The
proof needs a single positive integer $p$ and $1<R<A$ with
$\|U_t^p\|\le R^p$ for all sufficiently large $|t|$. It does not use
the explicit limsup bound of Lemma 3.1 for arbitrary $p$.

Choose $c>0$ small enough that restriction to $[c,1-c]$ leaves the
mass of the normalized eigenvector at zero frequency nonzero. Take
a nonzero bounded-density part of the split law in a sufficiently
short interval $(a,b)$ about a point of its support. Choose the
interval and $e>0$ so that $e<a$, $e<(1-b)c$, $b(1-e)<a$ and
$b<a+(1-a)c$. Define $R_t$ using this part of the law, with input
restricted to $[c,1-c]$ and output to $(b,\infty)\cap[e,1-e]$.
Define $L_t$ with input restricted to $[e,1-e]$ and output to
$(-\infty,a)$. Each output mask selects exactly one side on the
given input interval. Thus $K_0=L_0R_0$ has nonzero mass on the
normalized eigenvector by two applications of affine duality.

Both cut operators at zero frequency are compact by `central_compact`.
Conjugation of the two sides leaves a multiplier
$\exp(it\log((1-x)/x))$ between them. Substitution by the sigmoid
and the Riemann–Lebesgue lemma give weak operator convergence of the
multiplier to zero. Compactness on both sides turns this into norm
decay of $K_t=L_tR_t$.

The positive operator $B=U_0^2-K_0$ dominates $U_t^2-K_t$ in
modulus. If $Bf=zf$ with $|z|\ge A^2$, integration of
$A^2|f|+K_0|f|\le U_0^2|f|$ forces $K_0|f|=0$ and
$U_0^2|f|=A^2|f|$. By `square_simple`, $|f|$ is a multiple of the
normalized vector, so $f=0$. The difference between $B$ and the
square of `massFree` at frequency zero is compact. The compact
perturbation argument in `block_radius` therefore gives $r(B)<A^2$.
A finite power of $B$ beats the corresponding power of $A^2$.
The perturbation by $K_t$ preserves that strict inequality at high
frequencies. Combining this with `compact_away` gives a uniform
geometric estimate outside any fixed neighborhood of zero.

## A row estimate for the forest growth bound

For the last assertion of Theorem 1(1) we replace the Fourier argument.
Fix $R>\max(A,r_s)$ and solve $(RI-U_0)h=R\mathbf1$. Testing the real
part on its negative set gives $\Re h\ge1$ almost everywhere
(`resolvent_positive`). The representative $w$ in `exists_weight` is
measurable, square integrable and at least one everywhere, with the
one-step integral bounded by $Rw$ almost everywhere.

At a point of an open cell multiply the inverse square root of its volume
by the product of $w$ over the rescaled coordinates. Use zero outside the
cell. The sum of the two child weights factors by `weights_pair`.
The local-coordinate null sets pull back by `localPoint_ae`, giving
`weights_one_coordinate`. Refreshing the split independently leaves the
parent unchanged and preserves the tree law by `nodeBox_update` and
`resample_law`. Thus `resample_bound` and `weighted_split` give an
estimate after averaging over trees. Induction in `level_weight` bounds
the expected total weight at depth $D$ by $R^D\prod_i w(x_i)$ almost
everywhere.

A deterministic row of the tree kernel has norm equal to the inverse
square root of the volume of its cell, or zero off the open cells
(`cell_row_energy`, `tree_row_bound`). The triangle inequality for the
average in `average_real_norm` gives `forest_row_bound`. Integrating over
the cube gives `hs_growth`, with constant $\int\prod_i w(x_i)^2\,dx$.
The estimate at every rate strictly above the radius gives the required
limsup by `rate_of_bounds`.

## From trees to one-dimensional kernels

For each split law, `pairDepth` starts with one on the unit square.
At the next step, `pairStep` gives zero unless both points lie strictly
on the same side of the cut. On that side it evaluates the previous
kernel in rescaled coordinates and divides by the side length.
Integrate over the cut to get the next kernel. These functions take
values in the nonnegative extended reals.

For a count vector $k$, continue inside a cell with the product of
the corresponding one-dimensional kernels at its local coordinates.
Multiply by inverse cell volume and set the result to zero outside
the open cell square. In `continued_child` and `continued_pair`, the
factors outside the split coordinate stay unchanged. In `continued_axis`
integrating over the refreshed cut increments its coordinate count.
`average_split` and `continued_succ` then average uniformly over the
coordinate. At the root the starting kernel is the product
(`continued_root`). At count vector zero, `continued_zero` and
`continued_forest` recover the tree cell and forest kernels, respectively,
with the latter equality almost everywhere. Thus `forest_axisMean`
expresses the forest kernel almost everywhere as an average over
successive coordinate choices.

`hsInner_kernel` proves the inner product formula by polarization.
`axisMean_pair` and `lintegral_axisMean` separate the two averages.
`cube_product`, `cube_pair_product`, `axisProduct_overlap` and
`forest_overlap` factor the resulting integral over the coordinates.
For a single cut $a\in(0,1)$ the changes of variables on the two squares
of sides $a$ and $1-a$ give unit total mass at every depth. They double
the overlap when both depths increase by one. Hence the one-coordinate
overlap at depths $m,n$ is $2^{\min(m,n)}$, including zero depths.

## Pure cuts and the transverse integral

Apply `poisson_mean` to a power and to its product with minus the imaginary
unit. This gives `poisson_power`, from which `moment_high` and
`moment_integral` recover the one-dimensional overlap as a complex moment
on the circle of radius $\sqrt2$. In dimension $d=r+1$, take a common angle
and $r$ offsets. Periodicity in `shifted_moment` and product integration
in `jointMoment_integral` give the product of these overlaps. Incrementing
one coordinate multiplies the integrand by one phase with its radius, or
its conjugate on the other side. Thus `axisMean_power`, `moment_power_right`
and `moment_power` evaluate the two iterated averages. The finite sums in
`forest_inner_eq`, `forest_gram` and `atom_summation` yield the polynomial
integral. The factorization in `atomPoint_factor` and `atomPoint_norm`
separates the common rotation from the transverse multiplier.

For the Laplace step `transverse_square` expresses the squared modulus
using the sum of sines and the loss in the real part. `phaseLoss_le` and
`transverse_bound` give a quadratic bound throughout the angle box.
`scaled_sine`, `scaled_cosine`, `scaled_loss`, `exponent_limit` and
`transverse_limit` give the pointwise limit under scaling by $1/\sqrt D$.
In place of the determinant calculation, integrate
$\exp(-(t^2+\sum_i(x_i+t)^2)/d)$ in two orders, completing the square
with `shifted_square` and using `gaussian_translate`, `gaussian_vector`
and `transverse_integral`. This also handles the empty vector when $d=1$.
`scaled_in_box` and `scaled_bound` allow dominated convergence in
`laplace_box`. The amplitude after integration in the common angle is
continuous by `angleAverage_continuous`.

## Minimizing a convergent sequence of forms

For fixed degree bound $k$, `coeff_control` bounds each coefficient by a
constant times the norm of the image under the limiting injective linear
map. Polarization in `gram_tendsto` and the finite sum in `gram_formula`
therefore bound the quadratic error relative to the limiting squared
norm, uniformly on the degree range. This replaces inversion of the
matrices. Compare the moving optimizer with the limiting optimizer,
then use the orthogonal residual identity from `polynomial_projection`
and the coefficient bounds to get convergence in `projection_limit`.
For the pure cut with $H=1$, circle evaluation with the positive weight
gives the required injective map.

## Log gaps and scattering decay

For every split law on the open unit interval, symmetry gives twice the
upper-triangle integral. The diagonal has measure zero. For $y=x+e^{-s}$
the factor on each kernel is $\sqrt2 e^{-s/2}$ inside the triangle.
`Represents` records both nonnegativity of a complex representative and
equality of its extended norm to the nonnegative formula. This permits
iteration of the integral without assuming pointwise finiteness on
exceptional sets. A split at either point is excluded in both recursions.
Testing the one-dimensional strip orbit against its initial vector gives
the square-kernel mass one, so the overlap at equal depths is at least
one. For a split law with one atom of weight $0<\varepsilon<1$ and a
remaining probability density, dropping the cross term gives a lower
bound $1+(1-\varepsilon)^2/(2\varepsilon^2)$ on the normalized energy
at all positive depths. The first step keeps the square of the density
term, and each further step keeps the square of the atomic term.

For that mixture assume $A<R=\sqrt2\varepsilon$ and a density $g\in L^p$
for some $p>1$. Write $h_n=U_0^n\mathbf1$. Vertical Cauchy–Schwarz and
the triangle inequality for averages bound the vertical norm at depth
$n$ by $\sqrt2\operatorname{Re} h_n$ almost everywhere. The endpoint
tests used for stationarity now give a recurrence with coefficient
$b<A$ and source bounded by a constant times $A^n$. Thus the endpoint
integrals against $\operatorname{Re} h_n$ are bounded by $K A^n$
uniformly in the truncation. For a cut submeasure with density bounded
by $M$, test its output against bounded functions and then against
truncated output moduli. This gives the strip bound $K' M A^n$.
For density above $M$, an integrable power $1+t>1$ bounds its mass by
$C M^{-t}$. At every $B>R$, the unnormalized strip orbit is eventually
bounded by a constant times $B^n$. Choose $1<u<R/A$ and then
$R<B<Ru^t$. With $M=u^n$ the two rates $uA$ and $u^{-t}B$ are both
strictly below $R$. This proves decay after normalization without the
convolution estimates of Lemma 6.1.

## Summability and the one-dimensional limit

In the same supercritical setting write $M_q(h)$ for the integral in $x$
of the $q$-th power of the vertical squared norm. For a fixed split the
multiplier on $M_q$ is $v^{1-q}+(1-v)^{1-q}$. Jensen's inequality gives
an upper bound by the average of these multipliers. Hölder's inequality
with the density gives finiteness for some $q>1$. Iteration bounds
$M_q$ of the normalized perturbation at time $n$ by $KR^n$ for finite
$K,R$. Here $R$ is just a moment bound.

For a unit test vector use the conjugate exponent $t$ to $2q$. The
moment $M_{t/2}$ contracts under the isometry because $0<t/2<1$ and
the cut is different from the midpoint. Moving the adjoint powers to
the test side therefore bounds the coefficient at index $r$ by
$CL^n b^r$ with $b<1$. The coefficient is also bounded by the norm of
the perturbation, which decays geometrically. Interpolation with a
small positive exponent on the moment estimate gives summability
in both indices. The seed alone needs only the index estimate.

For an absolutely summable coefficient sequence, integrate the norm
square of a partial sum using character orthogonality. Domination by
the square of the sum of coefficient norms gives Parseval's identity
in the limit. The finite orbit recursion becomes a partial sum of the
scattering series after multiplication by a phase of modulus one.
A second dominated limit gives the energy identity. Complex conjugation
commutes with the isometry and its adjoint and fixes the orbit, so the
partial sums at opposite angles have equal norms. Taking limits first
in the Fourier index and then in time gives the even squared norm.

To treat polynomial shifts, first weight the perturbation at time $n$
by $t^{-n}$ with $t$ strictly between its decay rate and one. Interpolation
still yields an absolutely summable double series. The tail starting at
$n$ in the original series is then uniformly $O(t^n)$. Polarization
of Parseval gives an approximation to the normalized overlap at two
depths $m,n$ by the Fourier moment of the profile energy, with error
$O(t^m+t^n)$. Products in fixed dimension have error bounded by a constant
times the sum of the coordinate errors. Averaging a single coordinate
term $t^m$ over $D$ uniform axis choices gives $((d-1+t)/d)^D$.
For each fixed polynomial the resulting errors vanish even after
multiplication by $D^{(d-1)/2}$. The leading angular integral has the
same transverse phase as in the pure-atom proof, with the continuous
profile energy as weight and the polynomial evaluated at the phase
average scaled by $\sqrt{2}\varepsilon$.

For the limiting optimization, the mean bound supplies an open
interval on which the profile norm is positive. A polynomial whose
weighted circle norm vanishes must vanish at infinitely many distinct
points on the circle. Multiplication by $H$ is injective since
$H(1)=1$. This gives a positive definite form and a unique minimizer.
