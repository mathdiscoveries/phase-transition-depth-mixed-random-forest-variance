# Formalization status

All 24 theorem groups have library proofs. None require an external hypothesis
or a registered open problem.

| Group | Theorem | Library status |
| --- | --- | --- |
| 1 | `forest_operator_setup` | Proved in `Forest.lean` |
| 2 | `white_noise_variance` | Proved in `Forest.lean` |
| 3 | `transfer_operator_setup` | Proved in `Operators.lean` |
| 4 | `tilted_law_setup` | Proved in `Moments.lean` |
| 5 | `genHermite_characterization` | Proved in `Hermite.lean` |
| 6 | `optimal_mixture_unique` | Proved in `Minimization.lean` |
| 7 | `spectral_radius_identity` | Proved in `ForestGrowth.lean` |
| 8 | `gap_stationary_density` | Proved in `Density.lean` |
| 9 | `gap_variance_law` | Proved in `GapLaws.lean` |
| 10 | `gap_optimal_polynomial_limit` | Proved in `GapLaws.lean` |
| 11 | `gap_fixed_weights` | Proved in `GapLaws.lean` |
| 12 | `fixed_weight_price` | Proved in `Price.lean` |
| 13 | `gap_mixing_gain` | Proved in `GapLaws.lean` |
| 14 | `beyond_singular_mass` | Proved in `GapLaws.lean` |
| 15 | `explicit_law_beyond_singular_mass` | Proved in `Mirrored.lean` |
| 16 | `supercritical_iff` | Proved in `Threshold.lean` |
| 17 | `shift_is_pure` | Proved in `Wold.lean` |
| 18 | `supercritical_scattering` | Proved in `ProfileLimit.lean` |
| 19 | `supercritical_variance_law` | Proved in `Supercritical.lean` |
| 20 | `supercritical_collapse` | Proved in `Supercritical.lean` |
| 21 | `pure_atom_variance_law` | Proved in `PureAtom.lean` |
| 22 | `pure_atom_legendre` | Proved in `PlainAtom.lean` |
| 23 | `pure_atom_saturation` | Proved in `OptimalAtom.lean` |
| 24 | `forest_optimal_depth_mixing_variance_synthesis` | Proved in `Synthesis.lean` |

## Proof choices

For the gap regime, the high-frequency argument uses a localized pair of
opposite branches. Compactness and oscillation give norm decay of the pair,
and the remaining positive comparison operator has spectral radius below
the square of the growth factor. This gives the uniform geometric bound
needed for the Gram limit. The proof correspondence explains this and
the other replacements for intermediate estimates in the written proof.
