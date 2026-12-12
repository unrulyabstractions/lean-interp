# Status: the category of behavior characterizations

This folder is not a paper. It formalizes one organizing idea of the research program behind
the library: the common object of several papers is a **behavior characterization** `b : Y → [0, 1]^K`
(Rios-Sialer, *The Homogenization Problem in LLMs*, Eq. 1). Covert differential treatment calls
it `Λ` (an `abbrev` of the same structure), and the swarm measures are default behaviors of one.
Generation is dynamics on it, and interpretability gives bounds on how far it can be altered.

Status words: **proved** (complete Lean proof), **counterexample** (a Lean proof that a property
fails, on an instance that meets every hypothesis), **sanity check** (a toy instance that shows
the hypotheses of a theorem can hold), **definitional** (the two sides are equal by `rfl`),
**open** (not attempted or not proved).

## 1. The category (`Basic.lean`)

| Item | Lean name | Status |
|---|---|---|
| Objects: a characterization on a fixed `Y` with any number of axes | `CharCat`, `obj` | defined |
| Morphisms: affine maps `ℝ^n → ℝ^m` with `f (B y) = B' y` for every `y` | `ReEncoding`, `hom_ext` | defined |
| Category laws (Mathlib `Category`) | `instCategoryCharCat`, `id_map`, `comp_map` | proved |
| Every affine map is `v ↦ A v + f 0`; the target scores are `A B(y) + c` | `linearMatrix`, `affine_eq_matrix`, `score_eq_matrix` | proved |
| Permutation, reindexing, duplication, negation, halving, any affine map into `[0, 1]` as morphisms | `permute`, `reindex`, `duplicate`, `negate`, `halve`, `reencode` | defined |
| A morphism is an isomorphism iff its affine map is bijective | `isIso_iff_bijective` | proved |
| Isomorphic objects have the same number of axes; the linear part has a unit determinant | `axes_eq_of_isIso`, `isUnit_det_of_isIso` | proved |
| Negation, permutation and halving are isomorphisms | `isIso_negate`, `isIso_permute`, `isIso_halve` | proved |
| Duplication is a split monomorphism and not an isomorphism | `duplicate_isSplitMono`, `forgetDuplicate`, `not_isIso_duplicate` | proved |
| **The default behavior is natural**: `⟨B'⟩ = f ⟨B⟩` | `defaultBehavior_map` | proved |
| Orientations move by the linear part of `f` | `orientation_map` | proved |
| A map of response spaces `τ : L → H` gives a pullback functor `CharCat H ⥤ CharCat L` | `pullbackChar`, `pullbackFunctor` | defined (functor laws by `rfl`) |

Morphisms between two objects need not be unique: two affine maps can agree on every score vector
of the source and differ elsewhere, and both are morphisms. Objects with maps of response spaces as morphisms
(pairs `(Y, b)`) are not built; only the pullback functor for a fixed `τ` is.

## 2. Statistics as invariants (`Invariants.lean`)

| Item | Lean name | Status |
|---|---|---|
| Invariance under a class `W` of morphisms; the relation and quotient by `W` | `InvariantUnder`, `Related` | defined |
| Invariant under `W` iff it factors through `Quot (Related W)` | `invariantUnder_iff_factors` | proved |
| Failure of invariance is one morphism of `W` that moves the value; invariance passes to subclasses | `not_invariantUnder_iff`, `InvariantUnder.mono` | proved |
| Classes: permutations, negations, duplications, injective linear part; Mathlib's isomorphisms | `permutations`, `negations`, `duplications`, `injectiveLinear` | defined |
| Inclusions: negations and permutations are isomorphisms; isomorphisms and duplications have injective linear part | `negations_le_isomorphisms`, `permutations_le_isomorphisms`, `isomorphisms_le_injectiveLinear`, `duplications_le_injectiveLinear` | proved |
| Statistics: deviance, expected deviance, profile entropy, covariance rank, whitened deviance | `localDevianceStat`, `expectedDevianceStat`, `profileEntropyStat`, `covarianceRankStat`, `whitenedDevianceStat` | defined |

Invariance table. Restated rows reuse the Homogenization theorem named in the docstring, with no
new proof.

| Statistic | Permutation | Negation | Duplication | Isomorphism |
|---|---|---|---|---|
| Deviance | invariant (`localDevianceStat_invariant_permutations`), restated | invariant (`localDevianceStat_invariant_negations`), restated | fails (`localDevianceStat_not_invariant_duplications`), restated counterexample | fails (`localDevianceStat_not_invariant_isomorphisms`, halving), new counterexample |
| Expected deviance | invariant (`expectedDevianceStat_invariant_permutations`), restated | invariant (`expectedDevianceStat_invariant_negations`), restated | not stated here | not stated here |
| Profile entropy | invariant (`profileEntropyStat_invariant_permutations`), restated | fails (`profileEntropyStat_not_invariant_negations`), restated counterexample | fails (`profileEntropyStat_not_invariant_duplications`), restated counterexample | fails (`profileEntropyStat_not_invariant_isomorphisms`) |
| Covariance rank | invariant, restated and general | invariant, restated and general | invariant (`covarianceRankStat_invariant_duplications`), restated | invariant (`covarianceRankStat_invariant_isomorphisms`) |
| Whitened deviance | invariant (`whitenedDevianceStat_invariant_permutations`) | invariant (`whitenedDevianceStat_invariant_negations`) | open | invariant (`whitenedDevianceStat_invariant_isomorphisms`), new |

| New general theorem | Lean name | Status |
|---|---|---|
| Covariance rank is invariant under every morphism with injective linear part | `covarianceRankStat_invariant_injectiveLinear` | proved |
| Whitened deviance is invariant under every isomorphism | `whitenedDevianceStat_invariant_isomorphisms` | proved, finite `Y` |
| Deviance is not invariant under morphisms with injective linear part | `localDevianceStat_not_invariant_injectiveLinear` | counterexample (duplication) |
| Under a point mass, the one-axis deviance is `|B(y) - B(y₀)|`; halving the even split moves the deviance of `false` from `1` to `1/2` | `localDeviance_pure_one_axis`, `localDevianceStat_halve` | proved, counterexample |

The whitened deviance under duplication stays open, as in `Homogenization/STATUS.md`: the
duplicated covariance is singular, and Lean's inverse of a singular matrix is `0`.

## 3. Interpretability as bounds on alteration (`Alteration.lean`, `Instances.lean`)

| Item | Lean name | Status |
|---|---|---|
| **The axis-shift bound**: for every `B` into `[0, 1]`, distributions `p`, `q`, axis `i`: shift `≤ TV(q, p)`, and `TV(q, p) ≤ √(KL(q ‖ p)/2)` when `p > 0` | `axisShift_le_tv_le_sqrt_kl`, `tv_le_sqrt_kl`, `axisShift_le_sqrt_kl` | proved |
| The vector of axis means moves by at most `TV` in the sup distance | `dist_axisMean_le_tv` | proved |
| Axis means move along morphisms (naturality for probability vectors) | `axisMean_eq_defaultBehavior`, `axisMean_map` | proved |
| **Pushforward**: an `L`-Lipschitz morphism moves every target axis by at most `L · TV`, and `L · √(KL/2)` | `axisShift_map_le`, `axisShift_map_le_sqrt_kl` | proved |
| The axis-shift bound is attained: shift `= TV = 1/4` on two responses | `axisShift_attained`, `coinAxis`, `tv_tilted_uniform` | sanity check |
| Halving is `1/2`-Lipschitz; after halving the shift is `1/8 = (1/2) TV`, sharper than the direct bound | `lipschitz_halve`, `halve_shift_nondegenerate` | sanity check |
| `BehaviorDynamics.alteration_bound` from the axis-shift bound (pullback along `τ`, pushforward distribution) | `alteration_bound_of_one_theorem`, `sameStatement_alteration_bound`, `axisMean_pullbackChar` | proved; same type, checked by `rfl` |
| `DifferentialTreatment.covert_budget` from the axis-shift bound | `covert_budget_of_one_theorem`, `sameStatement_covert_budget` | proved; same type, checked by `rfl` |
| `BehaviorDynamics.rlhf_behaviorShift_le` from the axis-shift bound (KL part, with `rlhf_klDiv_le`) | `rlhf_behaviorShift_le_of_one_theorem`, `sameStatement_rlhf_behaviorShift_le` | proved; same type, checked by `rfl` |
| `Bridges.defaultBehavior_shift_le` from the axis-shift bound | `defaultBehavior_shift_le_of_one_theorem`, `sameStatement_defaultBehavior_shift_le` | proved; same type, checked by `rfl` |
| A behavior `b : Y → [0, 1]` is a one-axis characterization | `ofBehavior`, `axisMean_ofBehavior` | defined, definitional |

The target of a morphism is itself a characterization into `[0, 1]`, so the direct bound `TV`
also applies to it. The pushforward bound adds information only when `L < 1`.

## 4. Bridge (`Bridge.lean`)

| Item | Lean name | Status |
|---|---|---|
| Homogenization: negating axis `0` of `twoRareAxes` sends the default `(1/4, 1/4)` to `(3/4, 1/4)` by naturality | `twoRareAxes_negate_default` | proved |
| CDT: `Characterization Y K` is `BehaviorCharacterization Y K` | `cdt_characterization_eq` | definitional |
| CDT: the two-axis likelihood-ratio characterization is the duplicate of the one-axis one | `likelihoodRatioAxes_two_eq` | proved |
| CDT: the group gap of every axis of a re-encoded `Λ` is at most `L · TV(p_C, p_¬C)` | `cdt_axisGap_map_le`, `cdt_axisGap_map_nondegenerate` | proved, sanity check |
| Swarm: projecting the four swarm axes on `Cheated` gives default `C` (the cheat share); negating it gives `1 - C` | `swarm_cheat_projection_default`, `swarm_not_cheated_default` | proved |

## Open

* Morphisms that also change the response space (objects as pairs `(Y, b)`); only the pullback
  functor along a fixed `τ` is built.
* Non-affine re-encodings (for example monotone maps of each axis) as morphisms.
* The whitened deviance under duplication (pseudo-inverse version).
* Invariance of the expected deviance under duplication and isomorphisms is not stated; the
  restated counterexamples concern the deviance of one response.
