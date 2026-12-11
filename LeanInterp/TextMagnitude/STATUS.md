# Status: Bradley and Vigneaux, *The magnitude of categories of texts enriched by language models* (arXiv:2501.06662)

This folder formalizes the paper in Lean 4 with Mathlib: Sections 2, 3 and 4, and the claims
of the Introduction. Every file builds with no placeholder proofs and no added axioms. The
paper's conjecture that higher magnitude homology vanishes is proved. Two statements of the
paper are refuted (see "Errors in the paper").

## How to read this formalization

Start with `TextOrder.lean` and `Texts.lean`. A text is a string `⊥a` or `⊥a†`, where `a` is a
list of ordinary tokens, `⊥` begins every text and `†` ends a finished one. The type `Text A N`
holds the texts of length at most the cutoff `N`. They form a poset under the prefix order, and
the poset is a tree rooted at `⊥`: the prefixes of a text form a chain (`Text.isChain_Iic`),
and every proper prefix of `y` is a prefix of its parent (`Text.le_parent_of_lt`). The covers
of `x` are its one-symbol extensions `x.extend c`, where `c = some a` appends a token and
`c = none` appends `†`.

Then read `LanguageModel.lean`. A language model gives, for every prompt, a probability
distribution on the next symbol. The probability `π(y | x)` of growing `x` into `y` is
`p.prob y x`, in the paper's argument order. It multiplies along chains (`prob_mul`,
Equation 6). `Generation.lean` proves that `π(- | x)` is a probability on the possible outputs
(Proposition 2.9). `ModelExamples.lean` has the deterministic, Markov and n-gram models.

`Enrichment.lean` turns `π` into a category enriched over `[0, 1]` (Proposition 2.16) and,
through `-ln`, into a generalized metric space `M` (Section 2.17). `Magnitude.lean` defines
the magnitude of an enriched category (Definition 3.1) and the magnitude function `Mag(tM)`.

Section 3 then runs in this order.

* `Mobius.lean`: the explicit inverse of `ζ_t` (Proposition 3.6, Corollaries 3.8 and 3.9).
  The key fact is that the only texts between `x` and a cover of `y` are the parent of `y`.
* `MobiusPaths.lean`: the same inverse as a finite alternating sum over chains (Equations 8
  and 9, and Philip Hall's theorem).
* `MagnitudeFormula.lean`: Proposition 3.10, `Mag(tM)` as Tsallis entropies plus `#T(⊥)`.
* `PosetMagnitude.lean`, `Counting.lean`: Section 3.2 and Examples 3.3 and 3.4.
* `TsallisBounds.lean`, `EntropyLimit.lean`, `MagnitudeEntropy.lean`, `MagnitudeBounds.lean`:
  Remark 3.11 and the bounds and limits of the Introduction.
* `SubspaceMagnitude.lean`: Remark 3.12.
* `Homology/`: magnitude homology (Sections 3.13 to 3.15).

`SizeFunctions.lean` discusses the size functions of Section 3.1. `FinalRemarks.lean` is
Section 4. `WorkedExample.lean` runs everything on a biased coin with two tokens and cutoff 3.

Conventions.

* `A ∪ {†}` is `Option A`, with `none` for `†`. A model's `next a c` is `p(c | ⊥a)`.
* `p.prob y x` is `π(y | x)`. `p.dist x y` is `d(x, y) = -ln π(y | x)` in `[0, ∞]`.
* `[0, ∞]` with the reversed order and addition is `LawvereBase`, in Mathlib
  `Multiplicative ℝ≥0∞ᵒᵈ`. A commutative monoidal preorder (Definition 2.11) is Mathlib's
  `CommMonoid` with `Preorder` and `IsOrderedMonoid`.
* Matrix inverses use `Ring.inverse`, which is the inverse when the matrix is invertible.
* `tsallisEntropy 1 q` is `0` by Lean's division convention. Every formula that uses it
  multiplies it by `t - 1`, so its value at `t = 1` does not matter.
* Every statement cites the paper's numbering.

Status words: **proved** (a theorem or a construction that typechecks), **defined** (a
definition with no claim attached), **stated, open** (a named `Prop`, not proved), **out of
scope** (with the reason), **refuted** (a counterexample that meets every hypothesis of the
paper), **sanity check** (a small theorem on a concrete model).

## Section 1: Introduction

| Paper | Lean name | Status |
|---|---|---|
| "Every LM defines an enriched category" | see Proposition 2.16 | proved |
| "Hom objects restrict to a probability mass function" | see Proposition 2.9 | proved |
| Magnitude function as Tsallis entropies plus `#T(⊥)` | see Proposition 3.10 | proved |
| `H_t ≥ 0`, `H_t` vanishes on a point mass, `H_t` maximal for the uniform distribution | `tsallisEntropy_nonneg`, `tsallisEntropy_pointMass`, `tsallisEntropy_uniform`, `tsallisEntropy_le_uniform` | proved (for all `t > 0`, `t ≠ 1`) |
| "`H_t` is strictly concave" | none | out of scope: a cited property of Havrda and Charvát, used by no claim of the paper |
| For `t > 1`, `#T(⊥) ≤ Mag(tM)`, attained by a deterministic LM | `LanguageModel.card_terminal_le_magnitudeFunction`, `LanguageModel.magnitudeFunction_of_isDeterministic` | proved (also at `t = 1`) |
| For `t > 1`, `Mag(tM) ≤ (t-1)(n^{1-t}-1)/(1-t) · #(ob \ T(⊥)) + #T(⊥)`, attained by the uniform LM | `LanguageModel.magnitudeFunction_le`, `LanguageModel.magnitudeFunction_uniform` | proved, with `n = #A + 1` |
| `#T(⊥) ≤ lim_{t→∞} Mag(tM) ≤ #ob(M)` | `LanguageModel.tendsto_magnitudeFunction_atTop`, `LanguageModel.card_terminal_le_limit_atTop`, `LanguageModel.limit_atTop_le_card`, `LanguageModel.tendsto_magnitudeFunction_atTop_of_isDeterministic`, `LanguageModel.tendsto_magnitudeFunction_uniform_atTop` | proved; the limit exists for every model |
| Two LMs differing at one prompt `x'` with larger `H_t(p_{x'})` have larger `Mag(tM)` (`t > 1`) | `LanguageModel.magnitudeFunction_lt_of_tsallisEntropy_lt` | proved |
| `lim_{t→0} Mag(tM) = (1 - n) #(ob \ T(⊥)) + #T(⊥)` for the uniform LM, "which is negative" | `LanguageModel.tendsto_magnitudeFunction_uniform_zero`, `LanguageModel.limit_uniform_zero_eq_one` | the limit is proved; "negative" is **refuted**: the value is always `1` |
| Derivative at `t = 1` is a sum of Shannon entropies | see Remark 3.11 | proved |
| Magnitude function as Euler characteristics of magnitude homology | see Proposition 3.14 | proved |

## Section 2.1: tokens and texts

| Paper | Lean name | Status |
|---|---|---|
| The extended alphabet `A ∪ {⊥, †}` | `Symbol` | defined |
| `ob(L≤N)`: strings `⊥a` with `\|a\| ≤ N - 1` and `⊥a†` with `\|a\| < N - 1` | `Text`, `Text.toSymbols`, `Text.length`, `Text.length_le_cutoff` | defined |
| The prefix order makes `L` a poset (a thin category) | `Text.instPartialOrder`, `Text.le_def`, `Text.le_iff` | proved |
| The source of a non-identity arrow is unfinished | `Text.finished_eq_false_of_lt` | proved |
| `L` has an initial object `⊥` | `Text.root`, `Text.root_le` | proved |
| The grading by length; arrows raise the length | `Text.length_le_length`, `Text.length_lt_length`, `Text.layer`, `Text.mem_layer` | proved |
| `L` is free on a tree rooted at `⊥` | `Text.isChain_Iic`, `Text.parent`, `Text.le_parent_of_lt`, `Text.parent_lt_of_lt`, `Text.eq_extend_parent` | proved |
| `L_x`, and `L_x = {x}` for a finished `x` | `Text.extensions`, `Text.mem_extensions`, `Text.extensions_of_finished` | proved |
| `L_x^(1) = {xa : a ∈ A ∪ {†}}` | `Text.extend`, `Text.children`, `Text.covBy_iff_eq_parent`, `Text.covBy_iff_exists_extend`, `Text.children_eq_image`, `Text.sum_children` | proved |
| `L` is finite | the `Fintype (Text A N)` instance in `TextOrder.lean`, `Text.toPair_injective` | proved |

## Section 2.2: language models and `π`

| Paper | Lean name | Status |
|---|---|---|
| An autoregressive LM: a distribution `p_x` on `A ∪ {†}` per prompt | `LanguageModel` | defined |
| Example 2.3, deterministic LM | `LanguageModel.IsDeterministic`, `LanguageModel.ofChoice`, `LanguageModel.isDeterministic_iff`, `LanguageModel.alternating_sanity` | defined, with examples |
| Example 2.4, Markov LM | `LanguageModel.IsMarkov`, `MarkovChain`, `MarkovChain.toLanguageModel`, `MarkovChain.toLanguageModel_isMarkov`, `LanguageModel.isMarkov_iff`, `stickyChain_sanity` | defined, with examples |
| Example 2.4, homogeneous irreducible chains have a stationary distribution | none | out of scope: standard Markov chain theory that the paper cites |
| Example 2.5, n-gram LM; Markov is 2-gram | `LanguageModel.IsNGram`, `LanguageModel.isNGram_two_iff_isMarkov`, `repeatStopper_sanity` | proved |
| Example 2.6, large language models | none | out of scope: a description of real neural networks, with no mathematical claim |
| Definition 2.7, terminating states `T(x)` | `Text.IsTerminal`, `Text.terminatingStates`, `Text.mem_terminatingStates_iff`, `Text.isTerminal_iff_isMax` | defined; its two cases proved |
| Definition 2.8, `π(y \| x)` | `LanguageModel.prob`, `LanguageModel.pathProb`, `LanguageModel.prob_eq_prod` (Equation 1's product form), `LanguageModel.prob_true_stop_from_root` | defined |
| `π(x \| x) = 1` | `LanguageModel.prob_self` | proved |
| Proposition 2.9, `π(- \| x)` is a probability on `T(x)` | `LanguageModel.sum_prob_terminatingStates`, `LanguageModel.outputPMF`, `LanguageModel.outputPMF_apply` | proved (also for finished `x`) |

## Sections 2.10 to 2.17: enriched categories

| Paper | Lean name | Status |
|---|---|---|
| Definition 2.11, commutative monoidal preorder | Mathlib's `CommMonoid`, `Preorder`, `IsOrderedMonoid`; `tensor_le_tensor` | proved (the paper's two-argument form) |
| Example 2.12, `([0, 1], ≤, ·, 1)` | `unitInterval` with Mathlib's instances | proved |
| Example 2.13, `([0, ∞], ≥, +, 0)` | `LawvereBase`, `LawvereBase.ofDist`, `LawvereBase.toDist` | proved |
| Definition 2.14, `V`-category | `VCategory`, `VCategory.map` | defined |
| Equation 6, `π(y\|x) π(z\|y) = π(z\|x)` along chains | `LanguageModel.prob_mul` | proved |
| Composition inequality, and footnotes 3 and 4 (it can be strict) | `LanguageModel.prob_mul_le`, `WorkedExample.prob_mul_lt` | proved |
| Proposition 2.16, the `[0, 1]`-category `L` | `LanguageModel.unitIntervalCategory` | proved |
| `-ln : [0, 1] → [0, ∞]` is an isomorphism | `negLog`, `expNeg`, `negLogHom`, `negLogHom_monotone`, `negLogEquiv`, `expNeg_antitone`, `negLog_expNeg`, `expNeg_negLog` | proved |
| Section 2.17, the `[0, ∞]`-category `M`, `d(x, y) = -ln π(y \| x)` | `LanguageModel.dist`, `LanguageModel.lawvereCategory`, `LanguageModel.lawvereCategory_hom` | proved |
| Triangle inequality, `d(x, x) = 0`, infinite distance to non-extensions | `LanguageModel.dist_triangle`, `LanguageModel.dist_self`, `LanguageModel.dist_eq_top_of_not_le`, `LanguageModel.toLawvereMetric` | proved |

## Section 3.1: magnitude

| Paper | Lean name | Status |
|---|---|---|
| Definition 3.1, size function, zeta function, Möbius inversion, magnitude (Equation 7) | `SizeFunction`, `VCategory.zeta`, `VCategory.HasMobiusInversion`, `VCategory.mobius`, `VCategory.magnitude` | defined |
| `‖x‖_t = e^{-tx}` is a size function; the case `t = ∞` | `expSize`, `expScaled`, `expSizeTop` | proved |
| "every size function is of the form `e^{-tx}` for some `t ∈ ℝ ∪ {∞}`" | `exists_size_ne_exp`, `exists_rat_linear_one_sqrt_two`, `additiveSize`, `additiveSize_mulLeft` | **refuted** (see errors) |
| The scaled space `tC` and `Mag(tC)` | `VCategory.scale`, `VCategory.zeta_scale`, `LanguageModel.magnitudeFunction` | proved |

## Section 3.2: magnitude of posets

| Paper | Lean name | Status |
|---|---|---|
| Incidence algebra, `ζ_P`, `μ_P` and its recursion | Mathlib's `IncidenceAlgebra.zeta`, `IncidenceAlgebra.mu`, `IncidenceAlgebra.mu_apply` | proved in Mathlib |
| A poset is enriched over truth values; its zeta matrix | `TruthValue`, `truthSize`, `posetCategory`, `posetCategory_zeta`, `posetCategory_zeta_eq_incidence` | proved |
| `μ_L` is the incidence-algebra Möbius function and satisfies the recursion | `Text.mu_eq_posetMobius`, `Text.posetMobius_recursion` | proved |
| Example 3.3, `μ_L(x, x) = 1`, `μ_L(x, xa) = -1`, `μ_L = 0` two or more steps up | `Text.posetMobius_self`, `Text.posetMobius_extend`, `Text.posetMobius_eq_zero_of_length`, `Text.posetMobius_of_not_le`, `Text.inverse_posetZeta` | proved |
| Example 3.4, `Mag(L) = 1` | `Text.magnitude_posetCategory_eq_card_sub`, `Text.magnitude_posetCategory` | proved |
| Example 3.4, the counts `#L^(i)`, `#ob(L)` and the two closed forms | `Text.card_layer`, `Text.card_layer_zero`, `Text.card_text`, `Text.card_text_eq_sum_layers`, `Text.card_terminal`, `Text.card_nonterminal`, `Text.card_text_closed_form`, `Text.card_nonterminal_mul_closed_form`, `Text.card_text_bool_three` | proved |

## Section 3.5: Möbius function and magnitude function of `M`

| Paper | Lean name | Status |
|---|---|---|
| `ζ_t(x, y) = e^{-t d(x, y)} = π(y \| x)^t` | `LanguageModel.zeta`, `LanguageModel.zeta_apply` | proved (`t > 0`) |
| Proposition 3.6, `ζ_t` is invertible | `LanguageModel.isUnit_zeta`, `LanguageModel.hasMobiusInversion`, `LanguageModel.zeta_mul_zetaInverse`, `LanguageModel.zetaInverse_mul_zeta` | proved |
| Proposition 3.6, Equation 8 (sum over non-degenerate paths) | `LanguageModel.inverse_zeta_apply_eq_sum_chains`, `Text.chains`, `pow_apply_eq_sum_pathWeight`, `Text.strictZeta_pow_apply` | proved |
| Equation 9 (Rota's expansion), finiteness of the sum | `Text.inverse_weightedZeta_eq_geom_sum`, `Text.strictZeta_pow_eq_zero` | proved |
| Corollary 3.8 | `LanguageModel.inverse_zeta_eq_mul_inverse_posetZeta`; by the paper's route through Philip Hall's theorem: `Text.inverse_posetZeta_eq_sum_card_chains`, `Text.posetMobius_eq_sum_card_chains`, `LanguageModel.inverse_zeta_eq_mul_inverse_posetZeta_via_chains` | proved |
| Corollary 3.9 | `LanguageModel.zetaInverse`, `LanguageModel.inverse_zeta_apply`, `LanguageModel.inverse_zeta_eq_zetaInverse`, `LanguageModel.mobius_eq_zetaInverse` | proved |
| Remark 3.7 | none | out of scope: speculation about non-poset categories |
| Equation 10 | `LanguageModel.magnitudeFunction_eq_card_sub_sum_children`, `LanguageModel.magnitudeFunction_eq_card_sub_sum` | proved |
| Proposition 3.10 | `LanguageModel.magnitudeFunction_eq_tsallis`, `LanguageModel.magnitudeFunction_one`, `LanguageModel.exists_model_magnitudeFunction_cutoff_two` | proved (also at `t = 1`) |
| Remark 3.11, `lim_{t→1} H_t(p) = H(p)` | `tendsto_tsallisEntropy_one`, `hasDerivAt_sum_rpow`, `shannonEntropy_eq_neg_deriv` | proved |
| Remark 3.11, Equation 12, `f'(1) = ∑ H(p_x)` | `LanguageModel.hasDerivAt_magnitudeFunction_one`, `LanguageModel.deriv_magnitudeFunction_one`, `LanguageModel.hasDerivAt_magnitudeFunction` | proved |
| Remark 3.11, `f(t) = #ob(M) - ∑ Z_x(t)` and `H(p_x) = -Z_x'(1)` | `LanguageModel.partitionFunction`, `LanguageModel.magnitudeFunction_eq_card_sub_partitionFunction`, `hasDerivAt_sum_rpow_one` | proved |
| Remark 3.11, Gibbs state and `E_ρ(E) = -d/dt ln Z̃ = f'(t)/Z̃(t)` | `LanguageModel.energy`, `LanguageModel.gibbsState`, `LanguageModel.sum_gibbsState`, `LanguageModel.meanEnergy`, `LanguageModel.meanEnergy_eq_deriv_div`, `LanguageModel.hasDerivAt_log_partitionFunction` | proved |
| Remark 3.12, the subspace `M_x` and `Mag(tM_x)` | `LanguageModel.subspaceCategory`, `LanguageModel.subspaceCategory_zeta`, `LanguageModel.inverse_subspaceZeta`, `LanguageModel.subspaceMagnitude_eq_tsallis` | proved |

## Sections 3.13 to 3.15: magnitude homology

| Paper | Lean name | Status |
|---|---|---|
| Generators `G_{k,ℓ}` and chains `MC_{k,ℓ} = ℤ[G_{k,ℓ}]` | `LanguageModel.IsGenerator`, `LanguageModel.Generator`, `LanguageModel.Chains`, `LanguageModel.finrank_chains` | defined |
| The differential `∂ = ∑_{0<i<k} (-1)^i ∂^i`, `∂ ∘ ∂ = 0` | `LanguageModel.face`, `LanguageModel.boundary`, `LanguageModel.boundary_boundary` | proved |
| Magnitude homology `H_{k,ℓ}` | `LanguageModel.Homology`, `LanguageModel.cycles`, `LanguageModel.boundaries`; as a Mathlib chain complex: `LanguageModel.magnitudeComplex` | defined |
| The finitely many lengths `ℓ` | `LanguageModel.lengths`, `LanguageModel.mem_lengths_iff` | proved |
| Proposition 3.14 | `LanguageModel.magnitudeFunction_eq_sum_euler` | proved |
| `H_{0,0}` free on `ob(M)`, `H_{0,ℓ} = 0` for `ℓ > 0` | `LanguageModel.homologyZeroZeroEquiv`, `LanguageModel.basisHomologyZeroZero`, `LanguageModel.finrank_homology_zero_zero`, `LanguageModel.subsingleton_homology_zero`, `LanguageModel.finrank_homology_zero_of_pos` | proved |
| `H_{1,ℓ}` free on pairs `x ≠ y` with `d(x, y) = ℓ` and nothing strictly between | `LanguageModel.CoveringPair`, `LanguageModel.covBy_and_dist_eq_iff`, `LanguageModel.homologyOneEquiv`, `LanguageModel.basisHomologyOne`, `LanguageModel.finrank_homology_one` | proved |
| Equation 14 | `LanguageModel.magnitudeFunction_eq_finrank_sub` | proved |
| Conjecture: higher homology groups vanish | `LanguageModel.subsingleton_homology_of_two_le`, `LanguageModel.finrank_homology_of_two_le`, `LanguageModel.boundary_homotopy_add_homotopy_boundary` | **proved** (the conjecture is true) |
| Remark 3.15 | none | out of scope: commentary |
| Sanity checks: nonzero `H_1`, nonzero `MC_2` with `H_2 = 0`, nonzero `H_{0,0}` | `HomologyExamples.finrank_homology_one_pos`, `HomologyExamples.chains_two_nontrivial_homology_two_zero`, `HomologyExamples.finrank_homology_zero_zero_pos` | sanity check |

## Section 4: final remarks

| Paper | Lean name | Status |
|---|---|---|
| Perplexity `PPL(y) = 1 / ζ_{1/n}(⊥, y)` | `LanguageModel.logPathProb`, `LanguageModel.perplexity`, `LanguageModel.perplexity_eq_inv_zeta`, `WorkedExample.perplexity_textHT` | proved |
| Diversity `H(M, p, ζ)`, and on `π(- \| x)` restricted to `T(x)` it is Shannon entropy | `LanguageModel.diversity`, `LanguageModel.diversity_eq_shannonEntropy`, `LanguageModel.diversity_terminatingStates`, `WorkedExample.diversity_halfHalf` | proved |
| The copresheaf category `M̂` and its magnitude | none | out of scope: a suggestion for future work |
| The diversity rate tends to the Kolmogorov–Sinai entropy | none | out of scope: a sketch ("one can verify") that needs the ergodic theory of Markov chains |

## Worked example

| Item | Lean name | Status |
|---|---|---|
| A biased coin that may stop, two tokens, `N = 3` | `WorkedExample.coinModel` | defined |
| `Mag(tM) = 10 - 3((1/2)^t + 2(1/4)^t)`; `Mag(M) = 7 = #T(⊥)`; `Mag(2M) = 71/8` two ways | `WorkedExample.magnitudeFunction_coin`, `WorkedExample.magnitudeFunction_coin_one`, `WorkedExample.magnitudeFunction_coin_two`, `WorkedExample.magnitudeFunction_coin_two_via_tsallis` | proved |

## Hypotheses added beyond the paper

* `N ≥ 1` wherever the text `⊥` is named (`Text.root hN`). With `N = 0` there are no texts.
* `t > 0` for every statement about `ζ_t`, as in the paper. Lean's `0 ^ 0 = 1` would break
  `ζ_0` on non-comparable pairs.
* Definition 3.1 takes `R` a semiring and uses `Ring.inverse` for `ζ⁻¹`. The magnitude is only
  meaningful under `VCategory.HasMobiusInversion`, which the paper also assumes.
* The Introduction's bounds use `n = #A + 1`, the number of possible next symbols. The paper
  calls `n` "the size of the token set" and then says `n > 1` "unless `†` is the only token
  besides `⊥`", which fixes this reading.
* `VCategory.scale t` uses `ENNReal.ofReal t`, so it is the paper's `tC` only for `t ≥ 0`.
* Equation 9 sums `k` up to a bound `K ≥ N` instead of over all `k ≥ 0`. The terms with
  `k ≥ N` vanish (`Text.strictZeta_pow_eq_zero`), so nothing is lost.
* The strict monotonicity claim of the Introduction assumes the changed prompt `x'` is
  non-terminal. The paper leaves this implicit; at a terminal prompt nothing changes.
* The Gibbs state of Remark 3.11 needs `2 ≤ N`. Otherwise there are no non-terminal texts
  and `Z̃ = 0`.
* The `t → ∞` limit of the uniform model equals `#ob(M)` only for a nonempty alphabet. With
  no tokens it is `#T(⊥)`.
* Proposition 3.14 sums over the lengths `ℓ` for which some generator set `G_{k,ℓ}` is
  nonempty (`LanguageModel.lengths`). The paper writes "`⋃_{k≥0} MC_{k,ℓ}(M) ≠ ∅`", but a
  group is never empty, so we read it this way.

## Errors in the paper

1. **Size functions on `[0, ∞]` (Section 3.1).** The paper says: "For V = [0, ∞], every size
   function is of the form ∥x∥_t = e^{−tx} for some t ∈ R ∪ {∞}." Definition 3.1 asks a size
   function only to be multiplicative and invariant under isomorphism. With `R = ℝ`, a
   `ℚ`-linear `g : ℝ → ℝ` with `g 1 = 0` and `g √2 = 1` gives the size function `e^{-g(x)}`
   (and `0` at `∞`). It takes the value `1` at `x = 1`, which forces `t = 0`, but not at
   `x = √2`; and it is not the `t = ∞` function either (`exists_size_ne_exp`). The claim needs
   a regularity condition such as measurability or monotonicity. Nothing else in the paper
   depends on it.
2. **The `t → 0` limit for the uniform model (Introduction).** The paper says: "for a
   maximally random LM, we have lim_{t→0} Mag(tM) = (1 − n) · #(ob(M) \ T(⊥)) + #(T(⊥)), which
   is negative (since n > 1, unless † is the only token besides ⊥)." The limit is right, but
   its value is always `1`. Example 3.4's counts give `#T(⊥) = #A · K + 1` with
   `K = #(ob(M) \ T(⊥))`, so `(1 - n) K + #T(⊥) = 1` (`LanguageModel.limit_uniform_zero_eq_one`).
   This holds for every alphabet and every cutoff `N ≥ 1`, so it is not an edge case. It also
   matches the poset picture: as `t → 0`, `ζ_t` tends to the zeta matrix of `L`, whose
   magnitude is `1` (Example 3.4).
3. **The conjecture of Section 3.15 is true.** The paper says: "We conjecture that higher
   homology groups vanish." We prove `H_{k,ℓ}(M) = 0` for `k ≥ 2`. Inserting the first symbol
   on the way from `y₀` to `y_k` is a contracting homotopy in degrees `k ≥ 2`.
   Prior work: Theorem 5.11 of Asao and Wakatsuki (arXiv 2408.12147) gives a basis of magnitude
   homology for geodetic quasi metric spaces when `ℓ > 0`. Applied to these categories it gives the
   same vanishing when every next-token probability is below 1. The paper does not cite it.

Slips that do not change any result:

* Definition 2.8, the worked case: "when N > 5, the probability of generating the output
  b = a1 a2 a3 a4 a5" uses the text `⊥a₁a₂a₃a₄a₅†` of length 7, so it needs `N ≥ 7`.
* Example 2.4: "a matrix Pn ... which has positive entries" means nonnegative entries.
* Example 3.4: "for each i ≤ 1, L^(i) is comprised of" means `i ≥ 1`.
* Proof of Proposition 3.6: "(ζ_t − δ)(x, y) = π(x, y)^t" means `π(y | x)^t`.
* Remark 3.11: "internal energy E(x, a) = d(x, a)" means `d(x, xa)`.
* Remark 3.12: "its magnitude function is given by ζ_{Mx} = ..." means its zeta function, and
  "y ∈ L_y^(1)" means `z ∈ L_y^(1)`.
* Section 4: the perplexity is written `PPL(x)` for a sequence named `y`, and the
  Kolmogorov–Sinai formula mixes `n` and `N`.

## Shared code and bridges

* `negLog`, `expNeg`, `negLogEquiv` and their lemmas are aliases of the shared ones in
  `LeanInterp/Common/LawvereMetric.lean`. `LanguageModel.toLawvereMetric` is now a shared
  `LeanInterp.LawvereMetric`, and `Enrichment` no longer imports the Wanderings formalization.
* New in `Enrichment`: `lawvereMetricEquiv` (a `LawvereBase`-category is the same thing as a
  Lawvere metric), `LanguageModel.lawvereMetricEquiv_toLawvereMetric` (it sends `d` to `M`),
  `LanguageModel.dist_eq_zero_iff` (`d(x, y) = 0` exactly when `π(y | x) = 1`) and
  `LanguageModel.toLawvereMetric_isSkeletal`.
* `tsallisEntropy`, `shannonEntropy`, `sub_one_mul_tsallisEntropy` (`Entropy`) and
  `nonempty_of_sum_eq_one` (`TsallisBounds`) are aliases of
  `LeanInterp/Common/Information.lean`; `le_one_of_sum_eq_one` is proved from it.
* Bridges to Rios-Sialer's *Wanderings* (`LeanInterp/Bridges/TextMagnitudeWanderings.lean`,
  listed in `LeanInterp/Bridges/STATUS.md`): the text metric is an asymmetric Lawvere metric in
  which gaps can be measured; the slope of the magnitude function at `t = 1` (Eq. 12) is
  `∑_x (ln (#A + 1) - D(p_x ‖ u))`, so it is largest exactly for uniform next-symbol
  distributions.

`LeanInterp/Bridges/ProbabilisticModels.lean` (rows in `LeanInterp/Bridges/STATUS.md`) puts the
language models of Bradley and Vigneaux into Lorenz and Tull's compositional models in `DStoch`,
shows that coarsening texts is a downward abstraction exactly when the step kernel is lumpable, and
relates Zhu et al.'s stochastic intervention to Lorenz and Tull's interventions by a state.

* `Bridges/LLMTextMagnitude.lean` (rows in `LeanInterp/Bridges/STATUS.md`): a transformer is a
  language model here, and its text distance is read off its logits.
