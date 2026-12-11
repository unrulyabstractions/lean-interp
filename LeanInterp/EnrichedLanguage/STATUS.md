# Status: Bradley, Terilla and Vlassopoulos, *An enriched category theory of language: from syntax to semantics* (arXiv:2106.07890)

This folder formalizes the whole paper: Sections 2 to 5, and the unenriched constructions of
Section 1. Every file builds with no placeholder proofs and no added axioms. The paper is the
predecessor of Bradley and Vigneaux (`LeanInterp/TextMagnitude/`), and we reuse that folder: the
syntax category is its `LanguageModel.unitIntervalCategory`, and `[0, 1]`-categories are its
`VCategory I`. One claim of the paper is refuted (enriched Cartesian closure, Section 4.4) and
one equation is misstated (Equation 8). See "Errors in the paper".

## How to read this formalization

Read in this order.

1. `Closed.lean`: the unit interval is monoidal closed. The internal hom is
   `ihom a b = [a, b]`, truncated division. The closure property `a b ≤ c ↔ a ≤ [b, c]`
   (`mul_le_iff_le_ihom`) is the tool for every later proof.
2. `Copresheaf.lean`: copresheaves, the semantic category `Ĉ`, representables and the enriched
   Yoneda lemma. It works for any `[0, 1]`-category `C : VCategory I Obj`.
3. `Limits.lean`: weighted limits and colimits over any discrete index, then the binary case
   (Theorems 2 and 3) and Lemma 4.
4. `Implication.lean`: the implication `[f, g]`, Theorem 4, and the
   adjunction that holds only on representables.
5. `Metric.lean`: Section 5. `-ln` carries every statement to generalized metric spaces, and
   `(min, +)` gives the tropical structure.
6. `SubtextOrder.lean`, `SyntaxCategory.lean`: the syntax category of a language model, and
   where the paper's definitions differ from Bradley and Vigneaux.

Conventions.

* `I` is Mathlib's `unitInterval`. The hom of a category is `C.hom x y`.
* `funHom f g` is `Ĉ(f, g) = inf_c [f c, g c]`. It is defined for any two functions into `I`.
* `nl a` is `-ln a` in `[0, ∞]`, the shared `LeanInterp.negLog`.
* Weights `w` in weighted products are values of `I`. The paper's `min {a / w, 1}` is `[w, a]`,
  which also covers `w = 0`.

Status words: **proved**, **defined**, **refuted** (a counterexample that meets every hypothesis
of the paper), **misstated** (a printed equation that fails as written, with its true form
proved), **out of scope** (with the reason).

## Section 2.1: enriched categories over `[0, 1]`

| Paper | Lean name | Status |
|---|---|---|
| Definition 1, commutative monoidal preorder | Mathlib `CommMonoid` with `IsOrderedMonoid`; `TextMagnitude.tensor_le_tensor` | proved (reused) |
| Definition 2, `V`-category | `TextMagnitude.VCategory` | defined (reused) |
| Definition 3, closed monoidal preorder | `ClosedMonoidalPreorder` | defined |
| A closed `V` is enriched over itself | `ClosedMonoidalPreorder.selfEnriched` | proved |
| Lemma 1, `[0, 1]` is closed with `[a, b] = b / a` if `b < a`, else `1` | `ihom`, `mul_le_iff_le_ihom`, instance `ClosedMonoidalPreorder I`, `coe_ihom`, `ihom_zero_left` | proved |
| Equation 7, the closure property | `mul_le_iff_le_ihom`, `gc_ihom` | proved |
| `[0, 1]` is enriched over itself | `ClosedMonoidalPreorder.selfEnriched`, `ihom_mul_ihom_le` | proved |
| Products are minima, coproducts maxima in `[0, 1]` | `Limits.lean`, `product_apply`, `weightedCoproduct_apply` | proved |
| A thin category is a `[0, 1]`-category | `thinCategory` | proved |
| `2 = {0, 1}` is closed | `ihom_mem_two` | proved |

## Section 2.2: the syntax category

| Paper | Lean name | Status |
|---|---|---|
| Definition 4, `L(x, y) = π(y \| x)` | `LanguageModel.syntaxCategory` (abbreviation of `unitIntervalCategory`) | defined (reused) |
| Equation 8, `π(z\|y) π(y\|x) = π(z\|x)` | `eq_eight_of_chain` (chains), `LanguageModel.prob_mul_le` (all triples) | proved for `x ≤ y ≤ z`; **misstated** for all triples, `eq_eight_fails` |
| "`L` is a `[0, 1]`-category" | `LanguageModel.unitIntervalCategory` | proved (reused) |
| "If `x` is not a subtext of `y` then `π(y \| x) = 0`" | `LanguageModel.prob_of_not_le` | proved (prefix order) |
| `x ≤ c` means "subtext" | `isInfix_toSymbols_iff`, `infix_not_prefix_example` | differs from the examples, see below |

## Section 3: copresheaves and Yoneda

| Paper | Lean name | Status |
|---|---|---|
| Definition 5, enriched functor | `EnrichedFunctor` | defined |
| Definition 6, copresheaf | `Copresheaf`, `Copresheaf.mul_le`, `Copresheaf.ofMulLe` | defined |
| Lemma 2, `Ĉ(f, g) = inf_c [f c, g c]` and `Ĉ` is enriched | `funHom`, `semanticCategory`, `funHom_self`, `funHom_comp_le`, `le_funHom_iff` | proved |
| Lemma 3, `h^x = C(x, -)` is a copresheaf | `representable` | proved |
| Definition 7, representable | `representable`, `representable_apply` | defined |
| Definition 8, `L̂` | `semanticCategory` | defined |
| Equation 12, `h^x(c) = π(c \| x)` or `0` | `representable_syntax_apply` | proved |
| Theorem 1, enriched Yoneda lemma | `funHom_representable` | proved |
| Corollary 1, `Ĉ(h^x, h^y) = C(y, x)` | `yoneda_hom`, `yoneda_fullyFaithful` | proved |
| Corollary 2, `C^op` embeds in `Ĉ` | `opCategory`, `yonedaFunctor` | proved |
| "faithfully embeds" (Section 3.2): injective on objects | `representable_injective` (for skeletal `C`), `representable_syntax_injective` | proved |
| "Continuing an expression restricts its contexts" | `weight_mul_representable_le` | proved |

## Section 4: operations on copresheaves

| Paper | Lean name | Status |
|---|---|---|
| Definition 9, weighted limit and colimit | `IsWeightedLimit`, `IsWeightedColimit` | defined, for any discrete index |
| Weighted limits and colimits are unique | `IsWeightedLimit.unique`, `IsWeightedColimit.unique` | proved |
| Definition 10 and Theorem 2, `(w₁, f) × (w₂, g) = min {f c / w₁, g c / w₂, 1}` | `weightedProduct`, `weightedProduct_apply`, `coe_weightedProduct_apply`, `weightedProduct_hom`, `weightedLimit_isWeightedLimit` | proved |
| Equation 19, support of the weighted product | `coe_weightedProduct_apply` with `representable_syntax_apply` | proved |
| Definition 11 and Theorem 3, `(w₁, f) ⊔ (w₂, g) = max {w₁ f c, w₂ g c}` | `weightedCoproduct`, `weightedCoproduct_apply`, `weightedCoproduct_hom`, `weightedColimit_isWeightedColimit` | proved |
| Lemma 4, `Ĉ(h, f × g) = Ĉ(h, f) × Ĉ(h, g)` | `product_hom`, `product_apply` | proved |
| Definition 12, `[f, g](c) = Ĉ(h^c × f, g)` | `implication`, `implication_apply` | defined |
| Lemma 5, `[f, g]` is a copresheaf | `implication` | proved |
| "`[f, -]` is right adjoint to `- × f`; `L̂` is enriched Cartesian closed" | `funHom_representable_implication` (representables), `funHom_product_le_funHom_implication` (one direction) | **refuted** for all `h`: `not_adjunction`, `not_adjunction_syntax` |
| Theorem 4, formula for `[h^x, h^y](c)` | `implication_representable` | proved |
| Remark after Theorem 4, `c ⊇ x` but `c ⊉ y` gives `0` | `implication_representable_eq_zero` | proved |
| Definition 13, `x ⇒ y` | `implies` | defined |
| Section 1.3.3, unenriched implication | `thin_implication_eq_one_iff`, `ihom_eq_one_iff` | proved |
| Modus ponens | `implication_mul_le` (product of values); with the minimum it fails: `not_product_implication_le` | proved / refuted |

## Section 5: the metric interpretation

| Paper | Lean name | Status |
|---|---|---|
| `-ln` is an isomorphism `[0, 1] ≅ [0, ∞]` | `nl`, `nl_mul`, `nl_le_nl_iff`, `nlOrderIso` (with the shared `negLogEquiv`) | proved (reused) |
| `[a, b]` becomes `max {b - a, 0}` | `nl_ihom` | proved |
| `M(x, y) = -ln L(x, y)` is a `[0, ∞]`-category | `categoryMetric`; `LanguageModel.lawvereCategory` | proved |
| "Both inequalities in `M` are equalities" | `LanguageModel.dist_triangle` (inequality) | **misstated**: `triangle_not_equality` |
| Copresheaves of `M` are contractions | `IsContraction`, `isContraction_iff` | proved |
| `M̂(f, g) = sup_x max {g x - f x, 0}` | `nl_funHom`, `LeanInterp.logRatioDistance` | proved |
| Yoneda embedding of `M` is an isometry | `logRatioDistance_representable` (and `LeanInterp.LawvereMetric.logRatioDistance_yoneda`) | proved |
| Theorem 5, weighted product `max {f c - w₁, g c - w₂, 0}` | `nl_weightedProduct` | proved |
| Theorem 5, weighted coproduct `min {f c + w₁, g c + w₂}` | `nl_weightedCoproduct` | proved |
| Definition 14, tropical semiring `([0, ∞], min, +)` | none: the module laws of Theorem 6 are stated directly on `ℝ≥0∞` with `min` and `+` | defined by its operations |
| Theorem 6, commutative monoid and module over `([0, ∞], min, +)` | `tropicalAdd`, `tropicalAdd_comm`, `tropicalAdd_assoc`, `tropicalAdd_zero`, `tropicalSmul`, `tropicalSmul_min`, `tropicalSmul_add`, `tropicalSmul_tropicalAdd`, `tropicalSmul_zero`, `IsContraction.tropicalAdd`, `IsContraction.tropicalSmul`, `nl_coproduct_trivial` | proved |
| Metric completion, phylogenetic trees (Section 5.1 remarks) | none | out of scope: conjectures and speculation, no statement |

## Sections 1 and 6: introduction, conclusion

| Paper | Lean name | Status |
|---|---|---|
| Section 1.2, the thin category of substrings, `h^x` and principal ideals | `thinCategory`, `infix_not_prefix_example` | proved |
| Sections 1.3.1 and 1.3.2, products and coproducts of copresheaves | `Limits.lean` with `thinCategory` | proved (enriched version) |
| Section 1.3.3, Cartesian closure and implication | `thin_implication_eq_one_iff` | proved |
| Section 2.2, the maps `L → D → L̂` through density operators of [BV20] | none | out of scope: `D` is not defined in this paper |
| Section 6, applications, tropical neural networks, density operators | none | out of scope: prose about future work |

## Errors in the paper

**1. Section 4.4: `L̂` is not enriched Cartesian closed (refuted).** The paper says `[f, -]` is
enriched right adjoint to `- × f`, so `L̂(h × f, g) = L̂(h, [f, g])`. It argues that equality on
representables (true, by Yoneda) gives equality for all copresheaves. It does not. The
one-direction `L̂(h × f, g) ≤ L̂(h, [f, g])` holds (`funHom_product_le_funHom_implication`).
The converse fails in every `[0, 1]`-category with an object, in particular in the syntax
category of every language model: take `h = f = 1/2` and `g = 1/4` constant. Then
`L̂(h × f, g) = 1/2` and `L̂(h, [f, g]) = 1` (`not_adjunction`, `not_adjunction_syntax`).
*Adversarial check.* The hypotheses of the paper are that `L` is the syntax category and that
`h, f, g` are copresheaves. Constant functions are copresheaves, since `C(x, y) a ≤ a`. The
product `×` is the weighted product with weights `1`, which is the pointwise minimum
(`product_apply`), as the paper says before Lemma 4. We checked that the paper does not mean a
different product: `[0, 1]` is closed for multiplication, and the paper's own Equation 21 uses the
minimum. In the one-object case the claim would say that the right adjoint of `min {h, f}` is
truncated division, which is the right adjoint of `h f`. So the failure is not an artifact of
our reading. Lemma 5 (`[f, g]` is a copresheaf) is true as stated, and so is Theorem 4.
Modus ponens with the minimum also fails (`not_product_implication_le`); the true form is
`[f, g](c) · f(c) ≤ g(c)` (`implication_mul_le`). Verdict: **confirmed error**.

**2. Equation 8 and Section 5: "equalities" (misstated).** The paper writes
`π(z | y) π(y | x) = π(z | x)` for all texts, and says the enrichment inequalities hold "with
equal", and the same for `M`. The equation holds when `x ≤ y ≤ z` (`eq_eight_of_chain`). For
all triples only `≤` holds. If `y < x = z`, the left side is `0` and the right side is `1`
(`eq_eight_fails`, with the uniform model on `Bool` as a concrete instance), and
`d(x, y) + d(y, x) = ∞ ≠ 0 = d(x, x)` (`triangle_not_equality`). The conclusion that `L` is a
`[0, 1]`-category is unaffected. *Adversarial check.* The only reading that saves the equation is
"for `x ≤ y ≤ z`", which is the missing hypothesis. Verdict: **confirmed misstatement of low
severity**, not a wrong theorem.

**3. Proof of Lemma 5 (wording, not an error).** The proof calls
`C(c, d) a ≤ b` and `C(c, d) (a × e) ≤ (b × e)` "equivalent". Only the forward direction is true
(`lemma5_step_not_equivalence`), and only it is needed.

## Where the paper and Bradley and Vigneaux differ

| Point | Paper | Bradley and Vigneaux | Lean |
|---|---|---|---|
| Order on texts | "subtext" (substring), examples such as `red` to `bright red ruby` | prefix | `isInfix_toSymbols_iff`: equal on texts that start with `⊥`; `infix_not_prefix_example`: different on raw strings |
| End symbol and cutoff | none | `†` and cutoff `N` | `Text`; finished texts are maximal (`Text.finished_eq_false_of_lt`) |
| Equation 8 | for all texts | chains only (Equation 6) | `eq_eight_of_chain`, `eq_eight_fails` |
| Objects and homs | `L(x, y) = π(y \| x)` | the same | `Bridges/EnrichedLanguageMagnitude.lean`: `syntaxCategory_eq` |

## Shared code and bridges

Shared with `TextMagnitude`: `VCategory`, `LanguageModel.unitIntervalCategory`,
`LanguageModel.lawvereCategory`, `LanguageModel.toLawvereMetric`, `LawvereBase`,
`negLogHom`, `LanguageModel.prob_mul`, `LanguageModel.prob_mul_le`, `Text` and its order. Shared
with `Common`: `LeanInterp.negLog`, `negLogEquiv`, `internalHom`, `logRatioDistance`, and its
Yoneda lemma. We did not edit any of these files. Mathlib: `unitInterval`, `GaloisConnection`,
`OrderIso`. We did not connect `VCategory I` to Mathlib's
`CategoryTheory.EnrichedCategory`: that needs `[0, 1]` as a monoidal category, which we did not
build. We use the existing `VCategory` throughout, as the brief allows.

| Bridge | Statement | Lean names |
|---|---|---|
| Bradley and Vigneaux | Same category; `M` is their metric; magnitude depends only on `L`; magnitude survives the Yoneda embedding | `Bridges/EnrichedLanguageMagnitude.lean`: `syntaxCategory_eq`, `categoryMetric_syntaxCategory`, `lawvereCategory_eq_map`, `magnitudeFunction_eq_of_syntaxCategory_eq`, `magnitude_representables` |
| Wanderings Section 6 | The semantic distance is `-ln` of the hom of `L̂`, for every pair of functions | `Bridges/EnrichedLanguageWanderings.lean`: `semanticDistance_eq_nl_funHom`, `semanticDistance_representable`, `semanticDistance_representable_eq_dist`, `semanticDistance_eq_zero_iff`, `semanticDistance_product_left`, `semanticDistance_coproduct_right` |
| Transformer | `L` and `L̂` depend on the logits only up to a shift per prompt, and determine them up to a shift on every prompt with `\|a\| + 2 ≤ N` | `Bridges/EnrichedLanguageTransformer.lean`: `softmax_add_const`, `syntaxCategory_eq_iff_logit_shift`, `logit_shift_of_representable_hom_eq`, `softmax_le_exp_two_mul` |

## Open

Nothing from the paper is left unproved except the items marked out of scope. We did not prove
that `L̂` is complete and cocomplete in a general `[0, 1]`-category beyond the weighted products,
coproducts and implication that the paper constructs.
