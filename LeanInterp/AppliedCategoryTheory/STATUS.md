# Status: Bradley, *What is applied category theory?* (arXiv:1809.05923v2, 2018)

The paper is expository. It presents two themes (functorial semantics, compositionality), two
constructions (monoidal and compact closed categories, decorated cospans) and two examples
(chemical reaction networks after Baez and Pollard, and the DisCoCat model of Coecke, Sadrzadeh
and Clark). We formalize every mathematical claim of the language example, the compact closed
structure of Section 2.1, Definition 2.2, and the group representation of Section 1.1. The
chemistry example (Theorems 3.1 to 3.3) is out of scope: neither the library nor Mathlib has
Petri nets, open dynamical systems or decorated cospans. Every file builds with no placeholder
proofs and no added axioms.

We found one confirmed error and three smaller ones, listed in "Errors in the paper". The main
one: the closing remark says that pregroup semantics in `FVect` forces one-dimensional spaces.
The argument gives dimension at most one, and the zero-dimensional case occurs on the paper's
own toy grammar.

## How to read this formalization

Read in this order.

1. `Pregroup.lean`: the class `Pregroup` (Section 3.2) and its algebra. Residuation
   `a b ≤ c ↔ a ≤ c bˡ`, uniqueness of duals, `p pʳ p = p`.
2. `PregroupCategory.lean`: a pregroup is a thin monoidal category with left and right duals,
   that is a compact closed category (Definition 2.1, Mathlib's `RigidCategory`).
3. `MonotoneMaps.lean`: Example 3.4 with its Galois connections and closed forms.
4. `FreePregroup.lean`, `FreePregroupAlgebra.lean`: Example 3.5, words, reductions, and the free
   pregroup as a `Pregroup`.
5. `VectorDuals.lean`: the unit and counit of `FVect`, the yanking equations (3), and
   Definition 2.2 against Mathlib's `Adjunction`.
6. `DisCoCat.lean`: "bananas are fruit" means `1074`.
7. `PrellerCollapse.lean`, then `FreePregroupUnits.lean` and `PrellerZero.lean`: Preller's
   collapse in exact form, and the witnesses that both of its cases occur.
8. `GroupRepresentation.lean`: the standard representation of `D₃`.

Conventions.

* `pˡ` and `pʳ` are the paper's left and right duals (`Pregroup.leftDual`, `Pregroup.rightDual`).
  The paper's `cˡ` is Mathlib's *right* dual of `c` (`ExactPairing c cˡ`), and the paper's `cʳ`
  is Mathlib's *left* dual (`ExactPairing cʳ c`). See `PregroupCategory.lean`.
* `FVect` is Mathlib's `FGModuleCat K` over any field `K`; the paper uses `K = ℝ`.
* A simple type `a⁽ᶻ⁾` is `⟨a, z⟩ : SimpleType α`: `z = 0` is `a`, `z = 1` is `aʳ`, `z = -1`
  is `aˡ`. Words are lists of simple types (`Word α`), and the free pregroup is `Free α`.
* We treat a discrete set of basic types. The paper allows a finite poset.

Status words: **proved**, **defined**, **refuted** (a counterexample that meets every hypothesis
of the paper), **misstated** (a printed sentence that fails as written, with its true form
proved), **Mathlib** (the statement is already in Mathlib, cited), **out of scope** (with the
reason).

## Section 1: functorial semantics

| Paper | Lean name | Status |
|---|---|---|
| Standard representation of `D₃`: `R³ = S² = RSRS = I` | `GroupRepresentation.rotR`, `reflS`, `rotR_cube`, `reflS_sq`, `rotR_reflS_rotR_reflS` | proved |
| "`R` is a rotation by 60°" | `rotR_eq_rotation` (it is `2π/3`), `rotation_sixty_cubed`, `rotation_sixty_cube_ne_one`, `rotR_ne_rotation_sixty` | **misstated**: it is `120°` |
| A monoid is a lax monoidal functor `1 → C` | Mathlib `CategoryTheory.Mon.equivLaxMonoidalFunctorPUnit` | Mathlib |
| Group representations, operads, simplicial sets as functorial semantics | none | out of scope: analogies with no statement |

## Section 2.1: monoidal and compact closed categories

| Paper | Lean name | Status |
|---|---|---|
| Monoidal category, symmetric monoidal category | Mathlib `MonoidalCategory`, `SymmetricCategory` | Mathlib |
| Definition 2.1, compact closed category, yanking equations (2) | Mathlib `RigidCategory`, `ExactPairing`; `Pregroup.yanking_left`, `Pregroup.yanking_right` | Mathlib; the two naming conventions are matched in `PregroupCategory.lean` |
| Page 17, `η : ℝ → V ⊗ V*`, `e : V* ⊗ V → ℝ` | `VectorDuals.paperUnit`, `paperCounit`, `paperCounit_tmul` | defined |
| Equations (3), the yanking equations in `FVect` | `VectorDuals.yanking_V`, `yanking_dual` | proved, with the page 17 types (see "Smaller items") |
| "`FVect` is a compact closed category" | `VectorDuals.fvectRigid`, `fgModuleCat_evaluation` | proved (from Mathlib's right duals and the symmetry) |
| Page 23, `Mat(ℝ)`: `ηₙ` is the Kronecker delta and yanking holds | `VectorDuals.kroneckerDelta_snake` | proved |
| Process-state duality, `hom(V, W) ≅ hom(ℝ, V* ⊗ W)` | `DisCoCat.verbOfMatrix` (the direction used in Section 3.2) | defined; the general bijection is Mathlib's `dualTensorHomEquiv` |
| Definition 2.2, adjunction by unit, counit and triangle identities (4) | `VectorDuals.TriangleAdjunction`, `toAdjunction`, `ofAdjunction`, `equivAdjunction`, `toAdjunction_unit`, `toAdjunction_counit` | proved (a bijection with Mathlib's `Adjunction`) |
| Hom-set form of an adjunction | Mathlib `Adjunction.homEquiv` | Mathlib |
| `V ⊣ V*` in the bicategory of `FVect` | Mathlib `ExactPairing` (`FGModuleCat.exactPairing`) | Mathlib for the data and equations; the one-object bicategory is not built |

## Section 2.2: decorated cospans; Section 3.1: chemical reaction networks

| Paper | Lean name | Status |
|---|---|---|
| Decorated cospans, Theorem 3.1 (`Petri`), Theorem 3.2 (`Dynam`), Theorem 3.3 (the functor `Petri → Dynam`, Baez and Pollard) | none | out of scope: decorated cospans, open Petri nets with rates and open dynamical systems are not defined in the library or in Mathlib, and the paper only cites the theorems |

## Section 3.2: pregroups

| Paper | Lean name | Status |
|---|---|---|
| Pregroup: poset, monoid, duals with `pˡ p ≤ 1 ≤ p pˡ`, `p pʳ ≤ 1 ≤ pʳ p` | `Pregroup` | defined |
| The yanking equations in a pregroup | `Pregroup.mul_leftDual_mul`, `Pregroup.mul_rightDual_mul` | proved |
| "a pregroup is an example of a compact closed category" | `Pregroup.monoidalCategory`, `exactPairingLeftDual`, `exactPairingRightDual`, `rigidCategory` | proved |
| "It is ... a compact closed category that is not symmetric" | `MonoUnbounded.no_symmetricCategory`, `no_braiding` (Example 3.4 has no braiding, from the missing arrow `not_double_mul_succ_le`); `Pregroup.ofCommGroup`, `symmetricCategoryOfComm`, `intSymmetric` (the integers are) | **misstated**: true for some pregroups only |
| Duals are unique, reverse products and order | `Pregroup.leftDual_unique`, `rightDual_unique`, `leftDual_rightDual`, `rightDual_leftDual`, `leftDual_mul`, `rightDual_mul`, `leftDual_antitone`, `rightDual_antitone` | proved (standard, not stated in the paper) |
| Residuation (pregroups are residuated) | `Pregroup.mul_le_iff_le_mul_leftDual`, `mul_le_iff_le_rightDual_mul`, `gc_mul_right`, `gc_mul_left` | proved (standard, used in the bridge) |
| Monotone monoid maps between pregroups preserve duals | `Pregroup.map_leftDual`, `map_rightDual` | proved |

### Example 3.4: monotone unbounded maps

| Paper | Lean name | Status |
|---|---|---|
| The set of monotone unbounded `f : ℤ → ℤ` | `MonoUnbounded` | defined (unbounded above and below) |
| `fˡ n = min {m \| n ≤ f m}`, `fʳ n = max {m \| f m ≤ n}` | `MonoUnbounded.lowerAdjoint`, `upperAdjoint`, `leftDual`, `rightDual` | defined; both are again monotone and unbounded |
| Galois connections `fˡ n ≤ m ↔ n ≤ f m` and `f n ≤ m ↔ n ≤ fʳ m` | `MonoUnbounded.gc_lowerAdjoint`, `gc_upperAdjoint` (Mathlib `GaloisConnection`) | proved |
| It is a pregroup (pointwise order, composition, `id_ℤ`) | `MonoUnbounded.instPregroup` | proved |
| For `f m = 2m`: `fˡ n = ⌊(n + 1)/2⌋`, `fʳ n = ⌊n/2⌋`, and the even and odd cases | `MonoUnbounded.double`, `leftDual_double`, `rightDual_double`, `leftDual_double_cases`, `rightDual_double_cases` | proved |
| The pregroup inequalities for `f m = 2m` | `MonoUnbounded.double_pregroup_inequalities` | proved |
| "unbounded" | `MonoUnbounded.maxZero_set_eq_univ`, `maxZero_set_not_bddBelow` | read as unbounded above and below; with one side only the minimum may not exist |

### Example 3.5: the free pregroup and grammatical reductions

| Paper | Lean name | Status |
|---|---|---|
| Simple and compound types of `Preg X` | `FreePregroup.SimpleType`, `Word`, `Word.instMonoid` | defined (for a discrete set `X`) |
| Arrows of `Preg X` | `FreePregroup.Step`, `Word.instPreorder`, `Free`, `Free.instPregroup` | defined; the free pregroup is a pregroup (proved) |
| Duals of compound types | `Word.leftDual`, `Word.rightDual`, `Word.leftDual_mul_le`, `Word.le_mul_leftDual`, `Word.mul_rightDual_le`, `Word.le_rightDual_mul` | proved |
| "a morphism `a → b` iff `a` reduces to `b` by counit maps" | `FreePregroup.Contraction`, `Reduces`, `Reduces.le`; `one_le_rightDual_mul`, `not_reduces_nil_rightDual_mul` | **misstated**: counits alone miss the units |
| "yellow banana" has type `n` | `FreePregroup.yellow_banana_reduces`, `yellow_banana` | proved |
| "bananas are fruit" reduces to `s` by `eʳ · 1 · 1` then `1 · eˡ` | `FreePregroup.bananas_are_fruit_reduces`, `bananas_are_fruit`, `Free.bananas_are_fruit` | proved |
| Evaluation of the free pregroup in any pregroup | `FreePregroup.iterDual`, `iterDual_succ`, `evalWord`, `evalWord_mul`, `evalWord_mono`, `Free.lift`, `Free.lift_mono`, `Free.lift_basic` | proved (used for the witnesses) |
| Only the empty word is equivalent to `1` | `Word.eq_nil_of_equiv_one`, `Free.eq_one_of_mul_eq_one`, `Free.eq_one_of_mul_eq_one'` | proved, through Example 3.4 with `m ↦ 2⌊m/2⌋` (`MonoUnbounded.floorEven`, `Wild.iterDual`) |

### The DisCoCat functor and the toy computation

| Paper | Lean name | Status |
|---|---|---|
| `banana = (21, 9, 0)`, `puppy = (8, 1, 32)`, `fruit = (43, 19, 0)` in `N = ℝ³` | `DisCoCat.banana`, `puppy`, `fruit` | defined |
| `are` is the identity on `ℝ³`, as a vector of `N ⊗ S ⊗ N` | `DisCoCat.are`, `verbOfMatrix` | defined (the line `S = ℝ` is dropped) |
| `e_N ⊗ 1_S ⊗ e_N` | `DisCoCat.sentenceMap`, `sentenceMap_tmul` | defined |
| The sentence value is a matrix product | `DisCoCat.sentenceMap_verbOfMatrix`, `sentenceMap_are` | proved |
| "bananas are fruit" means `1074 · 1` | `DisCoCat.bananas_are_fruit_meaning` | proved |
| (comparison) "puppies are fruit" means `363` | `DisCoCat.puppies_are_fruit_meaning` | proved (not in the paper) |
| The functor `F : Preg{n, s} → FVect` as a strong monoidal functor | `PrellerZero.unitFunctor`, `PrellerZero.zeroFunctor` (two instances) | defined; a functor that realizes the 1074 computation would need `dim N = 3`, which Preller's collapse forbids (see below) |

### Closing remarks: Preller's collapse

| Paper | Lean name | Status |
|---|---|---|
| In a poset every endomorphism is the identity; `(1_a · η) ∘ (e · 1_a) = id` | `PrellerCollapse.thin_endo_eq_id`, `thinSnakeIso`, `snake_endo_eq_id` | proved |
| With `dim A ≥ 2` the corresponding map on `A ⊗ A* ⊗ A` is not injective | `PrellerCollapse.not_injective_of_factor`, `snake_not_injective` | proved (no inner product needed) |
| Preller (2014), Fact 1: a monoidal functor from a free pregroup sends basic types to dimension at most one | `PrellerCollapse.finrank_eq_zero_or_one`, `finrank_le_one` | proved, for any thin monoidal category and any strong monoidal functor into `FGModuleCat K` |
| "the only functors ... are those mapping to one-dimensional spaces" | `PrellerZero.zeroFunctor`, `zeroFunctorCoreMonoidal`, `zeroFunctor_finrank_noun`, `zeroFunctor_finrank_sentence`, `both_cases_occur`, `both_cases_occur_real` | **refuted**: dimension zero occurs |
| The functor is monoidal (pages 42 and 43) | `PrellerCollapse.constFunctor_finrank` | proved: the hypothesis is used, since a plain functor can be two-dimensional |
| Hypotheses satisfied in the one-dimensional case, with `X` not the unit | `PrellerZero.unitFunctor`, `unitFunctor_finrank`, `nounClass_ne_one` | sanity check |
| "replace a free pregroup with a free compact closed category" | none | out of scope: free compact closed categories are not in Mathlib |

## Errors in the paper

**1. Closing remarks: "one-dimensional" should be "at most one-dimensional" (refuted).** The
paper says the only functors from a free pregroup to `FVect` map to one-dimensional spaces. The
argument it sketches excludes dimension at least two only. On the free pregroup over `{n, s}`
the functor that sends a class `p` to `K` if `p = 1` and to the zero space otherwise is a strong
monoidal functor into `FGModuleCat K`, and it sends `n` and `s` to the zero space
(`zeroFunctor_finrank_noun`, `zeroFunctor_finrank_sentence`; over `ℝ`,
`both_cases_occur_real`). The exact statement is `PrellerCollapse.finrank_eq_zero_or_one`:
dimension `0`, or dimension `1` with a one-dimensional dual. *Adversarial check.* The paper's
hypotheses: a free pregroup on a finite set of basic types (here `{n, s}`, `Free Basic`); a
strong monoidal functor into `FVect` (Mathlib's `Functor.Monoidal` into `FGModuleCat ℝ`); duals,
units and counits sent to duals, units and counits (a strong monoidal functor does this; for the
zero space the dual is the zero space and `η`, `e` are the zero maps, which are its unit and
counit). The witness needs that a product of classes equals `1` only when both factors do; we
prove it (`Free.eq_one_of_mul_eq_one`) by evaluating words in Example 3.4. Preller's own
Fact 1 says "dimension greater than one" is impossible, which is correct; the paper's paraphrase
strengthened it. Verdict: **confirmed error**, low impact on the paper's point (no DisCoCat
functor out of a free pregroup has a useful noun space).

**2. Example 3.5: arrows are not reductions by counits (misstated).** The paper says there is
an arrow `a → b` exactly when `a` reduces to `b` by counit maps. The unit `ηʳ : 1 → nʳ n` is an
arrow of the free pregroup (`one_le_rightDual_mul`), and the paper uses it itself in the closing
remarks and in `F(1 → nʳ n) = η_N`. No reduction by counits produces it, since counits only
shorten words (`not_reduces_nil_rightDual_mul`). The sentence checks of the paper are
unaffected: by Lambek's switching lemma, counits suffice when the target is a basic type. We did
not formalize the switching lemma.

**3. Section 1.1: `R` is a rotation by `120°`, not `60°` (misstated).** The matrix has entries
`cos(2π/3)` and `sin(2π/3)`, and the paper checks `R³ = I`. The rotation by `60°` has order six:
its cube is `-I` (`rotation_sixty_cubed`). The matrix and the three relations are right
(`rotR_cube`, `reflS_sq`, `rotR_reflS_rotR_reflS`). A misprint.

**4. Section 3.2: "a pregroup ... is not symmetric" (misstated).** True of Example 3.4, whose
thin monoidal category has no braiding at all (`MonoUnbounded.no_braiding`,
`no_symmetricCategory`), false of commutative pregroups such as the integers under
addition (`Pregroup.intSymmetric`). Read as "need not be symmetric".

### Smaller items

* **Types in Equation (3).** With `η : ℝ → V ⊗ V*` and `e : V* ⊗ V → ℝ` (page 17), the printed
  composite `(e ⊗ id_V) ∘ (id_V ⊗ η)` does not typecheck. It does with the types of page 27,
  `η : ℝ → V* ⊗ V`, `e : V ⊗ V* → ℝ`. The equations with page 17 types are `yanking_V` and
  `yanking_dual`. Page 27 then says the conditions hold "precisely when `W = V*`"; duals are
  unique up to isomorphism, not equality.
* **Example 3.4, margin.** The verification of `f n ≤ m ↔ n ≤ fʳ m` splits on the parity of `n`;
  it should split on the parity of `m`. The statement is right (`gc_upperAdjoint`,
  `rightDual_double`).
* **Preller's sketch.** It uses an inner product and an orthogonal basis. Neither is needed:
  any unit and counit work (`finrank_eq_zero_or_one` uses only the strong monoidal structure).
  The closing remark says only "functors", but it means the strong monoidal functors of pages 42
  and 43, and the sketch uses that structure. This is not a gap; `constFunctor_finrank` only
  records that the hypothesis does work.
* **The toy computation and the collapse.** The paper's Step 5 uses `N = ℝ³`. By Preller's
  collapse, no strong monoidal functor from the free pregroup has `F n = ℝ³`. We therefore
  formalize the 1074 computation as the linear algebra it is (`DisCoCat`), not as the value of a
  functor. The paper says as much: Preller's fix replaces the free pregroup by a free compact
  closed category.

## Shared code and bridges

Shared code: none moved to `Common`. We use Mathlib's `GaloisConnection`, `RigidCategory`,
`ExactPairing`, `FGModuleCat`, `Functor.Monoidal`, `Adjunction`, `coevaluation` and
`contractLeft`.

| Bridge | Statement | Lean names |
|---|---|---|
| Bradley, Terilla and Vlassopoulos (`EnrichedLanguage`) | Pregroup residuation is the closure property (Definition 3 there) in the commutative case | `Bridges/AppliedCategoryTheoryEnrichedLanguage.lean`: `closedOfCommGroup`, `closedOfCommGroup_selfEnriched_hom` |
| Bradley, Terilla and Vlassopoulos (`EnrichedLanguage`) | Copresheaf meanings of the free pregroup (through `thinCategory`) are injective. `noun_meanings_contrast` only pairs this with Preller's bound (DisCoCat functors collapse the noun space to dimension at most one); it is a conjunction of two independent facts, not a theorem linking them | `thinCategory_isSkeletal`, `freePregroup_representable_injective`, `noun_ne_sentence`, `noun_sentence_meanings_ne`, `noun_meanings_contrast` |
| Bradley and Vigneaux (`TextMagnitude`) | none beyond the shared `VCategory` that `thinCategory` produces | none: magnitude needs a finite category with probabilities, and pregroups carry neither |
| Improvisation, translation as a Galois connection | Example 3.4's pairs `(fˡ, f)` and `(f, fʳ)` are Galois connections of the same kind as the image and preimage of a code. In both, the round trip `f fˡ ≥ id` is the closure (Improvisation's `translationClosure`) and `fˡ f ≤ id` the interior (`translationInterior_subset`); the pregroup units and counits are these round trips | note only, no Lean bridge (`QueerSpectral` has no Galois connection to link) |

## Open

Nothing from the language example is left unproved. Not formalized: Lambek's switching lemma
(not claimed by the paper), free pregroups over a poset of basic types (the paper allows them;
we use a set), the one-object bicategory of a monoidal category, and the chemistry example
(out of scope, see above).
