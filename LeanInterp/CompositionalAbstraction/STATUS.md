# Status: Lorenz and Tull, Causal and Compositional Abstraction (arXiv:2602.16612)

This folder formalizes *Causal and Compositional Abstraction* (Robin Lorenz and Sean Tull, 2026)
in Lean 4 with Mathlib. Every result marked proved has a complete Lean proof. The files contain no
placeholder proofs and no new axioms. Nothing below is stated but left open: results that we did
not prove are marked "out of scope" or "not formalized", with the reason.

## How to read this formalization

Start with `Semantics.lean`, then `Model.lean`, then `Abstraction.lean`. `Semantics/FStoch.lean`
builds the probabilistic semantics `DStoch` (Example 3). `Examples/Toy.lean`
shows the definitions on two tiny models. `Component.lean` covers Section 6.

The causal part lives in `Causal/`. Read `OpenModel.lean` first: it builds the paper's open causal
models on top of Geiger et al.'s causal models (`LeanInterp/CausalAbstraction`). Then read
`ExactTransformation.lean` (Section 5.1), `Constructive.lean` (Section 5.2), with
`ConstructiveConverse.lean` and `VariableSignature.lean` for the converse of Theorem 25 and
Remark 20, `Bridge.lean` (the link to Geiger et al.), `Interchange.lean` (Section 5.3),
`Counterfactual.lean` and `CounterfactualQueries.lean` (Section 5.4), `Distributed.lean`,
`DistributedIntervention.lean` and `IsoConstructive.lean` (Section 5.5), `MechanismLevel.lean`
(Section 6.2), and `QueryMonoid.lean` and `InterventionMonoid.lean` (Appendix B).

Appendix D lives in `Semantics/CompactClosed.lean`, with relations in `Semantics/Rel.lean` and
`Semantics/RelLemma75.lean`. Appendix F.3 lives in `ModelCategory/`.

The free structure categories of Section 6.2 live in `Free/`. Read `Cartesian.lean` (with
`CartesianMonoidal.lean` and `CartesianUniversal.lean`), then `CausalGraph.lean` and
`Diagram.lean` (term graphs, Def. 65, Lemma 66), `Substitution.lean` (the functor `π^S`),
`Partition.lean` (Def. 49), `Mechanism.lean` and `MechanismCD.lean` (Prop. 67),
`MechanismAbstraction.lean` (Def. 24 and Eq. (51) in `Type`) and `Theorem51.lean` (Def. 50,
Thm. 51, Lemma 52). The
examples `Examples/Petition.lean`, `Examples/NotSimple.lean` and `Examples/FullNotEnough.lean`
instantiate them.

Three encodings recur.

* **Sets of variables as types.** The paper's query types are lists of variables. We use sets of
  variables, answered by their settings `Setting Val S = ∀ X : S, Val X`. The converse of
  Theorem 25 and Remark 20 need repeats to be visible, so `ConstructiveConverse.lean` and
  `VariableSignature.lean` use lists, as the paper does.
* **Chosen inputs.** Proposition 18 needs each query to have a chosen input `Z_Q`. We model such
  signatures as `ParamQuerySignature`, whose queries have an ordinary input `X`, a chosen input
  `Z` and an output `Y`, answered by a morphism `⟦X⟧ ⊗ ⟦Z⟧ ⟶ ⟦Y⟧`.
* **Free categories.** The free category on a signature is Mathlib's path category `Paths`. It has
  sequential composition only. The free Cartesian category `Cart(S)` on a causal signature is
  built in `Free/Cartesian.lean` by its standard presentation: tuples of terms, composed by
  substitution. It is a Mathlib `CartesianMonoidalCategory` (`Free/CartesianMonoidal.lean`), and
  its universal property among Cartesian monoidal categories is proved
  (`Free/CartesianUniversal.lean`): existence, with finite products preserved, and uniqueness
  among functors that send each list of variables to the product of its objects on the nose. The
  free cd- and Markov categories are given in `Free/Diagram.lean` by their hom-sets between sets
  of variables: a morphism is a **term graph** (boxes wired by sources, with copying and
  discarding free), and the three structure categories differ only in their equality. `CD(S)`
  identifies isomorphic term graphs, `Markov(S)` identifies term graphs with isomorphic prunings,
  and `Cart(S)` identifies term graphs whose outputs unfold to the same trees. This is Fritz and
  Liang's representation; for these we do not prove the universal properties, so the term model
  serves as the definition. Term graphs with boxes of several outputs (`Free/TermGraph.lean`)
  generalize these, and compose: up to isomorphism they form a Mathlib category `FreeCD Γ`
  (`Free/TermGraphCategory.lean`) with a functor to `Type`. Its monoidal and copy-discard
  structure exist as operations on term graphs (`Free/TermGraphTensor.lean`) but not as Mathlib
  instances, and its universal property is not proved. The general results of Section 4 do not
  need any of this.

The causal results are for the deterministic case: the semantics category is `Type` (functions),
and every model has a well-founded evaluation order, so each hard intervention has one solution.
Section 5.4 uses probability mass functions (`PMF`) for the noise. `Counterfactual.lean` states
every equation pointwise; `CounterfactualQueries.lean` reads the same equations in the Markov
category `DStoch` of channels `X → PMF Y`, where Proposition 36 and Corollaries 37 and 38 live.

The upward map `ω` is indexed by high-level types: `QL.Query (π X) (π Y) → Option (QH.Query X Y)`.
This agrees with the paper when `π` is injective on types and is slightly more general otherwise.

## Map from the paper

### Sections 2 to 4 and Appendix F.1: the general framework

| Paper | Lean name | File | Status |
|---|---|---|---|
| Sec. 2, symmetric monoidal categories | Mathlib `SymmetricCategory` | Mathlib | reused |
| Defs. 1, 2 (cd- and Markov category), Eq. (2) (deterministic) | Mathlib `CopyDiscardCategory`, `MarkovCategory`, `Deterministic` | Mathlib | reused |
| Ex. 3 (FStoch), the Markov category | `DStoch`, `DStoch.instCopyDiscard`, `DStoch.instMarkov` | `Semantics/FStoch.lean` | proved: types with channels `X → PMF Y` (the Kleisli category of `PMF`) form a Mathlib `MarkovCategory`. The paper's `FStoch` is its full subcategory on finite types; no result here uses finiteness |
| Ex. 3, deterministic morphisms are functions | `DStoch.ofFun`, `DStoch.deterministic_iff` | `Semantics/FStoch.lean` | proved |
| Ex. 3, sharp states are elements | `DStoch.sharpStateEquiv` | `Semantics/FStoch.lean` | proved |
| Ex. 3, epic function channels | `DStoch.epi_ofFun_iff` | `Semantics/FStoch.lean` | proved: `ofFun t` is epic iff `t` is surjective |
| Rem. 4 | none | | not formalized: commentary on alternative semantics categories |
| Eq. (3) (sharp states) | `SharpState`, `sharpStateEquiv` | `Semantics.lean` | defined; in `Type` sharp states are elements (proved) |
| functions as a Markov category | `typesCopyDiscard`, `typesMarkov`, `types_deterministic`, `types_epi_iff` | `Semantics.lean` | proved |
| Defs. 5, 6, 8 (signature, model, model of queries) | `QuerySignature`, `QueryModel`, `QueryModel.functor`, `functor_unique` | `Model.lean` | defined; the functor out of the free category is unique (proved) |
| Def. 7 (compositional model) | `CompositionalModel` | `Model.lean` | defined, with any category of diagrams |
| Def. 9 (abstract queries) | `AbstractQueryModel`, `AbstractQueryModel.functor_eq` | `Model.lean` | proved: `⟦-⟧ = [-] ∘ |-|` |
| Def. 14 (type alignment) | `TypeAlignment` | `Abstraction/Basic.lean` | defined |
| Eq. (15) (consistency) | `TypeAlignment.Consistent` | `Abstraction/Basic.lean` | defined |
| Def. 15 (downward abstraction) | `DownwardAbstraction`, `natTrans`, `consistent_iff_natTrans` | `Abstraction/Basic.lean` | defined; equivalence with a natural transformation proved |
| Def. 16 (upward abstraction) | `UpwardAbstraction` | `Abstraction/Basic.lean` | defined |
| Prop. 17 | `TypeAlignment.comp`, `DownwardAbstraction.comp`, `UpwardAbstraction.comp` | `Abstraction/Basic.lean` | proved |
| Prop. 18 | `ParamDownwardAbstraction.toUpward`, `consistent_sharp` | `Abstraction/Sharp.lean` | proved, with an extra injectivity hypothesis (finding 1) |
| Prop. 18, surjectivity hypothesis in `Type` | `ParamDownwardAbstraction.surjectiveOnSharp_types` | `Abstraction/Sharp.lean` | proved: automatic in `Type` |
| Prop. 78 (upward abstraction as a span) | `UpwardAbstraction.toSpanLower`, `toSpanUpperDownward`, `toSpanUpper`, `ofSpan` | `Abstraction/Span.lean` | proved, both directions. Both legs are `DownwardAbstraction` values: `(π, τ)` from `L` with injective query map, and `(ω̃, id)` from `H`, strict with surjective query map |
| toy downward abstraction | `Examples.Toy.countAbstractsAnd` | `Examples/Toy.lean` | sanity check |

### Section 3.1 and 3.2: causal models and their queries

| Paper | Lean name | File | Status |
|---|---|---|---|
| Def. 10, Sec. 3.1 (open causal model), deterministic case | `Causal.OpenModel`, `OpenModel.run`, `OpenModel.existsUnique_solution` | `Causal/OpenModel.lean` | defined on Geiger's `CausalModel` with `IsRecursive`; unique solutions proved |
| Exs. 11, 12, 13 | none | | not formalized: illustrations by network diagrams |
| Eqs. (8), (10) (input-output and open channels) | `OpenModel.ioChannel`, `OpenModel.doChannel` | `Causal/OpenModel.lean` | defined |
| Sec. 3.2.2 (signature `I^io`) | `ioSignature`, `InterventionSet`, `InterventionSet.ioModel` | `Causal/ExactTransformation.lean` | defined |
| Sec. 3.2.3 (abstract Do-queries `Do(V)`) | `OpenModel.doSignature`, `OpenModel.doModel` | `Causal/OpenModel.lean` | defined |
| Sec. 3.2.3 (concrete Do-interventions) | `OpenModel.ConcreteDo`, `OpenModel.doInterventions` | `Causal/ExactTransformation.lean` | defined |
| Sec. 3.2.4 (interchange interventions, Eq. (12)) | `OpenModel.interchange`, `OpenModel.incChannel` | `Causal/Interchange.lean` | defined |
| Sec. 3.2.4 (abstract interchange queries `Inc(V)`) | `IncType`, `OpenModel.incSignature`, `OpenModel.incModel` | `Causal/Interchange.lean` | defined |

### Section 5.1 and 5.2: exact transformations and constructive abstraction

| Paper | Lean name | File | Status |
|---|---|---|---|
| Def. 19 (disjoint variable alignment), Eq. (14) | `CellAlignment`, `VariableAlignment`, `cellSet`, `tauSet`, `tauSet_surjective` | `Causal/Constructive.lean` | defined; `τ_S` surjective proved |
| Rem. 20 | `varListSignature`, `varListModel`, `remark20_cells_nodup`, `remark20_cells_disjoint`, `remark20_cellAlignment`, `VariableAlignment.ListCells.toVarDownward`, sanity `Example.remark20_example` | `Causal/VariableSignature.lean` | proved, both directions, with types as lists: a downward abstraction `(V_L, V_L*) ⇄ (V_H, V_H*)` whose type map is `T ↦ T.flatMap c` has disjoint cells without repeats and gives a cell alignment; a disjoint variable alignment with list cells gives such a downward abstraction. Added hypotheses: the type map is given by cells (`hmon`, the paper's "monoidal functor"), and the high-level variables form one finite list without repeats. The conditions `π(V_H^in) = V_L^in` and `π(V_H^out) ⊆ V_L^out` are not visible to `V*`, so the derived object is a `CellAlignment`, not a `VariableAlignment` |
| Def. 21 (exact transformation) | `ExactTransformation` | `Causal/ExactTransformation.lean` | defined |
| Prop. 22 | `ExactTransformation.toUpward`, `ofUpward`, `ofUpward_toUpward`, `toUpward_ofUpward`, `typeMap_eq_id` | `Causal/ExactTransformation.lean` | proved, both directions, with both round trips. That the map on types is forced to be the identity (`typeMap_eq_id`) needs at least one high-level intervention, `[Nonempty H.Index]` |
| Def. 23 (strong causal abstraction) | `StrongCausalAbstraction` | `Causal/ExactTransformation.lean` | defined |
| Def. 24 (constructive abstraction) | `VariableAlignment.IsConstructive`, `IsConstructive.commutes_at` | `Causal/Constructive.lean` | defined |
| Thm. 25 | `VariableAlignment.toDownward`, `isConstructive_iff_downward`, `queryMap_unique` | `Causal/Constructive.lean` | proved, both directions, for a given disjoint variable alignment; the query map is forced |
| Thm. 25, converse from an arbitrary downward abstraction (App. A) | `OpenModel.doListSignature`, `OpenModel.doListModel`, `cells_nodup`, `cells_disjoint`, `cells_inputs`, `cells_outputs`, `cells_nonInputs`, `alignmentOfDownward`, `alignmentOfDownward_isConstructive`, `theorem25_converse`, `VariableAlignment.ListCells.toListDownward`, sanity `Example.converse_hypotheses`, `Example.converse_conclusions` | `Causal/ConstructiveConverse.lean`, `Causal/VariableSignature.lean` | proved, with Do-query types as lists as in the paper: a downward abstraction between the list Do-query models has disjoint cells without repeats, cells of inputs equal to the low-level inputs, and cells of outputs among the low-level outputs; the derived disjoint variable alignment is constructive. Added hypotheses: the type map is `T ↦ T.flatMap c` (`hmon`, the paper's "π is a monoidal functor"); `τ` reads each member of a list off its own block (`TauMonoidal`, the paper's "products as in (14)"); the high-level model has finitely many variables, listed in an `Enumeration`; every high-level non-input is an output (as in `IsConstructive`). The sanity example meets all of them with a non-identity alignment (negation) |
| Cor. 26 | `VariableAlignment.toConcreteUpward` | `Causal/Constructive.lean` | proved, assuming non-empty cells |
| Cor. 26, "an exact transformation of Do-interventions ... in fact a strong causal abstraction" | `VariableAlignment.CellDo`, `cellDoTransformation`, `IsConstructive.channelUnder_cellDo`, `VariableAlignment.toStrong`, sanity `Examples.IsoConstructiveSanity.copy_strong`, `Examples.InterventionMonoidSanity.not_strong` (negation alignment) | `Causal/IsoConstructive.lean`, `Examples/InterventionMonoidSanity.lean` | proved: Definition 21 with low-level interventions `Do(π(S) = p)` and `ω(Do(π(S) = p)) = Do(S = τ(p))`, and Definition 23. Inputs and outputs are transported by restricting low-level settings to `π(V_H^in) = V_L^in` and `π(V_H^out) ⊆ V_L^out`. No extra hypothesis: `ω` is indexed by `(S, p)`, so non-empty cells are not needed |
| Ex. 27 | `Examples.Petition.petition_isConstructive`, `Examples.Petition.isLocallyNatural`, `Examples.Petition.sum_groups` | `Examples/Petition.lean` | proved, for every choice of the voting and advertisement functions: `(π, τ)` is a constructive abstraction, in the solution form of Def. 24 of `Free/MechanismAbstraction.lean` (signature models in `Type`). Values are in `ℕ` with votes in `Fin 2`; `G_k` is valued in `ℕ`, since the paper's `[1, 33]` should read `[0, 33]` (finding 7). `U_k'` is the tuple of its voters' inputs |

### Section 5.3: interchange abstraction

| Paper | Lean name | File | Status |
|---|---|---|---|
| Def. 28 (interchange abstraction) | `VariableAlignment.IsInterchange` | `Causal/Interchange.lean` | defined |
| Prop. 29 | `VariableAlignment.isInterchange_iff_downward`, `incDownward` | `Causal/Interchange.lean` | proved, both directions |
| Cor. 30 | `VariableAlignment.toInterchangeUpward` | `Causal/Interchange.lean` | proved, assuming non-empty cells, with chosen input `V_in^n` (finding 2) |
| Rem. 31 (constructive implies interchange) | `VariableAlignment.IsConstructive.isInterchange` | `Causal/Interchange.lean` | proved |

### Section 5.4: counterfactual abstraction

| Paper | Lean name | File | Status |
|---|---|---|---|
| Def. 32 (FCM), Ex. 33 | `FCM` | `Causal/Counterfactual.lean` | defined, deterministic given one joint noise variable with a `PMF`; independent exogenous variables are the product case |
| Ex. 34 | none | | not formalized: an illustration by a network diagram |
| Eq. (30) (counterfactual queries `L3(E)`) | `FCM.cfChannel` | `Causal/Counterfactual.lean` | defined, as a function into `PMF` |
| Def. 35 (counterfactual abstraction) | `IsCounterfactual` | `Causal/Counterfactual.lean` | defined, Eq. (31) stated pointwise |
| Sec. 5.4, signature `L3(E)` and its model, Eq. (30) | `CFType`, `CFQuery`, `cfSignature`, `FCM.cfModel`, `CFParamQuery`, `FCM.cfParamModel` | `Causal/CounterfactualQueries/Basic.lean` | defined in `DStoch`. Types are lists of sets of variables; there is one query between two lists of the same length |
| Prop. 36 | `isCounterfactual_iff_consistent`, `IsCounterfactual.toDownward`, `isCounterfactual_iff_downward`, `CellAlignment.cfTypeAlignment`, `CellAlignment.cfQueryMap` | `Causal/CounterfactualQueries/Downward.lean` | proved, both directions, in the Markov category `DStoch`: a cell alignment is a counterfactual abstraction iff its type alignment on lists underlies a downward abstraction `(L, L3(E_L)) ⇄ (H, L3(E_H))`; the query map is then Eq. (32), as it is forced. The converse starts from a downward abstraction whose type alignment comes from a cell alignment; the paper's remark that `π` is then a disjoint variable alignment is built into our encoding |
| Cor. 37 | `IsCounterfactual.toConcreteUpward`, `IsCounterfactual.toConcreteUpward_omega`, `IsCounterfactual.toParamDownward` | `Causal/CounterfactualQueries/Downward.lean` | proved through Prop. 18, as in the paper's alternative proof: an upward abstraction between the concrete counterfactual query models in `DStoch`, with `ω` given by Eq. (33). Extra hypothesis beyond the paper: every cell is non-empty (`hne`), so that Eq. (33) is a function (finding 1) |
| Cor. 37, Eq. (34) at a point | `IsCounterfactual.concrete` | `Causal/Counterfactual.lean` | sanity check only: it restates Def. 35 at one input |
| Prop. 18, the formula for `ω` | `ParamDownwardAbstraction.sharpOmega_queryMap`, `toUpward_omega` | `Abstraction/Sharp.lean` | proved: with an injective query map, `ω(π q, s) = (q, τ ∘ s)` |
| Q-τ consistency | `ConcreteCFQuery`, `QTauConsistent`, `IsCounterfactual.qTauConsistent` | `Causal/Counterfactual.lean` | defined; counterfactual abstraction implies Q-τ consistency for every `Q` (proved) |
| Cor. 38 | `qTauConsistent_iff_determinesUpwardOn`, `DeterminesUpwardOn`, `DeterminesUpwardOn.toUpward`, `CellAlignment.cfOmegaOn`, `cfModelOn` | `Causal/CounterfactualQueries/Upward.lean` | proved, both directions: Q-τ consistency holds iff `(π, τ)` with `ω` from Eq. (33), restricted to `Q`, meets both conditions of Def. 16 (surjective, consistent) towards the high-level queries in `Q`; `toUpward` packages it as an `UpwardAbstraction`. Extra hypothesis beyond the paper: every cell is non-empty (`hne`) |
| sufficient condition (our addition) | `isCounterfactual_of_worlds` | `Causal/Counterfactual.lean` | proved: a noise map plus world-by-world constructive abstraction gives counterfactual abstraction |

### Section 5.5: distributed abstraction

| Paper | Lean name | File | Status |
|---|---|---|---|
| Def. 39 (parallel mechanism channel) | `OpenModel.parallel`, `OpenModel.parallelModel` | `Causal/Distributed.lean` | defined (forward direction; the converse construction is not needed for Geiger-style models) |
| Lemma 40 | `OpenModel.run_eq_self_iff`, `OpenModel.ioChannel_eq_iff` | `Causal/Distributed.lean` | proved |
| Ex. 41, Eq. (39) | `OpenModel.hardIntervened`, `parallel_hardIntervened`, `parallel_doIntervened`, `parallel_interchange`, sanity `Examples.InterventionMonoidSanity.copy_parallel_doIntervened`, `copy_parallel_interchange` | `Causal/DistributedIntervention.lean`, `Causal/InterchangeParallel.lean`, `Examples/InterventionMonoidSanity.lean` | proved: a hard intervention that leaves the inputs alone changes `F_M` into `(overwrite) ∘ F_M`, for Do-interventions and for interchange interventions whose targets avoid the inputs |
| Def. 42 (model induction), Eqs. (40), (41) | `SplitIso`, `OpenModel.inducedChannel`, `OpenModel.inducedModel`, `OpenModel.Respects`, `OpenModel.induce` | `Causal/Distributed.lean` | defined; acyclicity read as recursiveness of the induced model, in which, as in the paper, the inputs `W_in` have no mechanism (a constant one that no run reads). `Respects` does not require that variables outside `W_in` fail the input form (37); the induced model takes `W_in` as its inputs by definition (finding 5). Fixed after an independent check: the first version asked the model with update map `F_{ρ(M)}` to be recursive, which forced every input to have a single value and made Prop. 43 vacuous |
| Def. 42, satisfiable with a real input (sanity check) | `Examples.InductionSanity.copyModel_respects`, `induced_copies_input`, `prop43_applies` | `Examples/InductionSanity.lean` | proved: a model with a Boolean input that takes both values satisfies `Respects`, and Prop. 43 applies to it |
| Def. 42, "with inputs `W_in`" | `OpenModel.induce_parallel` | `Causal/Distributed.lean` | proved: follows from Eq. (41) |
| Prop. 43 | `OpenModel.induce_ioChannel`, `familySet`, `inductionTransformation` | `Causal/Distributed.lean` | proved, for any family of intervened models respected by `ρ` |
| Eq. (43) (composite of upward abstractions) | `ExactTransformation.comp` | `Causal/ExactTransformation.lean` | proved |
| Sec. 5.5.2, distributed interventions, Eqs. (45), (46) | `distributedDo`, `distributedDo_one`, `distributedDo_parallel`, `distributed_parallel`, `existsUnique_solution_distributed`, `distributed_solve`, `distributedTransformation`, sanity `Examples.InterventionMonoidSanity.isoExample_distributed_parallel`, `isoExample_existsUnique_solution` | `Causal/DistributedIntervention.lean`, `Causal/IsoConstructive.lean`, `Examples/InterventionMonoidSanity.lean` | proved. We define `ρ⁻¹(x)` by its parallel channel, Eq. (45), as a map on mechanisms, rather than by model induction along `ρ⁻¹`, so the paper's assumption that `ρ⁻¹` respects `M_σ` is not needed. `distributed_parallel` is Eqs. (45) and (46) (with `x` a Do- or interchange intervention). `distributed_solve`: running `L` under `ρ⁻¹(x)` is `ρ⁻¹` of running `ρ(L)` under `x`; `existsUnique_solution_distributed`: the solution is unique |
| Def. 44, Prop. 45 (iso-constructive abstraction) | `IsoConstructive`, `IsoConstructive.distributedAct`, `toExact`, `toExact_omega`, `toStrong`, sanity `Examples.IsoConstructiveSanity.isoExample`, `isoExample_strong`, `flip_ne_refl` | `Causal/IsoConstructive.lean`, `Examples/IsoConstructiveSanity.lean` | proved for the iso-constructive case: the composite (43) of `distributedTransformation` and Corollary 26 is an exact transformation sending `Ddo(π(S) = p, ρ)` to `Do(S = τ(p))`, and it is a strong causal abstraction. Assumes, as Section 5.5 does, that every non-input of `L` is an output. The sanity example uses a bijection that negates the output. Iso-interchange abstraction is not formalized as an exact transformation; its parallel channels, Eq. (46), are |

### Section 6: component-level abstraction

| Paper | Lean name | File | Status |
|---|---|---|---|
| Def. 46 (component-level abstraction) | `ComponentAbstraction` | `Component.lean` | defined; the upper square of (47) is given on generators, up to `eqToHom`. As in Defs. 14 and 15, each component of `τ` is required to be epic and deterministic, which is stronger than an epic natural transformation |
| Prop. 47 | `ComponentAbstraction.toDownward`, `queryTau` | `Component.lean` | proved |
| Sec. 6.1 (strict component-level abstraction) | `ComponentAbstraction.IsStrict`, `strict`, `strict_isStrict`, `toDownward_tau_of_strict` | `Component.lean` | defined; a strict abstraction gives identity `τ` up to transport (proved) |
| Exs. 48 | none | | not formalized: they need models whose structure category is a free cd-category |
| Def. 49 (`α(X)`, simple, extra-simple, full) | `OpenModel.IsEdge`, `OpenModel.parentsOf`, `VariableAlignment.alpha`, `IsSimple`, `IsExtraSimple`, `IsFull` | `Causal/MechanismLevel.lean` | defined, with graphs read off the mechanisms: an edge `Y → X` needs `X` to be a non-input whose mechanism depends on `Y`. Inputs get no incoming edges, as in the paper |
| footnote 35 (`π(X) ⊆ α(X)`) | `VariableAlignment.cellOf_subset_alpha`, `IsExtraSimple.isSimple`, `OpenModel.not_isParent_self` | `Causal/MechanismLevel.lean` | proved with no extra hypothesis, so extra-simple implies simple; recursiveness rules out self-loops |
| Rem. 56, Eq. (54) | `VariableAlignment.IsConstructive.mechanism_eq` | `Causal/MechanismLevel.lean` | proved: the semantic equation, assuming finitely many high-level variables (`[Finite VH]`, with `[DecidableEq VH]`). The diagrammatic half (existence of `h_X`) is proved for signatures (`Partition.exists_boxImage_iff`, row below) |
| Ex. 54 | `Examples.SimpleNotExtraSimple.simple`, `Examples.SimpleNotExtraSimple.not_extraSimple`, `alpha_w`, `alpha_x`, `alpha_y` | `Examples/SimpleNotExtraSimple.lean` | proved: the partition is simple and not extra-simple, as the paper says, and `α(W) = {W}`, `α(X) = {X, Z}`, `α(Y) = {Y, Z}` exactly. Not formalized: the constructive abstraction itself, the claims about component-level abstraction and Eq. (53), and the alternative partition `W ↦ {W, Z}`. Both Lean models take every variable as an output; Def. 49 does not depend on outputs |
| Signature of a causal model, `Cart(S)` (Def. 50, Cartesian case) | `Free.CausalSignature`, `Free.Term`, `Free.FreeCart`, `FreeCart.homEquivTerms`, `FreeCart.homNilUnique`, `FreeCart.boxHom` | `Free/Cartesian.lean` | defined, as a presentation: objects are lists of variables, a morphism is a tuple of terms built from the boxes `c_V : Pa(V) → V`, composition is substitution (category laws proved), and the empty list is terminal. The Cartesian monoidal structure and the universal property are in the rows below |
| `Cart(S)` is Cartesian monoidal | `FreeCart.cartesianMonoidal`, `appendFst`, `appendSnd`, `appendLift`, `appendLift_unique` | `Free/CartesianMonoidal.lean` | proved: a Mathlib `CartesianMonoidalCategory`, with product `X ++ Y`, unit the empty list, and pairing of tuples of terms |
| Universal property of `Cart(S)` | `CartInterp`, `CartInterp.functor`, `functor_map_boxHom_fst`, `CartInterp.preservesFiniteProducts`, `CartInterp.functor_unique`, sanity `functor_unique_hypotheses`, `CartesianTypesExample.sanity` | `Free/CartesianUniversal.lean`, `Free/CartesianProducts.lean`, `Free/CartesianTypes.lean` | proved, for any Cartesian monoidal category `C`: an object per variable and a morphism per box give a functor that preserves finite products and sends each box to its morphism. It is unique among functors that send each list of variables to the nested product of its objects on the nose and agree on projections and boxes. Uniqueness up to isomorphism, for functors that preserve products only up to isomorphism, is not stated |
| Interpretation `[-] : Cart(S) → C` for `C = Type` | `FreeCart.TypeModel`, `FreeCart.interp`, `interp_box`, `interp_map_apply`, `TypeModel.functorIsoInterp` | `Free/Cartesian.lean`, `Free/CartesianTypes.lean` | proved: a functor sending each box to its mechanism. It is isomorphic to the functor of the universal property for `C = Type` |
| Lemma 66 (4) | `FreeCart.hom_subsingleton`, `Term.heq_of_inputs` | `Free/Cartesian.lean` | proved for the term model: from a list of input variables without repeats there is at most one morphism to any list. Needs only that `X` has no repeats, not `Y` |
| Def. 65 (network diagram, normalised) | `Free.Diagram`, `Diagram.IsNetwork`, `Diagram.IsNormalised` | `Free/Diagram.lean` | defined, for diagrams between sets of variables (lists without repeats, up to swaps, as in Lemma 66) |
| Lemma 66 (1) | `Diagram.isNormalisedNetwork_iff` | `Free/Diagram.lean` | proved; in the term model the wiring is consistent by construction, so the statement is close to Def. 65 |
| Lemma 66 (2) | `Diagram.exists_node_of_pathAvoiding` | `Free/Diagram.lean` | proved, in a stronger form: the copy of `c_V` also feeds, through a chain of boxes, the output that the path ends at |
| Lemma 66 (3) | `Diagram.nonempty_iso_of_normalisedNetwork`, `Diagram.range_label_eq`, `Diagram.markovEq_of_isNetwork` | `Free/Diagram.lean` | proved: two normalised network diagrams `A → B` are isomorphic, so equal in `CD(S)`; any two network diagrams are equal in `Markov(S)` |
| Lemma 66 (4), general form | `Diagram.cartEq_of_avoids`, `Diagram.cartEq_of_subset_inputs`, `Tree.eq_of_avoids` | `Free/Diagram.lean` | proved for term graphs: in `Cart(S)` two diagrams `A → B` that use no box of a variable in `A` are equal. With `A` a set of inputs this is Lemma 66 (4); the general form is how App. A.1 uses it ("Open_S(L)") |
| existence of a normalised network diagram | `Diagram.net`, `Diagram.exists_normalisedNetwork_iff` | `Free/Diagram.lean` | proved: a normalised network diagram `A → B` exists iff no input variable reaches `B` while avoiding `A` (our addition; the general form of Rem. 56 and Eq. (63)) |
| meaning of a diagram in `Type` | `Diagram.interp`, `Diagram.interp_eq_of_isFixedPoint` | `Free/Diagram.lean` | proved: a diagram sends the values of any fixed point of its boxes on its inputs to the values on its outputs |
| Sec. 6.2, the functor `π^S` on diagrams (Eq. (50), "freely extend") | `Free.BoxMap`, `Diagram.subst`, `subst_feeds_inner`, `subst_feeds_cross`, `subst_out_eq` | `Free/Substitution.lean` | defined by substitution of the box images; that this is the cd-functor given by the universal property is taken as the definition (see the term model) |
| Sec. 3.2.3 for signatures (Do-query diagrams `|Q|`) | `Free.OpenSignature`, `OpenSignature.doDiagram`, `Partition.lowDo` | `Free/Mechanism.lean` | defined: `|(O | V_in, Do(T))|` is the normalised network diagram `V_in ∪ T → O`; `|π(Q)|_L` has inputs `π(V_in ∪ T) = V_L^in ∪ π(T)` (`cells_inputs_union`) |
| Def. 49 on signatures | `Free.Partition`, `Partition.alpha`, `IsSimple`, `IsExtraSimple`, `IsFull`, `cells_subset_alpha`, `IsExtraSimple.isSimple` | `Free/Partition.lean` | defined on the graph of the signature (the paper's `G_L`); footnote 35 proved. `IsFull` quantifies over non-input `X` only |
| Rem. 56, the diagram half | `Partition.exists_boxImage_iff`, `Diagram.exists_normalisedNetwork_iff` | `Free/Partition.lean`, `Free/Diagram.lean` | proved: a normalised network diagram `h_X : π(Pa(X)) → π(X)` exists iff `α(X)` contains no low-level input |
| Prop. 67, `Cart(S)` | `Partition.square_cart_iff`, `square_cart_of_isSimple`, `isSimple_of_square_cart` | `Free/Mechanism.lean` | proved: for box images that are normalised network diagrams, Eq. (52) holds in `Cart(S)` for all Do-queries iff `π` is simple. Assumes `V_H^{in⊥} ⊆ V_H^out` (as Thm. 51 does). Necessity holds for any box images |
| Prop. 67, `Markov(S)` | `Partition.square_markov_iff`, `square_markov_iff_boxes`, `square_markov_of_isPrunedNetworkMap`, `isExtraSimple_of_square_markov` | `Free/Mechanism.lean` | proved: Eq. (52) holds in `Markov(S)` iff `π` is extra-simple. With no assumption on the box images: Eq. (52) holds iff the box images are normalised network diagrams in `Markov(S)` (`IsPrunedNetworkMap`: their prunings are network diagrams) and `π` is extra-simple. Assumes `V_H^{in⊥} ⊆ V_H^out` |
| Prop. 67, `CD(S)` | `Partition.isExtraSimple_of_square_cd`, `isFull_of_square_cd`, `isBoxFull_of_square_cd`, `square_cd_of_isBoxFull`, `square_cd_iff`, `square_cd_iff_boxes`, `IsBoxFull`, `square_cd_of`, `IsStronglyFull`, sanity `Examples.FullNotEnough.necessity_sanity`, `part_isBoxFull`, `Examples.Petition.theorem51_cd_sanity` | `Free/MechanismCD.lean`, `Free/Partition.lean` | necessity of extra-simple and full proved. Sufficiency is false as stated (finding 6). Corrected, with an exact condition: Eq. (52) holds in `CD(S)` iff `π` is extra-simple and **box-full** (`square_cd_iff`), and with no assumption on the box images iff they are normalised network diagrams and `π` is extra-simple and box-full (`square_cd_iff_boxes`). Box-full: for each non-input parent `Y` of a non-input `X`, each `v ∈ α(Y)` has a path avoiding `π(Pa(Y))` to some `w ∈ π(Y)` with an edge into `α(X)`. Strongly full implies box-full implies full. Assumes `V_H^{in⊥} ⊆ V_H^out` |
| Prop. 67, `CD(S)`, counterexample | `Examples.FullNotEnough.not_squareCD_any`, `not_squareCD`, `not_part_isBoxFull`, `part_isExtraSimple`, `part_isFull`, `squareMarkov`, `part_isStronglyFull`, `squareCD_strong` | `Examples/FullNotEnough.lean` | proved: an extra-simple and full partition for which Eq. (52) fails in `CD(S)` for every choice of box images (finding 6); it is not box-full. A one-edge change makes it strongly full, and then Eq. (52) holds, which also checks that the hypotheses of `square_cd_of` can be met |
| Prop. 67, "each `π^S(c_X)` is a normalised network diagram if (59) commutes" | `Partition.isNormalisedNetworkMap_of_square_cd`, `isPrunedNetworkMap_of_square_markov`, `IsMechanismLevel.isNormalisedNetworkMap`, `IsMechanismLevel.isPrunedNetworkMap`, sanity `Examples.FullNotEnough.boxes_sanity` | `Free/MechanismCD.lean`, `Free/Mechanism.lean`, `Free/Theorem51.lean` | proved, from the single query `(X | V_in, Do(Pa(X) \ V_in))`, for any box images: in `CD(S)` each box image is a normalised network diagram, and in `Markov(S)` its pruning is a network diagram. Assumes `V_H^{in⊥} ⊆ V_H^out`. Not derived for `Cart(S)`, where the paper does not claim it |
| Def. 50 | `Partition.StructureKind`, `Partition.IsWellBehaved`, `Partition.IsFunctorWellBehaved`, `Partition.Square`, `Partition.isWellBehaved_of_square` | `Free/Theorem51.lean` | defined, for partitions and for functors given by box images; the conditions on inputs, outputs and disjointness are fields of `Partition`. `isWellBehaved_of_square` packages Prop. 67's necessity, for any box images |
| Def. 24 for signature models in `Type` | `FreeCart.TypeModel.Solves`, `TypeModel.solve`, `Solves.eq_of_agree`, `Partition.TauMap`, `Partition.IsConstructive`, `IsConstructive.tau_solve`, sanity `Examples.Petition.tau_solve_sanity` | `Free/MechanismAbstraction.lean` | defined in solution form: `τ` sends each solution of the low-level model opened at `π(T)` to a solution of the high-level model opened at `T`, on every variable. Solutions exist and are unique (proved), and `tau_solve` restates the definition as the run equation of Def. 24. The paper's Def. 24 compares outputs only; the two agree when high non-inputs are outputs, as Thm. 51 assumes. This is separate from the Geiger-based `VariableAlignment.IsConstructive` of `Causal/Constructive.lean`; no bridge between the two is proved |
| Eq. (51) (naturality of `τ` on boxes) | `Partition.IsNatural`, `Partition.IsLocallyNatural` | `Free/MechanismAbstraction.lean` | defined, with the meaning `Diagram.interp` of the box images in `Type` |
| Thm. 51, (2) ⇔ (3), all cases | `Partition.isConstructive_isWellBehaved_iff`, `isConstructive_iff_isNatural`, `isConstructive_of_isNatural`, `isNatural_of_isLocallyNatural`, `IsConstructive.isLocallyNatural` | `Free/Theorem51.lean`, `Free/MechanismAbstraction.lean` | proved in `Type`, assuming every low-level input has a value (`hinh`, the paper's normalised states). For a simple `π` and any box images that are normalised network diagrams, Def. 24 and Eq. (51) are equivalent |
| Thm. 51, (1) ⇔ (2), `Cart(S)` and `Markov(S)` | `Partition.theorem51`, `Partition.IsMechanismLevel`, `IsMechanismLevel.isConstructive_isWellBehaved`, `isMechanismLevel_canonicalBoxes`, `canonicalBoxes`, sanity `Examples.Petition.theorem51_converse_sanity` | `Free/Theorem51.lean` | proved in `Type`, assuming high non-inputs are outputs (`hout`, as the paper) and `hinh`. A mechanism-level abstraction is, as in the paper: Eq. (52) for all Do-queries, Eq. (51), and Def. 24, with nothing asked of the box images. `canonicalBoxes` builds `π^S` from a simple partition (Remark 56, Eq. (62)) |
| Thm. 51, `CD(S)` | `IsMechanismLevel.isConstructive_isWellBehaved`, `isConstructive_isWellBehaved_iff`, `theorem51_cd`, `mechanismLevel_cd_of_isStronglyFull`, sanity `Examples.Petition.theorem51_cd_sanity` | `Free/Theorem51.lean` | (1) ⇒ (2) and (2) ⇔ (3) proved. (2) ⇒ (1) is false (finding 6, row below). Corrected: with `hout` and `hinh`, a constructive `(π, τ)` is mechanism-level in `CD(S)` iff `π` is extra-simple and box-full (`theorem51_cd`) |
| Thm. 51, `CD(S)`, counterexample | `Examples.FullNotEnough.not_theorem51_cd`, `isConstructive`, `mechanismLevel_markov` | `Examples/FullNotEnough.lean` | proved: models in `Type` (`X = f(I)`, `Z = g(X)`, `X' = h(Z)` ignoring its parent `X`; `w = f(i)`, `z = g(w)`, `x' = h(z)`; `τ` the identity on one-variable cells) meet every hypothesis of Thm. 51: constructive, `hout`, `hinh`, extra-simple and full. No box images make them mechanism-level in `CD(S)`. They are mechanism-level in `Markov(S)` |
| Lemma 52 | `Partition.lemma52`, `lemma52_markov`, `isExtraSimple_of_subst_prune_isNetwork`, `isPrunedNetworkMap_of_subst_prune_isNetwork`, sanity `Examples.Petition.lemma52_sanity`, `lemma52_markov_sanity` | `Free/Theorem51.lean` | proved, with `D_H = |(V_out | V_in, Do(∅))|_H` and `hout`. For box images that are normalised network diagrams: `π^S` is well-behaved for `Markov(S)` iff `π^S(D_H)` is a network diagram (`lemma52`). With no assumption on the box images, as the paper: the box images are normalised network diagrams in `Markov(S)` and `π` is extra-simple iff `π^S(D_H)` is a network diagram in `Markov(S)`, that is its pruning is (`lemma52_markov`) |
| Def. 49 criteria | `Partition.isExtraSimple_of_parents`, `alpha_subset_cells_of_parents`, `isStronglyFull_of_edges` | `Free/Partition.lean` | proved: if every low-level edge into a cell comes from the cells of the high-level parents, `α(X) = π(X)` and `π` is extra-simple (our addition, used by the examples) |
| Ex. 53 | `Examples.Petition.part_isExtraSimple`, `part_isSimple`, `mechanismLevel_cart`, `mechanismLevel_markov`, `mechanismLevel_cd`, `part_isStronglyFull` | `Examples/Petition.lean` | proved: the partition of Ex. 27 is extra-simple, and the abstraction is mechanism-level in `Cart(S)` and `Markov(S)`. Also in `CD(S)`, since the partition is strongly full. These are the sanity checks of `theorem51` and `mechanismLevel_cd_of_isStronglyFull` |
| Ex. 55 | `Examples.NotSimple.isConstructive`, `not_isSimple`, `x_mem_alpha_y`, `no_state`, `isEmpty_boxMap`, `no_boxImage`, `not_isNormalisedNetworkMap`, `not_mechanismLevel`, `Diagram.isEmpty_of_input_reaches` | `Examples/NotSimple.lean` | proved: constructive, not simple since `X ∈ π(X) ∩ α(Y)`, and no state of `Y ⊗ Y₁` exists at all: there is no diagram `∅ → {Y, Y₁}` in the low-level signature, normalised or not (`no_state`). So there are no box images, and the abstraction is not mechanism-level for any structure category. The paper gives the models only as pictures; we read `a` and `b` as states and `c`, `d` as reading `X`, the reading under which the paper's claims hold |

### Section 7 and the appendices

| Paper | Lean name | File | Status |
|---|---|---|---|
| Term graphs with boxes of several outputs | `Free.BoxSignature`, `Free.TermGraph`, `TermGraph.Iso`, `TermGraph.interp`, `Iso.interp_eq`, `Diagram.toTermGraph`, `Diagram.Iso.toTermGraph`, `Diagram.toTermGraph_interp` | `Free/TermGraph.lean`, `Free/TermGraphInterp.lean`, `Free/TermGraphDiagram.lean` | defined, with meaning in `Type` invariant under isomorphism (proved). One-output diagrams embed, keeping isomorphism and meaning (proved); the one-output API is unchanged |
| Free cd-category on a box signature | `FreeCD`, `FreeCD.category`, `FreeCD.interp`, `TermGraph.comp`, `TermGraph.id`, `assocIso`, `idCompIso`, `compIdIso`, `interp_comp`, `TermGraph.tensor`, `interchangeIso`, `copy`, `discard`, `swap` | `Free/TermGraphComp.lean`, `Free/TermGraphCategory.lean`, `Free/TermGraphTensor.lean` | proved: term graphs up to isomorphism form a Mathlib `Category`, with a functor to `Type` sending each box to its function. Tensor, copy, discard and swap are built on term graphs with their meanings, and interchange holds up to isomorphism. Not built: Mathlib `MonoidalCategory` or `CopyDiscardCategory` instances, a functor to `DStoch`, and the universal property |
| Def. 59, Ex. 60 (compositional models of a DAG, classical causal models among them) | `CausalSignature.dagSignature`, `dagDiagram`, `CompModel`, `CompModel.channel`, `causalEquiv`, `IsCopy`, `ofCausal`, `channel_ofCausal`, `channel_ofCausal_eq_net`, sanity `DAGModelExample.chain_channel` | `Free/DAGModel.lean`, `Free/DAGModelCausal.lean`, `Free/DAGModelExample.lean` | proved in `Type`: `D(G, V_out)` is a term graph with boxes `c_X` and `s_X : X → Ch(X)`. Mechanisms of a causal model correspond one to one to compositional models whose `s_X` copy (`causalEquiv`), and the overall channel is the causal model's solution and the channel of `D_M` (`channel_ofCausal_eq_net`). We always draw `s_X`, also for an output with no children. Not done in `DStoch` |
| Ex. 57, footnote 40 (complete positivity) | `Quantum.Superop.IsCompletelyPositive`, `Superop.IsKraus`, `Superop.isKraus_iff_isCompletelyPositive` | `Quantum/Superoperator.lean` | proved: a superoperator is completely positive in the paper's sense (`f ⊗ id` positive for every finite ancilla) exactly when it has Kraus operators (Choi's argument) |
| Ex. 57 (the category `QC`) | `Quantum.QC`, `QC.Hom`, `QC.tracePreserving_iff`, `QC.block_mul`, `QC.discard`, `QC.discard_apply`, `QC.isTerminalUnit`, `QC.comp_discard` | `Quantum/QC.lean` | proved: objects are pairs of finite basis and finite classical value sets; morphisms are controlled quantum instruments, stored as one superoperator matrix, with Kraus-form blocks and joint trace preservation in the paper's form; composition is the paper's sum; discarding is the trace and the only morphism into `I`, so every morphism is a channel |
| Ex. 57 (`QC` is symmetric monoidal) | `QC.tensorHom`, `QC.block_tensorMat`, `QC.relabel`, `instance : MonoidalCategory QC`, `instance : SymmetricCategory QC` | `Quantum/Monoidal.lean` | proved: tensor is the Kronecker product with `(f ⊗ g)(y, z \| x, w) = f(y \| x) ⊗ g(z \| w)`, unit `(ℂ, {⋆})`; all coherence laws hold |
| Ex. 57 (quantum channels are the CPTP maps; states are density matrices) | `QC.channelEquiv`, `QC.stateEquiv`, `Superop.isKraus_iff_choi_posSemidef` | `Quantum/Processes.lean`, `Quantum/Superoperator.lean` | proved: morphisms between purely quantum systems correspond to completely positive (footnote 40) trace-preserving superoperators; states `I → H` correspond to positive semidefinite matrices of trace one. Choi's theorem is proved on the way |
| Ex. 57, Figure 2 (partial trace, unitary gate, controlled unitary, CPTP map, density matrix, `\|0⟩⟨0\|`, measurement, encoder, classical channel, distribution) | `QC.partialTrace`, `QC.unitaryGate`, `QC.controlledUnitary`, `QC.channel`, `QC.state`, `QC.basisState`, `QC.measure`, `QC.measureBasis`, `QC.prepare`, `QC.prepareBasis`, `QC.stochastic`, `QC.distribution`, `QC.prepareBasis_comp_measureBasis` | `Quantum/Processes.lean` | defined, each proved to be a morphism of `QC`; measurements are POVMs. Preparing and measuring in one basis is the identity |
| Ex. 57 (discarding everywhere, copying only on classical systems) | `QC.copy`, `QC.comonObj`, `QC.isCommComonObj`, `QC.copy_tensor`, `QC.ClassicalQC`, `QC.classicalCopyDiscard`, `QC.classicalMarkov` | `Quantum/Classical.lean` | proved: on every classical system (one-dimensional quantum part) copying and discarding form a commutative comonoid compatible with `⊗`; the full subcategory of classical systems is a Markov category. `QC` itself is only terminal (Definition 1). We do not prove the no-cloning theorem |
| Ex. 57 (classical channels are those of `FStoch`; `FStoch ↪ QC`) | `QC.classicalChannelEquiv`, `QC.FinStoch`, `QC.fstochEmbedding`, `QC.fstochEmbedding_fullyFaithful` | `Quantum/FStochEmbedding.lean` | proved: morphisms between purely classical systems are exactly stochastic matrices, and the functor from `DStoch` on finite types into `QC` is full and faithful. That it is monoidal is not proved |
| Sec. 7 (abstraction maps `τ` out of quantum systems, where determinism is undefined: measurements in Ex. 63, a channel in Ex. 77) | `ChannelAlignment`, `ChannelDownwardAbstraction`, `ChannelDownwardAbstraction.comp`, `DownwardAbstraction.toChannel`, `ChannelComponentAbstraction`, `ChannelComponentAbstraction.toDownward`, `ChannelComponentAbstraction.strict`, `ComponentAbstraction.toChannel` | `Quantum/Abstraction.lean` | defined: Defs. 14, 15 and 46 with the determinism condition dropped, since `QC` has no copy maps on quantum systems and Section 7 uses measurements as `τ`. Props. 17 and 47 are reproved in this form, and every abstraction of Defs. 15 and 46 is one of these. The basis measurement is a split epimorphism (`QC.isSplitEpi_measureBasis`), so it can serve as `τ` |
| Sec. 7, opening and interchange queries; Ex. 61 and Ex. 63 for the DAG `I → X → O`, `I → O` | `QC.TriangleModel`, `TriangleModel.openX`, `TriangleModel.marginalX`, `TriangleModel.interchangeX`, `TriangleModel.ofCircuit`, `TriangleModel.causal`, `TriangleModel.causal_channel`, `TriangleModel.IOConsistent`, `TriangleModel.InterchangeConsistent`, `TriangleModel.OpeningConsistent`, `QC.interchange_consistent_of_opening`, `TriangleModel.interchange_of_opening`, `TriangleModel.quantumWire_opening`, `TriangleModel.openingAbstraction`, `TriangleModel.quantumWireAbstraction` | `Quantum/WireInterpretation.lean` | proved for this DAG: the queries are defined by their diagrams in `QC`, a circuit is a model of `G` with `s_X = id` (Ex. 61), and a causal model gives Eq. (55). Opening consistency (57) plus a consistent `M⃗_X` implies interchange consistency (56); the second hypothesis is ours. Sanity check: every causal model abstracts a model of `G` with a quantum wire at `X`, whose `s_X` is a basis measurement. The three consistency equations hold, and opening at `X` is packaged as a `ChannelDownwardAbstraction` with `τ_X` the basis measurement (`TriangleModel.quantumWireAbstraction`). The queries for a general DAG are not defined, since `D(G, V_out)` is not evaluated in `QC` |
| Ex. 77 (quantum decision models; classical reduction) | `QC.DecisionModel`, `DecisionModel.probAB`, `DecisionModel.consistent_iff`, `DecisionModel.probAB_eq_of_component`, `DecisionModel.probBA_eq_of_component`, `DecisionModel.reduce_component`, `DecisionModel.quantumRealisation_isComponent`, `DecisionModel.quantumRealisation_probBA`, `DecisionModel.quantumRealisationDownward`, `DecisionModel.dephase_apply`, `DecisionModel.dephase_comp_reduce`, `DecisionModel.reduce_comp_dephase` | `Quantum/DecisionModel.lean` | proved: the downward abstraction with `τ = id` holds iff `P[A,B]` and `P[B,A]` agree; the component-level equations imply it; a preparation with `τ ∘ τ⁻¹ = id` gives the component-level equations for the questions (the initial states must match separately); reduced channels are diagonal in the measured basis. The component-level abstraction is stated by its equations, not as a `ChannelComponentAbstraction` |
| Ex. 58 (quantum circuit models; implementation by gates) | `QC.circuit`, `QC.circuit_prob_nonneg`, `QC.circuit_sum_prob`, `QC.unitaryGate_mul`, `QC.unitaryGate_one`, `QC.circuit_eq_gates`, `QC.circuit_product_gates`, `QC.circuit_basis_gates` | `Quantum/Circuit.lean` | partial: the circuit `N ∘ U ∘ E` is a classical channel, and implementing `U = T W V` by gates in sequence leaves it unchanged, which is the equation of a strict component-level abstraction. The paper's four-qubit figure, with gates acting side by side on chosen qubits, is not built, and no `ChannelComponentAbstraction` is constructed |
| Ex. 64 (quantum Geoguesser) | `QC.GeoModel`, `GeoModel.channel`, `GeoModel.openR`, `GeoModel.marginalR`, `GeoModel.interchangeR`, `GeoModel.causal_openR`, `GeoModel.interchangeR_of_openingR`, `GeoModel.quantumRoad_openingR`, `GeoModel.quantumRoad_interchangeR` | `Quantum/Geoguesser.lean` | partial: the model of the DAG, its overall channel, and opening and interchange at `R` with the causal model's form. Opening at `R` with a consistent `M⃗_R` implies interchange at `R` (the second hypothesis is ours). Sanity check: a quantum road wire. The conditions at `W` and `C` and the input-output condition are not formalized |
| Ex. 62 (a subclass of quantum causal models) | none | | out of scope: the quantum causal models of [CS16] are not defined in the paper, so there is nothing to compare with |
| App. B: Def. 68 (monoid structure, forms a monoid, homomorphism) | `QueryMonoidStructure`, `QueryMonoidStructure.FormsMonoid`, `QueryMonoidStructure.IsHom`, `IsPartialHom` | `Causal/QueryMonoid.lean` | defined. `IsPartialHom` is our reading of "homomorphism" for the partial map `ω` of an upward abstraction: units go to units, and where `ω` is defined on two factors it is defined on their composite and respects it |
| App. B: Ex. 69 (3) (`I^io` forms a monoid) | `ioMonoidStructure`, `ioMonoidStructure_formsMonoid` | `Causal/QueryMonoid.lean` | proved for any monoid `I` of interventions |
| App. B: Ex. 69 (1) (abstract Do-queries combine by union) | `doQueryUnion`, `VariableAlignment.cellSetHom` | `Causal/InterventionMonoid.lean` | defined: the partial operation `(O \| V_in, Do(S)) • (O \| V_in, Do(T)) = (O \| V_in, Do(S ∪ T))`. Our `Do(V)` is a parameterised signature, so we do not package it as a `QueryMonoidStructure` |
| App. B: Ex. 69 (2) (concrete Do-interventions form a monoid) | `OpenModel.ConcreteDo.instMonoid`, `ConcreteDo.act_mul`, `ConcreteDo.act_one` | `Causal/InterventionMonoid.lean` | proved: `Do(X = x) • Do(Y = y) = Do(X = x, Y \ X = y)` with unit `Do(∅)`, and `d • e` acts as Geiger's `act e * act d`. Non-commutative in an example: `Examples/InterventionMonoidSanity.lean`, `doOut_mul_ne` |
| App. B: Prop. 70 (a) (constructive abstraction) | `VariableAlignment.cellSetHom`, `VariableAlignment.doQueryMap_union`, `VariableAlignment.upHom`, `VariableAlignment.cellDoTransformation_omega_isPartialHom`, `VariableAlignment.concreteOmega`, `VariableAlignment.concreteOmega_isPartialHom`, sanity `Examples.InterventionMonoidSanity.not_concreteOmega_isPartialHom` (negation alignment) | `Causal/InterventionMonoid.lean`, `Examples/InterventionMonoidSanity.lean` | proved. For `π`: on intervened sets it is `S ↦ π(S)`, a homomorphism of subsets under union, and it sends `Do(S ∪ T)` to `Do(π(S) ∪ π(T))`. For `ω`: `Do(π(S) = p) ↦ Do(S = τ(p))` is a monoid homomorphism. On all of `Do(V_L)` the partial `ω` is a partial homomorphism, under the added hypothesis that every cell is non-empty. Sanity: `Examples/InterventionMonoidSanity.lean` |
| App. B: Prop. 70 (b) (iso-constructive abstraction) | `IsoConstructive.toExact_omega_isPartialHom`, `IsoConstructive.distributedAct_mul`, `distributedDo_mul` | `Causal/InterventionMonoid.lean`, `Causal/DistributedIntervention.lean` | proved: `ω` of the overall upward abstraction is a homomorphism, and the distributed Do-interventions compose as their indices. Sanity: `isoExample_omega_isPartialHom` |
| App. C: Rems. 71, 72, 74, Ex. 73 (comparison with the literature) | none | | not formalized: commentary, and in Ex. 73 a comparison with the definition of Englberger and Dhami. The comparison with Geiger et al. is made precise in the bridge theorems below |
| App. D: Eqs. (64) to (67) (self-dual compact closed cd-categories, flipped effects) | `SelfDualCompactCD`, `NormalisedSharp`, `EnoughNormalisedSharpStates`, `flipEffect`, `comp_flipEffect_self`, `copy_flipEffect`, `state_ext_of_flipEffect` | `Semantics/CompactClosed.lean` | proved: `SelfDualCompactCD` puts Mathlib's `ExactPairing X X` on a Mathlib `CopyDiscardCategory`, with (64) and (65) as fields; (67) and the separation by effects `o†` follow |
| App. D: Lemma 75 (Eq. (70)) | `lemma75` (alias `loop_eq_of_fixedPoint_iff`), `lemma75_parallel`, `feedbackLoop`, `parallelLoop`, `SharpOrthogonal`, `state_comp_loop_comp_flipEffect` | `Semantics/CompactClosed.lean` | proved for abstract morphisms `f` (or `F`) and `m` that satisfy the conclusion of Lemma 40 (`h40`), which is assumed, not derived from a causal model: Lemma 40 itself is proved only in `Type` (`Causal/Distributed.lean`). One added hypothesis `SharpOrthogonal W`: all scalars `y ≫ x†` with `x ≠ y` normalised sharp states coincide. The paper's last step applies (68), stated for sharp states, to the state `i ≫ loop f`, which is not known to be sharp; we do not claim the paper is false. `lemma75_parallel` also assumes that `F` is the identity on `V_in` |
| App. D: Lemma 75 in `Rel` | `RelCat.instMonoidal`, `RelCat.instSymmetric`, `RelCat.instCopyDiscard`, `RelCat.instExactPairing`, `RelCat.instSelfDualCompactCD`, `RelCat.enoughNormalisedSharpStates`, `RelCat.sharpOrthogonal`, `RelCat.loop_copyMech`, `RelCat.parallelLoop_copyPar` | `Semantics/Rel.lean`, `Semantics/RelLemma75.lean` | proved: Mathlib's `RelCat` is a symmetric monoidal copy-discard category with self-dual objects; every hypothesis of `lemma75`, the added one included, holds; and Lemma 75 runs on the mechanism `w := a` on Booleans, whose loop is the identity, both as `lemma75` (`loop_copyMech`) and as `lemma75_parallel` through the parallel channel `(a, w) ↦ (a, a)` (`parallelLoop_copyPar`) |
| App. D: Rem. 76 (split-node causal models) | none | | not formalized: commentary |
| App. F.2: Lemmas 79, 80 | none | | not formalized: both factor the query functor of `Inc(V)` or `L³(E)` through a functor into the free category on `Do(V)`, sending an interchange query to a composite diagram with copies. Our free categories on query signatures are path categories with sequential composition only, and `Do(V)` is a parameterised signature. The step "an input-preserving query map must send `Do(S)` to `Do(π(S))`" is the forcing step proved in `VariableAlignment.queryMap_unique` and `cells_inputs` |
| App. F.3: Def. 81 (the category `Model(C)`) | `Model`, `Model.Hom`, `Model.category`, `Hom.IsStrict`, `IsStrict.comp`, `Hom.IsMap`, `Hom.IsSurjectiveMap`, `MapHom` | `ModelCategory/Basic.lean` | defined and proved a category: objects are functors `Gen ⥤ C`, morphisms a functor and a natural transformation with epic deterministic components; strict morphisms are closed under composition. Maps are defined for path categories, matching the repository's sequential free categories |
| App. F.3: Def. 81 (abstract queries, downward and component-level abstraction as morphisms) | `Model.abstract_iff_strict`, `Model.downwardEquivMap`, `ComponentAbstraction.square`, `ComponentAbstraction.isStrict_homs`, `ComponentAbstraction.ofSquare` | `ModelCategory/Abstraction.lean` | proved: a model has abstract queries iff there is a strict morphism `Q_M ⟶ S_M`; downward abstractions are equivalent to maps; a component-level abstraction is a commuting square, and conversely |
| App. F.3: Eq. (74) (transformations as spans) | `Model.Transformation`, `UpwardAbstraction.toTransformation`, `toTransformation_lower_injective`, `DownwardAbstraction.toTransformation`, `Model.ofDownward_comp`, sanity `countUpward_transformation`, `countComponent_not_isStrict` | `ModelCategory/Transformation.lean`, `ModelCategory/Examples.lean` | proved in one direction: an upward abstraction gives a span with a strict surjective right leg and a left leg injective on queries between each pair of types. Not formalized: the converse, and injectivity on types. Prop. 17 is composition in `Model(C)` (`ofDownward_comp`) |
| App. F.3: Ex. 82 | none | | not formalized: our `Do(V)` is a parameterised signature, so not an object of `Model(C)`; `I^io` is indexed by interventions, not output sets; and `Do(∅)` takes inputs in `⟦V_in⟧ × ⟦∅⟧`, so the map is strict only up to isomorphism |

## Bridge theorems to `LeanInterp/CausalAbstraction`

| Statement | Lean name | What it proves |
|---|---|---|
| L-T open models run Geiger models | `OpenModel.run`, `OpenModel.existsUnique_solution` | `run M x` is Geiger's `solve` of `M.model.intervene (hard x)`; it is the unique solution |
| alignments | `VariableAlignment.toAlignment` | a disjoint variable alignment with non-empty cells gives a Geiger `Alignment` with total cell maps; unaligned low variables form Geiger's cell `⊥` |
| `τ` | `VariableAlignment.toAlignment_tau` | Geiger's `τ^π` is total and reads each cell with `τ_X` |
| `ω` on concrete Do-interventions | `VariableAlignment.interventionMap_fix` | Geiger's `ω^π` sends "inputs `i`, cells of `S` set to `s`" to "inputs `τ(i)`, `S` set to `τ(s)`" |
| constructive abstraction, both ways | `VariableAlignment.isConstructive_iff_geiger` | with finitely many low variables and non-empty cells: L-T Def. 24 holds iff high non-inputs are outputs and Geiger's Eq. (3) holds at every aligned hard intervention that fixes every input cell |
| Geiger to L-T | `VariableAlignment.isConstructive_of_geiger` | Geiger's Def. 33 (`IsConstructiveAbstraction`) implies L-T Def. 24 when high non-inputs are outputs, assuming finitely many low-level variables (`[Finite VL]`) and non-empty cells (`hne`) |
| L-T to Geiger fails | `Examples.InputMechanism.not_geiger`, `Examples.InputMechanism.idAlignment_isConstructive` | a one-variable example where L-T Def. 24 holds and Geiger's Def. 33 fails, because Geiger's notion also tests interventions that leave an input free |
| interchange interventions | `OpenModel.interchange_eq` | L-T's `Inc(S_j, x_j)` is Geiger's `interchangeIntervention` with sources `fix V_in x_j` (definitional) |
| model induction | `OpenModel.induce_parallelModel_eq`, `OpenModel.induce_solutions` | the model with update map `F_{ρ(M)}` (the parallel-mechanism model of `ρ(M)`) is Geiger's bijective translation (`CausalModel.translate`) of the model with update map `F_M`; its fixed points are `ρ` of the fixed points of `F_M` (from Geiger's `solutions_translate`). The first version stated this for `ρ(M)` itself, which held only because of the bug in `Respects` (see Def. 42) |
| parents | `OpenModel.IsEdge`, `OpenModel.parentsOf` | Def. 49 reads the causal graphs through Geiger's `CausalModel.IsParent`, with edges into inputs removed; Rem. 56 uses Geiger's `readsOnly_parents` |

Geiger's Definition 33 in Lean checks only Equation (3) on aligned interventions. The bridge
compares exactly that condition; it says nothing about the other clauses of Geiger's Definition 25.

## Findings about the paper

1. **Proposition 18 needs `π` to be injective on queries.** The paper states: "Let be
   (L, Q_L) → (H, Q_H) a downward abstraction, where Q_H is of the above form, with surjective τ.
   We obtain an upward abstraction (L, Q_L^Sh) ⇄ (H, Q_H^Sh) via: ω(π(Q), s) ↦ (Q, τ ∘ s)", and
   its proof begins "Surjectivity holds by construction". If two high-level queries `Q ≠ Q'` with
   the same types have `π(Q) = π(Q')`, this formula gives two values for `ω(π(Q), s)`, so it does
   not define a function. Our `ParamDownwardAbstraction.toUpward` assumes `QueryInjective`. For
   constructive and interchange abstraction we prove injectivity from non-empty cells
   (`VariableAlignment.queryInjective`, `incQueryInjective`).
2. **The proof of Corollary 30 names the wrong chosen input.** The paper writes: "Alternatively,
   apply Proposition 18 with Q_H = Inc(V_H), Q_L = Inc(V_L). For Q = Inc(S_1, . . . , S_n) we take
   Z_Q = S_1 ⊗ · · · ⊗ S_n." The inputs of `Inc(S_1, ..., S_n)` are `n + 1` copies of `V_in`, so
   `S_1 ⊗ ... ⊗ S_n` is not one of them. Plugging sharp states into `S_1 ⊗ ... ⊗ S_n` would give
   concrete Do-interventions, not the interchange interventions of the corollary. The formula of
   Corollary 30, `ω(Inc(π(S_j), x_j)) := Inc(S_j, τ ∘ x_j)`, is what Proposition 18 gives with
   chosen input `Z_Q = V_in^{⊗ n}`, the source inputs. We formalize that version. The same sentence
   in the proof of Corollary 37 ("Z_Q is S1 ⊗ · · · ⊗ Sn") is correct there, because the inputs of
   a counterfactual query are the `S_j`; the text of Corollary 30 appears to copy it.
3. **Terminology differs between Section 6.2 and Appendix A.1.** Definition 49 calls the
   conditions "simple" and "extra-simple". The proof in Appendix A.1 uses other names: "Cartesian
   case Cart(S): Suppose that π is not strong", and "Markov case Markov(S): Suppose that π is not
   extra strong". We read "strong" as "simple" and "extra strong" as "extra-simple".
4. **Constructive abstraction differs from Geiger et al.'s on free inputs.** This is not an error
   but a difference worth stating. L-T inputs have no mechanism, so Definition 24 only constrains
   interventions that fix the inputs. Geiger et al.'s Definition 33 also constrains interventions
   that leave inputs to their mechanisms. `Examples/InputMechanism.lean` proves the gap.
5. **Half of a condition of Definition 42 follows from Equation (41).** Definition 42 asks that the
   induced channel be "acyclic, with inputs W_in", and footnote 29 explains: "the inputs as
   defined via (37) coincide with that set W_in". It also asks that `ρ` split as `ρ_in ⊗ ρ_in⊥`
   (Equation (41)). In the deterministic setting the splitting already implies one half of the
   input condition: the induced channel acts as the identity on every variable of `W_in`
   (`OpenModel.induce_parallel`). We do not derive the other half, that no variable outside
   `W_in` has a component of the input form (37). This is a redundancy, not an error.
6. **Proposition 67 is false in `CD(S)` as stated.** Definition 50 calls a partition structurally
   well-behaved for `CD(S)` when it is "extra-simple and full". The proof of Proposition 67 claims
   that each `π^S(c_X)` "involves no discarding, since it normalised and fullness ensures that
   every input to the diagram has a path to an output". Fullness only gives a path from each
   `v ∈ π(Y)` into `π(X)` in the whole low-level graph. That path may run through the cell of
   another parent of `X`, so inside `π^S(c_X)` the wire `v` can still be discarded.
   `Examples/FullNotEnough.lean` gives the counterexample. High level: `I → X → Z`, and `X' `
   has parents `X` and `Z`. Low level: `i → w → z → x'`, with cells `{i}`, `{w}`, `{z}`, `{x'}`.
   The partition is extra-simple and full, yet for the query `(X' | V_in, Do(Z))` the diagram
   `π^S(|Q|_H)` keeps a copy of `c_w` whose output is discarded, while `|π(Q)|_L` is the single
   box `c_x'`. This holds for every choice of box images (`not_squareCD_any`). Both necessity
   claims of the proof hold (`isExtraSimple_of_square_cd`, `isFull_of_square_cd`). The exact
   condition is our **box-fullness**: for each non-input parent `Y` of a non-input `X`, each
   `v ∈ α(Y)` has a path avoiding `π(Pa(Y))` to some `w ∈ π(Y)` with an edge into `α(X)`. Eq. (52)
   holds in `CD(S)` iff `π` is extra-simple and box-full (`Partition.square_cd_iff`). The
   earlier sufficient condition, strong fullness, implies box-fullness, but not conversely.
   **Theorem 51 (2) ⇒ (1) fails in `CD(S)` as well**, since its proof goes through
   Proposition 67. On the same signatures take `X = f(I)`, `Z = g(X)` and `X' = h(Z)`, where the
   mechanism of `X'` ignores its parent `X` (Definition 10 allows this), and `w = f(i)`,
   `z = g(w)`, `x' = h(z)`, with `τ` the identity on each cell. The abstraction is constructive,
   every hypothesis of Theorem 51 holds, and the partition is extra-simple and full, yet it is
   not mechanism-level in `CD(S)` (`Examples.FullNotEnough.not_theorem51_cd`). The corrected
   Theorem 51 replaces full by box-full (`Partition.theorem51_cd`).
7. **Example 27 gives the wrong range for the group counts.** The paper writes "G1 is valued in
   [1, 33]". `G_1` counts the yes votes of 33 voters, so it can be `0`. We take values in `ℕ`.

## Shared code and bridges

`LeanInterp/Bridges/ProbabilisticModels.lean` (rows in `LeanInterp/Bridges/STATUS.md`) puts the
language models of Bradley and Vigneaux into Lorenz and Tull's compositional models in `DStoch`,
shows that coarsening texts is a downward abstraction exactly when the step kernel is lumpable, and
relates Zhu et al.'s stochastic intervention to Lorenz and Tull's interventions by a state.

* `Bridges/LLMLorenzTull.lean` (rows in `LeanInterp/Bridges/STATUS.md`): a transformer's
  embedding, layers and readout form a model in `DStoch` that is a downward and an upward
  abstraction onto the token-level language model.
