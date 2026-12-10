# Status: Lorenz and Tull, Causal and Compositional Abstraction (arXiv:2602.16612)

This folder formalizes *Causal and Compositional Abstraction* (Robin Lorenz and Sean Tull, 2026)
in Lean 4 with Mathlib. Work in progress: this file lists what has landed so far.

## How to read this formalization

Start with `Semantics.lean`, then `Model.lean`, then `Abstraction.lean`. `Examples/Toy.lean`
shows the definitions on two tiny models.

The causal part lives in `Causal/`. Read `OpenModel.lean` first: it builds the paper's open causal
models on top of Geiger et al.'s causal models (`LeanInterp/CausalAbstraction`). Then read
`ExactTransformation.lean` (Section 5.1), `Constructive.lean` (Section 5.2), `Bridge.lean` (the
link to Geiger et al.), `Interchange.lean` (Section 5.3), `Counterfactual.lean` (Section 5.4) and
`Distributed.lean` (Section 5.5).

Two encodings recur.

* **Sets of variables as types.** The paper's query types are lists of variables. We use sets of
  variables, answered by their settings `Setting Val S = ∀ X : S, Val X`. No general result looks
  inside a type, so this loses nothing for the results stated here.
* **Chosen inputs.** Proposition 18 needs each query to have a chosen input `Z_Q`. We model such
  signatures as `ParamQuerySignature`, whose queries have an ordinary input `X`, a chosen input
  `Z` and an output `Y`, answered by a morphism `⟦X⟧ ⊗ ⟦Z⟧ ⟶ ⟦Y⟧`.

The causal results are for the deterministic case: the semantics category is `Type` (functions),
and every model has a well-founded evaluation order, so each hard intervention has one solution.

## Map from the paper

| Paper | Lean name | File | Status |
|---|---|---|---|
| Sec. 2, symmetric monoidal categories | Mathlib `SymmetricCategory` | Mathlib | reused |
| Def. 2 (Markov category), Eq. (2) (deterministic) | Mathlib `MarkovCategory`, `Deterministic` | Mathlib | reused |
| Ex. 3 (FStoch) | Mathlib `Stoch` (Markov kernels) | Mathlib | reused; `FStoch` is its full subcategory on finite sets |
| Eq. (3) (sharp states) | `SharpState`, `sharpStateEquiv` | `Semantics.lean` | defined; in `Type` sharp states are elements (proved) |
| functions as a Markov category | `typesCopyDiscard`, `typesMarkov`, `types_deterministic` | `Semantics.lean` | proved |
| Defs. 5, 6, 8 (signature, model, model of queries) | `QuerySignature`, `QueryModel`, `QueryModel.functor` | `Model.lean` | defined; free category is `Paths` (sequential composition only) |
| Def. 7 (compositional model) | `CompositionalModel` | `Model.lean` | defined, with any category of diagrams |
| Def. 9 (abstract queries) | `AbstractQueryModel`, `AbstractQueryModel.functor_eq` | `Model.lean` | proved |
| Def. 14 (type alignment) | `TypeAlignment` | `Abstraction.lean` | defined |
| Eq. (15) (consistency) | `TypeAlignment.Consistent` | `Abstraction.lean` | defined |
| Def. 15 (downward abstraction) | `DownwardAbstraction`, `natTrans`, `consistent_iff_natTrans` | `Abstraction.lean` | defined; equivalence with a natural transformation proved |
| Def. 16 (upward abstraction) | `UpwardAbstraction` | `Abstraction.lean` | defined |
| Prop. 17 | `TypeAlignment.comp`, `DownwardAbstraction.comp`, `UpwardAbstraction.comp` | `Abstraction.lean` | proved |
| Prop. 18 | `ParamDownwardAbstraction.toUpward` | `Abstraction.lean` | proved, with an extra injectivity hypothesis |
| Prop. 78 | `UpwardAbstraction.toSpanLower`, `toSpanUpper`, `ofSpan` | `Abstraction.lean` | proved, both directions |
| toy downward abstraction | `Examples.Toy.countAbstractsAnd` | `Examples/Toy.lean` | sanity check |
| Def. 10, Sec. 3.1 (open causal model), deterministic case | `Causal.OpenModel`, `OpenModel.run` | `Causal/OpenModel.lean` | defined on Geiger's `CausalModel` with `IsRecursive`; unique solutions proved |
| Eqs. (8), (10) (input-output and open channels) | `OpenModel.ioChannel`, `OpenModel.doChannel` | `Causal/OpenModel.lean` | defined |
| Sec. 3.2.3 (abstract Do-queries `Do(V)`) | `OpenModel.doSignature`, `OpenModel.doModel` | `Causal/OpenModel.lean` | defined |
| Sec. 3.2.2 (signature `I^io`) | `ioSignature`, `InterventionSet`, `InterventionSet.ioModel` | `Causal/ExactTransformation.lean` | defined |
| Def. 21 (exact transformation) | `ExactTransformation` | `Causal/ExactTransformation.lean` | defined |
| Prop. 22 | `ExactTransformation.toUpward`, `ofUpward`, `typeMap_eq_id`, `ofUpward_toUpward` | `Causal/ExactTransformation.lean` | proved, both directions |
| Sec. 3.2.3 (concrete Do-interventions) | `OpenModel.ConcreteDo`, `OpenModel.doInterventions` | `Causal/ExactTransformation.lean` | defined |
| Def. 23 (strong causal abstraction) | `StrongCausalAbstraction` | `Causal/ExactTransformation.lean` | defined |
| Def. 19 (disjoint variable alignment), Eq. (14) | `VariableAlignment`, `cellSet`, `tauSet`, `tauSet_surjective` | `Causal/Constructive.lean` | defined; `τ_S` surjective proved |
| Def. 24 (constructive abstraction) | `VariableAlignment.IsConstructive` | `Causal/Constructive.lean` | defined |
| Thm. 25 | `VariableAlignment.toDownward`, `isConstructive_iff_downward`, `queryMap_unique` | `Causal/Constructive.lean` | proved, both directions; the query map is forced |
| Cor. 26 | `VariableAlignment.toConcreteUpward` | `Causal/Constructive.lean` | proved, assuming non-empty cells |
| Sec. 3.2.4 (interchange interventions, Eq. (12)) | `OpenModel.interchange`, `OpenModel.incChannel` | `Causal/Interchange.lean` | defined |
| Sec. 3.2.4 (abstract interchange queries `Inc(V)`) | `IncType`, `OpenModel.incSignature`, `OpenModel.incModel` | `Causal/Interchange.lean` | defined |
| Def. 28 (interchange abstraction) | `VariableAlignment.IsInterchange` | `Causal/Interchange.lean` | defined |
| Prop. 29 | `VariableAlignment.isInterchange_iff_downward`, `incDownward` | `Causal/Interchange.lean` | proved, both directions |
| Cor. 30 | `VariableAlignment.toInterchangeUpward` | `Causal/Interchange.lean` | proved, assuming non-empty cells, with chosen input `V_in^n` (see findings) |
| Rem. 31 (constructive implies interchange) | `VariableAlignment.IsConstructive.isInterchange` | `Causal/Interchange.lean` | proved |
| Sec. 5.4, Def. 32 (FCM), Ex. 33 | `FCM` | `Causal/Counterfactual.lean` | defined, deterministic given one joint noise variable with a `PMF`; independent exogenous variables are the product case |
| Eq. (30) (counterfactual queries `L3(E)`) | `FCM.cfChannel` | `Causal/Counterfactual.lean` | defined, pointwise as a function into `PMF` |
| Def. 35 (counterfactual abstraction) | `IsCounterfactual` | `Causal/Counterfactual.lean` | defined, Eq. (31) stated pointwise |
| Prop. 36 | none | | out of scope: needs the Markov category of `PMF` kernels, which Mathlib does not provide (Mathlib's `Stoch` is measure-theoretic). In our pointwise encoding Eq. (31) is the consistency condition by definition |
| Cor. 37 | `IsCounterfactual.concrete` | `Causal/Counterfactual.lean` | proved in the concrete form, Eq. (34); the upward abstraction object is out of scope for the same reason |
| Q-τ consistency, Cor. 38 | `QTauConsistent`, `IsCounterfactual.qTauConsistent` | `Causal/Counterfactual.lean` | defined; one direction proved (counterfactual implies Q-τ consistent) |
| sufficient condition (our addition) | `isCounterfactual_of_worlds` | `Causal/Counterfactual.lean` | proved: a noise map plus world-by-world constructive abstraction gives counterfactual abstraction |
| Def. 39 (parallel mechanism channel) | `OpenModel.parallel`, `OpenModel.parallelModel` | `Causal/Distributed.lean` | defined (forward direction; the converse construction is not needed for Geiger-style models) |
| Lemma 40 | `OpenModel.run_eq_self_iff`, `OpenModel.ioChannel_eq_iff` | `Causal/Distributed.lean` | proved |
| Def. 42 (model induction), Eqs. (40), (41) | `SplitIso`, `OpenModel.inducedChannel`, `OpenModel.Respects`, `OpenModel.induce` | `Causal/Distributed.lean` | defined; acyclicity read as recursiveness |
| Def. 42, "with inputs `W_in`" | `OpenModel.induce_parallel` | `Causal/Distributed.lean` | proved: follows from Eq. (41) |
| Prop. 43 | `OpenModel.induce_ioChannel`, `inductionTransformation` | `Causal/Distributed.lean` | proved, for any family of intervened models respected by `ρ` |
| Eq. (43) (composite) | `ExactTransformation.comp` | `Causal/ExactTransformation.lean` | proved |
| Ex. 41, Eqs. (45), (46) | none | | not formalized: computations of parallel channels after interventions |
| Def. 44, Prop. 45 (iso-constructive and iso-interchange abstraction) | none | | not formalized. The two halves are formalized (Prop. 43 and Cor. 26), and `ExactTransformation.comp` composes exact transformations, but Cor. 26 is stated as an upward abstraction between Do-query models, not as an exact transformation of intervention sets; turning it into one needs transport between `π(V_H^in)` and `V_L^in`. The paper calls Prop. 45 true "by construction" |
| Prop. 18 hypothesis in `Type` | `ParamDownwardAbstraction.surjectiveOnSharp_types` | `Abstraction.lean` | proved |
| Geiger's notion is strictly stronger | `Examples.InputMechanism.idAlignment_isConstructive`, `not_geiger` | `Examples/InputMechanism.lean` | proved counterexample |

## Bridge theorems to `LeanInterp/CausalAbstraction`

| Statement | Lean name | What it proves |
|---|---|---|
| L-T open models run Geiger models | `OpenModel.run`, `OpenModel.existsUnique_solution` | `run M x` is Geiger's `solve` of `M.model.intervene (hard x)`; it is the unique solution |
| alignments | `VariableAlignment.toAlignment` | a disjoint variable alignment with non-empty cells gives a Geiger `Alignment` with total cell maps; unaligned low variables form Geiger's cell `⊥` |
| `τ` | `VariableAlignment.toAlignment_tau` | Geiger's `τ^π` is total and reads each cell with `τ_X` |
| `ω` on concrete Do-interventions | `VariableAlignment.interventionMap_fix` | Geiger's `ω^π` sends "inputs `i`, cells of `S` set to `s`" to "inputs `τ(i)`, `S` set to `τ(s)`" |
| constructive abstraction, both ways | `VariableAlignment.isConstructive_iff_geiger` | with finitely many low variables: L-T Def. 24 holds iff high non-inputs are outputs and Geiger's Eq. (3) holds at every aligned hard intervention that fixes every input cell |
| Geiger to L-T | `VariableAlignment.isConstructive_of_geiger` | Geiger's Def. 33 (`IsConstructiveAbstraction`) implies L-T Def. 24 when high non-inputs are outputs |
| L-T to Geiger fails | `Examples.InputMechanism.not_geiger` | a one-variable example where L-T Def. 24 holds and Geiger's Def. 33 fails, because Geiger's notion also tests interventions that leave an input free |
| model induction | `OpenModel.induce_model_eq`, `OpenModel.induce_solutions` | L-T's induced model `ρ(M)` is Geiger's bijective translation (`CausalModel.translate`) of the model with update map `F_M` (definitional); its solutions are `ρ` of the fixed points of `F_M` (from Geiger's `solutions_translate`) |
| interchange interventions | `OpenModel.interchange_eq` | L-T's `Inc(S_j, x_j)` is Geiger's `interchangeIntervention` with sources `fix V_in x_j` (definitional) |

Geiger's Definition 33 in Lean checks only Equation (3) on aligned interventions. The bridge
compares exactly that condition; it says nothing about the other clauses of Geiger's Definition 25.

## Findings about the paper

1. **Proposition 18 needs `π` to be injective on queries.** The paper states: "Let be
   (L, Q_L) → (H, Q_H) a downward abstraction, where Q_H is of the above form, with surjective τ.
   We obtain an upward abstraction (L, Q_L^Sh) ⇄ (H, Q_H^Sh) via: ω(π(Q), s) ↦ (Q, τ ∘ s)". If two
   high-level queries `Q ≠ Q'` with the same types have `π(Q) = π(Q')`, this formula gives two
   values for `ω(π(Q), s)`, so it does not define a function. Our `ParamDownwardAbstraction.toUpward`
   assumes `QueryInjective`. For constructive and interchange abstraction we prove injectivity from
   non-empty cells (`VariableAlignment.queryInjective`, `incQueryInjective`).
2. **The proof of Corollary 30 names the wrong chosen input.** The paper writes: "Alternatively,
   apply Proposition 18 with Q_H = Inc(V_H), Q_L = Inc(V_L). For Q = Inc(S_1, . . . , S_n) we take
   Z_Q = S_1 ⊗ · · · ⊗ S_n." The inputs of `Inc(S_1, ..., S_n)` are `n + 1` copies of `V_in`, so
   `S_1 ⊗ ... ⊗ S_n` is not one of them. Plugging sharp states into `S_1 ⊗ ... ⊗ S_n` would give
   concrete Do-interventions, not the interchange interventions of the corollary. The formula of
   Corollary 30, `ω(Inc(π(S_j), x_j)) := Inc(S_j, τ ∘ x_j)`, is what Proposition 18 gives with
   chosen input `Z_Q = V_in^{⊗ n}`, the source inputs. We formalize that version.
3. **Constructive abstraction differs from Geiger et al.'s on free inputs.** This is not an error
   but a difference worth stating. L-T inputs have no mechanism, so Definition 24 only constrains
   interventions that fix the inputs. Geiger et al.'s Definition 33 also constrains interventions
   that leave inputs to their mechanisms. `Examples/InputMechanism.lean` shows the gap.
