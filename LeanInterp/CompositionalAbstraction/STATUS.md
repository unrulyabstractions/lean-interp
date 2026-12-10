# Status: Lorenz and Tull, Causal and Compositional Abstraction (arXiv:2602.16612)

This folder formalizes *Causal and Compositional Abstraction* (Robin Lorenz and Sean Tull, 2026)
in Lean 4 with Mathlib. Work in progress: this file lists what has landed so far.

## How to read this formalization

Start with `Semantics.lean`, then `Model.lean`, then `Abstraction.lean`. `Examples/Toy.lean`
shows the definitions on two tiny models.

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
