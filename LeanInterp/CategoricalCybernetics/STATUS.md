# Status: Towards Foundations of Categorical Cybernetics (arXiv:2105.06332)

Capucci, Gavranović, Hedges and Rischel. Names live in `LeanInterp.CategoricalCybernetics`; bridges
live in `LeanInterp.Bridges.CategoricalCybernetics*`. No `sorry`, no new axiom. Status words:
**proved**, **defined**, **sanity check**, **counterexample**, **open**, **analogy**, **reused**.
"Proved per cell" means proved for every cell, without the statement about functors.

## Hypotheses we add

* Actegories are Mathlib's `MonoidalLeftAction M C`. The paper takes `M` strict; we do not.
  Associativity and unit laws of `Para` therefore hold up to isomorphism of parameters.
* `Para(C)` is formalised as parametrised morphisms (1-cells), 2-cells, and the 1-categorical
  quotient `Para M C` by isomorphism of parameters. The `Bicategory` instance is open.
* Optics and open games are done on sets (concrete lens form). Mixed optics are not formalised.

## Para (Section 2)

| Item | Lean name | File | Status |
|---|---|---|---|
| Actegory (Def. 1) | `MonoidalLeftAction` (Mathlib) | none | reused |
| 1-cells, identity, 1-composition (Def. 2) | `ParaHom`, `ParaHom.id`, `ParaHom.comp` | `Para.lean` | proved |
| 2-cells, vertical and horizontal composition | `ParaHom.Cell`, `Cell.vcomp`, `Cell.hcomp` | `Para.lean` | proved |
| Reparametrisation (Remark 3) and equation (3) | `ParaHom.reparam`, `reparamCell`, `reparam_comp` | `Para.lean`, `ParaLaws.lean` | proved |
| Associativity and unit laws up to iso 2-cell | `ParaHom.comp_assoc`, `id_comp`, `comp_id`, `comp_congr` | `ParaLaws.lean` | proved |
| 1-categorical quotient | `Para`, `Para.instCategory` | `ParaLaws.lean` | proved |
| Hom-categories of 2-cells, interchange | `ParaHom.instCategory`, `Cell.hcomp_vcomp` | `ParaBicategory.lean` | proved |
| `Para(C)` is a bicategory | `ParaIsBicategory` | `ParaBicategory.lean` | open |
| `Para` is a monad on actegories (Prop. 5) | none | none | open, not stated |
| Monoidal structure on `Para(C)` (Sec. 2.1, Def. 6, Remark 7) | none | none | open, not stated |

## Optics (Section 3)

| Item | Lean name | File | Status |
|---|---|---|---|
| Lens of sets, composition, tensor | `Lens`, `Lens.comp`, `Lens.tensor` | `Optic.lean` | proved |
| Optic with explicit residual, sliding equivalence (Def. 8) | `Optic`, `Optic.Sliding`, `Optic.Equiv` | `Optic.lean` | proved |
| `Lens(Set) = Optic_×(Set)` (Remark 9) | `Optic.equivLens`, `Optic.toLens_comp` | `Optic.lean` | proved |
| Parametrised lens, composition, reparametrisation (Section 4) | `ParaLens`, `ParaLens.comp`, `ParaLens.reparam`, `reparam_reparam` | `ParaLens.lean` | proved |
| Gradient descent as a controller (Construction 11) | `gradientDescent`, `ParaLens.learner`, `learner_put_fst`, `learner_neg_put_fst` | `ParaLens.lean` | proved |
| A worked gradient step | `scalarNeuron_step` | `ParaLens.lean` | sanity check |
| Action of `Optic(M)` on `Optic(C, D)` (Prop. 10), states and costates of optics | none | none | open, not stated |
| GAN, weight tying (Figure 7) | none | none | open, not formalised |

## Selection relations and open games (Sections 5 and 6)

| Item | Lean name | File | Status |
|---|---|---|---|
| Selection relation, `argmax` (Def. 12, Ex. 13) | `SelRel`, `SelRel.argmax` | `OpenGames.lean` | defined |
| `S` on a lens, functoriality (Def. 12) | `SelRel.map`, `map_comp`, `map_id` | `OpenGames.lean` | proved |
| Nash product (Prop. 14) | `SelRel.nash` | `OpenGames.lean` | defined |
| Naturality of the Nash product (proof of Prop. 14) | `SelRel.nash_map` | `OpenGames.lean` | proved for `Lens(Set)` |
| Associativity, unit, commutativity of the Nash product | none | none | open |
| Grothendieck category of selection relations (Def. 16) | none | none | open |
| Open game, equilibria (Section 6) | `OpenGame`, `OpenGame.equilibria` | `OpenGames.lean` | defined |
| Pull back or push forward gives the same equilibria up to `get` | `OpenGame.equilibria_withSel_map` | `OpenGames.lean` | proved |
| One-player game | `decision`, `decision_equilibria` | `OpenGames.lean` | proved |
| Prisoner's Dilemma: unique Nash equilibrium `(D, D)` (instance of Ex. 15; payoffs are ours) | `pdGame`, `pdGame_equilibria` | `PrisonersDilemma.lean` | proved |
| Modified game: solution `(C, C)`, pulled back and pushed forward | `pdHicks`, `pdHicks_equilibria`, `pdHicks_pushforward`, `pdHicks_ne_nash` | `PrisonersDilemma.lean` | proved |
| Strong monoidal functor `Para(Lens(Set)) → OG` | none | none | open |

## Bridges (instances of the general `Para`)

| Existing structure | Result | Lean name | Status |
|---|---|---|---|
| `GradientLearning.ParaCell` (Cruttwell Def. 2.1) | is `ParaHom` of the self-action; composition, identity, equivalence, reparametrisation agree | `Bridges.toParaHom_comp`, `toParaHom_id`, `toParaHom_equiv_iff`, `toParaHom_reparam` | proved (`rfl`) |
| `GradientLearning.ParaMap`, `EuclidPara` (FST Def. III.1) | functor to `Para Euclid Euclid`; composition holds up to the swap of parameters | `Bridges.paraMapToHom_comp`, `fstToPara` | proved |
| same | the functor is not faithful: `p ↦ p` and `q ↦ q/2` agree in `Para(Smooth)` and differ in FST's `Para` | `Bridges.fstToPara_not_faithful` | counterexample |
| `GradientLearning.Lens (Type)` | `ParaLens` is `ParaHom` of the self-action of `Lens (Type u)`; composition, identity, reparametrisation | `Bridges.paraLensToHom_comp`, `paraLensToHom_id`, `paraLensToHom_reparam` | proved (`rfl`) |
| `paraR`, `updateLens` (Cruttwell Sec. 3, Eq. 8) | `(G ⊗ 1) ; R(f)` is `rdParaLens f` reparametrised by `gd_{-1}` | `Bridges.learner_eq_reparam_paraR` | proved |
| `ParaMap.learner` (FST Thm. III.2) | update and request are those of the `Para(R)` cell fed the loss gradient, request translated by `ErrorFn.target` | `Bridges.fst_update_eq`, `fst_request_eq` | proved per cell; equality of the two functors is open |
| `ValueIterationOptics.Lens` | equivalent to `Lens`; composition, identity, costate agree; Bellman backup closes the same lens | `Bridges.lensEquiv`, `toCC_comp`, `toCC_costate`, `bellman_costate` | proved (`rfl`) |
| `ValueIterationOptics.ParaLens` (`Lens (P × X) …`) | parametrised lens with port `(P, 1)` | `Bridges.tdParaLensEquiv` | proved |
| `ValueIterationOptics.StochOptic` | analogy: same residual-pairing shape, but the forward pass lives in `Kl(Dist)`, a mixed optic | none | analogy |
| `BayesianLenses.StatLens` | analogy: backward map indexed by a prior in `PMF X` and carrying channels, not points; composition `π ↦ d†_{c∘π} ≫ c†_π` has the shape of lens composition with the state in place of the input | none | analogy |

## Shared code and bridges

Nothing in `GradientLearning`, `ValueIterationOptics` or `BayesianLenses` was edited.
