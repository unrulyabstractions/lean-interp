# Status: categorical semantics of compositional reinforcement learning

Paper: Bakirtzis, Savvas and Topcu, *Categorical Semantics of Compositional Reinforcement
Learning*, JMLR 26 (2025), arXiv 2208.13687. Status words: **proved**, **defined**, **stated,
open**, **out of scope** (with the reason), **sanity check**, **counterexample** (a Lean proof that
a printed claim fails).

Every file builds with no placeholder proofs and no new axioms. The paper works with discrete
(finite support) transitions "for simplicity". We follow it. A transition is a `FinDist`: a
finitely supported nonnegative weight function of total mass one. The paper's MDP has actions
that vary with the state and no discount, so it is not `FiniteMDP`. The embedding of `FiniteMDP`
is in `Embedding.lean`.

## 1. The category of MDPs (Section 2)

| Paper | Lean name | Status |
|---|---|---|
| Definition 1, MDP `(S, A, ψ, T, R)` | `CMDP` | defined |
| Definition 2, morphism `(f, g)` with three squares | `CMDP.Hom` | defined |
| Composition and identity make a category | `CMDP.instCategory` | proved |
| Definition 3, `∅` and `pt c` | `CMDP.empty`, `CMDP.pt` | defined |
| Proposition 5, `∅` initial | `CMDP.emptyIsInitial` | proved |
| Proposition 5, `M → pt c` exists iff `R ≡ c`, then unique | `exists_hom_pt_iff`, `toPt_unique` | proved |
| Definition 6, subprocess, full subprocess | `IsSubprocess`, `IsFull` | defined |
| Equation (5), maximal subprocess on `U` | `CMDP.sub`, `mem_sub_action_iff` | proved |
| Proposition 7, unique factorization through the maximal subprocess | `exists_unique_factor` | proved |
| Definition 22, puncturing | `puncture`, `puncture_actions_iff` | proved |

## 2. Pushouts (Section 3.2)

| Paper | Lean name | Status |
|---|---|---|
| Theorem 19, pushouts exist: glue states, glue actions, push the transition forward | `glue`, `glueIsColimit` | proved |
| Proposition 20, gluing along subprocesses gives subprocesses | `glue_isSubprocess` | proved |
| Corollary 21, finite colimits | `instHasFiniteColimits` | proved |
| Concrete pushout | `ExamplesZigZag` | sanity check |

## 3. Pullbacks (Section 3.1)

| Paper | Lean name | Status |
|---|---|---|
| Equation (10), the conditional product | `FinDist.condProd` | defined |
| Proposition 12, the two marginals of the conditional product | `map_fst_condProd`, `map_snd_condProd` | proved |
| Theorem 8, the pullback MDP | `pb`, `pbFst`, `pbSnd` | proved (discrete case) |
| Definition 10, conditionally independent | `CondIndep` | defined |
| Proposition 11, universal among conditionally independent pairs | `existsUnique_lift` | proved |
| The hypothesis of Proposition 11 is necessary | `exists_lift_iff` | proved |
| Proposition 9, injective maps are conditionally independent | `condIndep_of_injective` | proved, sharper: only one of the two maps must be injective |
| Proposition 23, puncturing a glued MDP | none | out of scope: not formalized |
| Theorem 17, general measurable pullbacks over Polish spaces with local fibrations | none | out of scope: needs disintegration of kernels |
| A pair that is not conditionally independent has no lift (the paper does not claim otherwise) | `coin_no_lift` | sanity check |

## 4. Static obstacles (Section 3.1)

| Paper | Lean name | Status |
|---|---|---|
| Proposition 24, `M°₁₂` is the pullback of `M°₁ → M ← M°₂` | `punctureUnionIsLimit` | proved |
| Proposition 24, `M` is the pushout of `M°₁ ← M°₁₂ → M°₂` | `not_pushout` | counterexample: the printed claim is false |

## 5. Compositionality (Section 3.2)

| Paper | Lean name | Status |
|---|---|---|
| Optimal value as a predicate (Bellman optimality with the maximum explicit) | `IsOptimalValue`, `BellmanAt` | defined |
| The optimal value on finitely many states is unique | `isOptimalValue_unique` | proved |
| A policy's value is unique and below the optimal value | `value_unique`, `value_le_optimal` | proved |
| Zig-zag `M₀ ← N₀ → M₁ ← ⋯ → Mₙ` and its composite | `ZigZag`, `ZigZag.composite` | defined |
| Forward-moving: each `Nᵢ` is a full subprocess of `Mᵢ` and also a subprocess of `Mᵢ₊₁` (the second is our addition) | `ZigZag.IsForwardMoving` | defined |
| Induction step of Theorem 25 | `glue_isOptimalValue`, `glue_solved` | proved |
| Theorem 25: the assembled policy is optimal in the composite | `Assembled.solved` | proved, with our reading of "monotonic" (below) |
| Sanity instance of the induction step of Theorem 25, on a two-piece task | `exampleSolved` | sanity check (not an instance of `Assembled.solved` itself) |
| Theorem 25 with each component optimised on its own | `composite_not_standalone` | counterexample |

### Our reading of Theorem 25

The paper asks for a "monotonic" optimal value and an "optimal policy of `Mᵢ` given `Rᵢ`".
Taken literally the monotonicity condition holds for every zig-zag, because the composite and the
tail composite have the same optimal value on `Mᵢ`. Taken literally the policy is the one that is
optimal for `Mᵢ` alone. That reading is false (`composite_not_standalone`). The statement we prove
says that component policies are optimal for `Mᵢ` with the exit states carrying the value of the
continuation. This is the dynamic-programming reading and matches the paper's proof, which builds
the composite from the right.

## 6. Symmetry (Section 3.3)

| Paper | Lean name | Status |
|---|---|---|
| Group of symmetries acting by automorphisms | `IsSymmetry` | defined |
| `M × G`, its projection and its action | `withGroup`, `withGroupFst`, `withGroupAct` | proved |
| Proposition 26, `M/G` is the pushout of the projection and the action | `quotient`, `quotient_universal` | proved |
| The two inclusions of the pushout agree | `quotientMap_inl_eq_inr` | proved |
| A morphism factors through `M/G` only if it is `G`-invariant | none | not stated |
| A concrete quotient | none | not stated |

## 7. Values along a morphism (not in the paper)

| Claim | Lean name | Status |
|---|---|---|
| Look-ahead values are preserved | `qVal_map` | proved |
| `v* ≤ v*_N ∘ f` | `optimal_le_comp` | proved |
| `v* = v*_N ∘ f` when `g` is onto over each state | `optimal_eq_comp`, `IsFull.fiberSurjective` | proved |
| Related policies have related values | `isValueOf_comp` | proved |

## 8. Bridges

| Claim | Lean name | File | Status |
|---|---|---|---|
| `FiniteMDP` is a paper MDP; its morphisms | `FiniteMDP.toCMDP`, `FiniteMDP.Morphism.toHom`, `ofHom` | `Embedding.lean` | proved |
| `optimalValue` of `ValueIterationOptics` is optimal in the paper's sense | `optimalValue_isOptimalValue` | `Bridges/CompositionalRLValues.lean` | proved |
| `optimalValue M₁ ≤ optimalValue M₂ ∘ f`, equality for fiber-onto morphisms | `Morphism.optimalValue_le`, `optimalValue_eq` | same | proved |
| Related stationary policies have equal `FiniteMDP.value` | `Morphism.value_eq` | same | proved |
| Unhackability moves along a morphism, given related policies | `unhackable_of_related`, `Morphism.unhackable_pullback` | `Bridges/CompositionalRLRewardHacking.lean` | proved, with totality of the relation as a hypothesis |
| Totality of the policy relation for a given morphism | none | none | not stated |
| Functorial dynamical systems of Wang | none | none | not linked by us. `Bridges/FunctorialDynamicsMDP.lean` already views the policy chain of a finite MDP as a stochastic dynamical system. We state no link from morphisms of MDPs to maps of systems |

## Paper issues found

* **Proposition 24 is false as a pushout**, even for the disjoint obstacles that Example 1
  assumes. `not_pushout`. The printed proof of the pushout half is the single sentence "the
  reasoning for the pushout is analogous".
* **Definition 22** prints the reward as `R° = R|_{S°}`. The reward is defined on actions, so it
  should restrict to `A°`. The action set is printed correctly as `A \ (ψ⁻¹(O) ∪ B)`.
* **Theorem 25** needs the reading above.
