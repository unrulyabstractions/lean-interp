# Status: Lyapunov theory done categorically (Mattenet's thesis)

Source: Sébastien Mattenet, *Lyapunov theory done categorically*, PhD thesis, UCLouvain, 2026
(194 pages; copyrighted and unpublished, read from the author's PDF, never copied into the
repository). No `sorry`, no new axiom. Chapter numbers below are the thesis's.

**Scope.** Chapter 9 (path-complete Lyapunov functions) and Chapter 2 (finite sets) are
formalized. Chapter 4 (Lyapunov theory in cartesian categories) is not: it is the subject of
`LeanInterp/CategoricalLyapunov`, which formalizes the two papers it comes from. The bridge file
`LeanInterp/Bridges/LyapunovThesisCategorical.lean` connects Chapter 9 to that folder.

**Chapter 2 holds no Lyapunov theory.** Despite its title, Chapter 2 builds the skeleton of the
category of finite sets: products as `[M N]`, the strict monoidal structure, the cyclic monoid and
its actions. There are no stability statements to formalize in it. We formalized what it states, except the remark that an isomorphism `[N] ≅ [M]` forces `N = M`.

**Chapter 9 is half background.** Theorem 9.0.1 (PCLF, observer graph) and Theorem 9.0.2 (graph
morphisms and lifts) are cited from the literature (Philippe et al. 2019; Debauche et al. 2022;
Debauche 2024) without proof. The thesis's own contribution is the categorical reading: extremal
lifts as adjoints (9.1), the category of problems and the key lemma (9.2), and the corollaries
(9.3). We prove Theorems 9.0.1 and 9.0.2 in the generality stated below, and the categorical
statements in their order-theoretic form.

## Chapter 9

| Item | Lean name | File | Status |
|---|---|---|---|
| Labelled graph, paths, path-complete, complete, co-complete (p. 148) | `LGraph`, `LGraph.Path`, `PathComplete`, `Complete`, `CoComplete` | `PathComplete.lean` | defined |
| Lyapunov condition on every edge; along a path the candidate never increases (p. 148) | `RespectsEdges`, `RespectsEdges.path_le` | `PathComplete.lean` | proved |
| Complete or co-complete over a nonempty node set implies path-complete | `Complete.pathComplete`, `CoComplete.pathComplete` | `PathComplete.lean` | proved |
| **Thm 9.0.1, bullet 1**: complete graph, the minimum is a common Lyapunov function | `RespectsEdges.minFamily_le` | `Stability.lean` | proved |
| **Thm 9.0.1, bullet 2**: co-complete graph, the maximum is a common Lyapunov function | `RespectsEdges.maxFamily_le` | `Stability.lean` | proved |
| **Thm 9.0.1, bullet 3**: observer graph is complete, its maxima form a PCLF (finite nodes) | `LGraph.observer`, `observer_complete`, `RespectsEdges.observer` | `Observer.lean` | proved |
| A PCLF on a path-complete graph gives uniform stability under every switching word (not in the thesis) | `RespectsEdges.norm_run_le` | `Stability.lean` | proved |
| A contracting PCLF gives exponential decay `C/c * ρ^n` (not in the thesis) | `RespectsEdgesRate.path_le`, `RespectsEdgesRate.norm_run_le` | `Stability.lean` | proved |
| Sanity: two matrices on `ℝ²`, two nodes, `V₀ = |x₀|+2|x₁|`, `V₁ = 2|x₀|+|x₁|`; complete graph; neither `Vₐ` alone is common; adding the edge `0 —0→ 0` fails; `‖xₙ‖ ≤ 3 (3/4)ⁿ ‖x₀‖` | `exampleRespectsRate`, `exampleMin_le`, `example_not_common`, `example_not_common'`, `example_extra_edge_fails`, `example_norm_run_le` | `PathCompleteExample.lean` | sanity check |
| Graph morphisms, composition, preserve paths and path-completeness (Def. 9.1.1; Lemma 9.1.6 proof) | `GHom`, `GHom.comp`, `GHom.path`, `GHom.pathComplete` | `Conservativeness.lean` | proved |
| Problem, representation `[·]`, solution, conservativeness order (Defs. 9.1.2, 9.1.3, 9.2.3, 9.2.4) | `Problem`, `Problem.rep`, `Solvable`, `ConservativeLE`, `solvable_iff` | `Conservativeness.lean` | defined, proved |
| **Thm 9.0.2, bullet 1, easy direction**, for every class | `Solvable.of_ghom`, `ConservativeLE.of_ghom` | `Conservativeness.lean` | proved |
| **Thm 9.0.2, bullet 1, both directions**, for the class of ALL problems (the thesis states bullet 1 "for every system and template"; templates here may contain functions with negative values, and the thesis's Remark 9.3.8 asks for finite templates, which the free problem has) | `ghom_iff_conservativeLE_univ`, `freeProblem` | `Conservativeness.lean` | proved |
| Min-lift, inclusion morphism, functoriality (Cor. 9.1.7 proof) | `LGraph.minLift`, `GHom.singleton`, `GHom.minLift` | `MinLift.lean` | proved |
| A solution of `H` extends to the min-lift for a min-closed template (Ex. 9.2.7, 9.3.1) | `Solvable.minLift` | `MinLift.lean` | proved |
| **Thm 9.0.2, bullet 2**, for the class of problems with a min-closed template (arbitrary systems; the thesis's class is linear systems with a finite min-closed template; the free problem's template is finite but the class is not) | `ghom_minLift_iff_conservativeLE`, `freeMinProblem` | `MinLift.lean` | proved |
| Extremal lift as an adjunction (Def. 9.1.4); key lemma (Def. 9.2.6) | `ExtremalLift`, `KeyLemma` | `ExtremalLift.lean` | defined |
| **Thm 9.2.8**: a key lemma gives an extremal lift | `KeyLemma.extremalLift` | `ExtremalLift.lean` | proved |
| **Lemma 9.1.6**, first half: an extremal lift is a valid lift | `ExtremalLift.conservativeLE_lift`, `ExtremalLift.pathComplete_lift` | `ExtremalLift.lean` | proved |
| **Cor. 9.1.7**: min-lift (nonempty sets) is an extremal lift for the min-closed class of arbitrary systems, and the identity for the class of all problems (not for the thesis's linear classes) | `minLiftExtremal`, `identityExtremal` | `ExtremalLift.lean` | proved |
| Key lemma for the class of all problems (Ex. 9.2.7, identity case) | `freeKeyLemma` | `ExtremalLift.lean` | proved |
| **Counterexample**: the min-lift on the full powerset (empty set a node), as the thesis writes it, is not extremal: the loop graph maps into it, yet the bare graph solves a linear min-closed finite-template problem that the loop graph does not | `minLiftPowerset_not_extremal` | `MinLift.lean` | counterexample |
| **Cor. 9.3.4**: extremal lifts are idempotent and unique up to order-equivalence | `ExtremalLift.orderEquiv_lift_lift`, `ExtremalLift.orderEquiv_unique` | `ExtremalLift.lean` | proved |
| Bridge: a PCLF on a complete graph, or any path-complete graph on finitely many nodes, makes every mode categorically stable (Paper I, Prop. 2); instance on the two-matrix example | `modes_stable_of_complete`, `modes_stable_of_pathComplete`, `example_modes_stable` | `Bridges/LyapunovThesisCategorical.lean` | proved |

### Chapter 9, open

| Item | Why open |
|---|---|
| Theorem 9.0.2, bullets 2 to 4, for **linear** systems with a finite template (the thesis's classes) | Cited from Debauche 2024, Thm 8.5, 8.6. Our free problem has nonlinear dynamics (a minimum over coordinates). The linear construction (state dimension grows with the graph) is not formalized. `LinearMinLiftIffOpen` records bullet 2. |
| Lemma 9.1.6, converse half (a functorial valid lift with a morphism `G → L G` is extremal) | Not attempted. |
| Chapter 2: an isomorphism `[N] ≅ [M]` forces `N = M` | Not formalized. |
| Max-lift and sum-lift (Cor. 9.1.7 for them) | The max-lift is dual to the min-lift and was not written out. The sum-lift is an infinite graph (Remark 9.3.8). |
| Key lemma for the min-lift class as a universal arrow (Ex. 9.2.7) | We prove the adjunction property directly (`ghom_minLift_iff_conservativeLE`) and not the universal property of the min-closure problem. |
| Uniqueness of the factorization in the key lemma | `KeyLemma` asks for existence only. This is enough for Theorem 9.2.8 and is weaker as a hypothesis. |
| Lemma 9.2.9, `Ord` is a 2-functor; Lemma 9.2.10, Kleisli arrows; Example 9.3.1 as simulation relations; Cor. 9.3.5 to 9.3.7 (limits, colimits) | Category-theoretic bookkeeping about `Ord`, monads and Kleisli categories; not attempted. |
| Observer graph is a PCLF *and* the thesis's reading "multiple Lyapunov functions are equivalent to a single one in a bigger search space" | Only the stated bullets are formalized. |

## Chapter 2

| Item | Lean name | File | Status |
|---|---|---|---|
| Projections, pairing, product property for `[M N]` (Sec. 2.2) | `proj₁`, `proj₂`, `pair`, `proj₁_pair`, `proj₂_pair`, `pair_unique` | `FiniteSets.lean` | proved |
| `[1]` is terminal (Sec. 2.2) | `terminal_unique` | `FiniteSets.lean` | proved |
| Monic iff injective, epic iff surjective (Sec. 2.1) | `isMono_iff_injective`, `isEpi_iff_surjective` | `FiniteSets.lean` | proved |
| Tensor of arrows, its formula, interchange law, identity (Sec. 2.3) | `tensor`, `tensor_val`, `tensor_comp`, `tensor_id` | `FiniteSets.lean` | proved |
| Unit laws and associativity of the tensor (Sec. 2.3, on underlying numbers) | `tensor_unit_left`, `tensor_unit_right`, `tensor_assoc` | `FiniteSets.lean` | proved |
| Cyclic monoid: triangle and square diagrams (Sec. 2.4) | `cyclicOp`, `cyclicOp_pair`, `cyclicOp_unit`, `cyclicOp_assoc` | `FiniteSets.lean` | proved |
| Monoid action as a function `[M S] → [S]` (Sec. 2.5); four examples of Example 2.5.1, the fourth for every `S` | `IsAction`, `action_example_one`, `action_example_two`, `action_example_three`, `action_example_four` | `FiniteSets.lean` | proved |

### Chapter 2, remarks

- The strict monoidal structure is proved as its component equations (functoriality, unit,
  associativity), not as a Mathlib `MonoidalCategory` instance. The equality `[(M N) O] = [M (N O)]`
  holds only up to a cast, so associativity is stated on underlying numbers.
- Example 2.5.1 gives the first three actions with concrete `M` and `S`; we prove them by
  `decide`. The fourth is proved for all `S`.

## Chapter 4

Not formalized here. Lyapunov morphisms and the setting for stability are in
`LeanInterp/CategoricalLyapunov` (Ames, Moeller, Tabuada; Ames, Mattenet, Moeller). The bridge
`LeanInterp/Bridges/LyapunovThesisCategorical.lean` uses its discrete-time theorem.

## Where the thesis departs from the papers or is imprecise

- **Chapter 9, min-lift nodes.** The thesis takes the powerset of the nodes, which includes the
  empty set. Read literally, Corollary 9.1.7 is false: `minLiftPowerset_not_extremal` shows that
  the loop graph maps to the powerset min-lift of the bare graph (send the node to `∅`), while the
  bare graph solves `x ↦ 2x` with template `{|x|}` (linear, finite, min-closed) and the loop graph
  does not. We use nonempty sets, for which our theorems hold. The thesis most likely means the
  nonempty subsets, so this is a precision error in the text, not in the cited results.
- **Chapter 9, arrow definition of `Prob_P` (Def. 9.2.1).** It reads "if for all `x ∈ X₁` we have
  `V₁(x) ≥ V₂(f_i x)`, then for all `x ∈ X₂` we have `g(V₁)(x) ≥ g(V₂)(f_i x)`", which mixes two
  systems without saying which dynamics acts on which. We do not formalize `Prob_P` as a category.
  A problem morphism here is a graph morphism between representations, which is what the
  representation functor sends arrows to.
- **Chapter 9, the class of problems.** The thesis states bullet 1 of Theorem 9.0.2 for every
  system and template, and bullets 2 to 4 for linear systems with finite templates closed under
  the operation. We prove bullet 1 for all problems (close to the thesis statement) and bullet 2
  for arbitrary systems with a min-closed template. Bullet 2 for arbitrary systems and bullet 2
  for linear systems are different statements, and the linear one is open.
- **Chapter 9, which graph is more conservative.** The thesis writes `G ≤_P H` when every solution
  of `G` gives a solution of `H`, and calls the order category's arrow `G → H` the relation
  `G ≥_P H`. The two statements agree with our `ConservativeLE` once read carefully: a morphism
  `G → H` gives `H ≤_P G` (`ConservativeLE.of_ghom`). The surrounding prose, "H is more
  conservative than G", is correct.
- **Relation to the categorical papers.** The papers define stability and Lyapunov morphisms in a
  setting for stability, for one flow. Chapter 9 never uses that setting: a PCLF is a family of
  functions on a switched system, with the Lyapunov condition on edges. The bridge shows the
  common Lyapunov function it yields gives categorical stability of each mode. The thesis's
  categorical treatment of switching systems (Chapter 4, time as a monoid action, and Example 8.1.4) is not formalized.

## Shared code and bridges

`Bridges/LyapunovThesisCategorical.lean` imports `LeanInterp/CategoricalLyapunov`
(`TypeSetting.DiscreteStable`, `discreteStable_iff_exists_lyapunov`). No definition of the
categorical core is duplicated.
