# Status: Méloux et al., Is Mechanistic Interpretability Identifiable? (arXiv:2502.20914)

This folder formalizes *Everything, Everywhere, All at Once: Is Mechanistic Interpretability
Identifiable?* (Méloux, Maniu, Portet and Peyrard, ICLR 2025, arXiv:2502.20914 v1) in Lean 4 with
Mathlib. Every file builds with no placeholder proofs, no added axioms and no warnings.

## How to read this formalization

The paper defines a computational abstraction as a circuit and a mapping, and it asks whether the
two strategies that search for one (where-then-what and what-then-where) find a unique answer.
It answers no, with counterexamples on a small MLP trained on XOR. The trained weights are not in
the paper, so we build an XOR network by hand (`xorNet`) and prove each of the paper's four
non-identifiability claims on it.

Read the files in this order.
* `Circuit.lean`: computational graphs, circuits (Def. 1), circuit error (Def. 4).
* `MLP.lean`: MLPs, running a network with forced values or with only a circuit's edges.
* `Mapping.lean`: mappings (Def. 2), gate algorithms, consistency (Def. 3) on data and as printed.
* `Interchange.lean`: value reading, interventions, interchange interventions (Def. 5), IIA
  (Def. 6), perfect mappings.
* `Strategies.lean`: identifiability (Sec. 2.4) and the two strategies (Sec. 2.3).
* `Perceptron.lean`: XOR needs a hidden layer (Sec. 3).
* `XorNetwork.lean`: the hand-built XOR network and its forward pass.
* `XorCircuits.lean`: question (i), two perfect circuits.
* `XorInterpretations.lean`: question (ii), two consistent interpretations of one circuit.
* `XorAlignments.lean`: questions (iii) and (iv), Formulas 1 and 2 of Table 2 with perfect IIA.
* `LiteralConsistency.lean`: Def. 3 as printed admits almost no interpretation.
* `Composition.lean`: the circuit-count argument of Sec. 4.3.

All names below are in the namespace `Identifiability`.

## Map from the paper

| Paper | Lean name | File | Status |
|---|---|---|---|
| Def. 1 (circuit): a subgraph with a path from some input to some output | `CompGraph`, `Circuit` | `Circuit.lean` | defined |
| Def. 4 (circuit error) | `circuitError` | `Circuit.lean` | defined |
| Circuit error `0` iff the circuit agrees with the model on every input | `circuitError_eq_zero_iff` | `Circuit.lean` | proved, for a nonempty input set |
| MLP, its computational graph, running a circuit as a standalone network (Sec. 3, circuit search) | `MLP`, `MLP.graph`, `MLP.state`, `MLP.circuitState` | `MLP.lean` | defined |
| Def. 2 (mapping): one surjective `τ_j : ℝ^{\|V_j\|} → Val(A_j)` per variable | `Mapping` | `Mapping.lean` | defined |
| Disjointness assumption of IIA (Sec. 2.3) | `Mapping.IsDisjoint` | `Mapping.lean` | defined |
| Def. 3 (consistent mapping) as printed, on all of `ℝ^{\|V_{PA_j}\|}` | `ConsistentEverywhere` | `Mapping.lean` | defined |
| Def. 3 on the data, as the interpretation search checks it (Sec. 3) | `ConsistentOn` | `Mapping.lean` | defined |
| The printed form implies the form on data | `ConsistentEverywhere.consistentOn` | `Mapping.lean` | proved |
| Value relabeling preserves consistency (the convention of Sec. 3) | `ConsistentOn.relabel` | `Mapping.lean` | proved |
| App. A notation: value reading, intervention | `System`, `System.read`, `System.patch` | `Interchange.lean` | defined |
| Def. 5 (interchange intervention) | `System.interchange` | `Interchange.lean` | defined, with the reading in Finding 1 |
| Def. 6 (IIA) | `iia`, `iiaOf` | `Interchange.lean` | defined |
| Sec. 2.3: IIA `1` means every interchange has the same effect | `iia_eq_one_iff`, `isPerfectMapping_iff` | `Interchange.lean` | proved |
| Perfect mapping (Sec. 3) | `IsPerfectMapping` | `Interchange.lean` | defined |
| Sec. 2.4 (identifiability): a unique valid explanation | `Identifiable`, `not_identifiable_iff` | `Strategies.lean` | defined |
| Sec. 2.3 (where-then-what, what-then-where) | `WhereThenWhat`, `WhatThenWhere`, `MLP.IsPerfectCircuit`, `MLP.IsInterpretation` | `Strategies.lean` | defined |
| Sec. 3: "an MLP requires at least two layers to compute XOR" | `not_xor_of_monotone`, `MLP.not_xor_of_depth_one` | `Perceptron.lean` | proved, for a monotone activation; hypotheses hold in `orNet_hypotheses` |
| An MLP computing XOR (stands in for the trained network of Fig. 2) | `xorNet`, `xorNet_predict` | `XorNetwork.lean` | proved |
| Question (i): the circuit is not unique | `circuit_not_identifiable` (`fullCircuit_isPerfect`, `cutCircuit_isPerfect`) | `XorCircuits.lean` | proved on `xorNet` |
| Question (ii): the interpretation of one circuit is not unique (Table 1: OR versus a projection at one neuron) | `interpretation_not_identifiable` (`orInterpretation`, `projInterpretation`) | `XorInterpretations.lean` | proved on `xorNet` |
| Where-then-what is not identifiable | `whereThenWhat_not_identifiable` | `XorInterpretations.lean` | proved on `xorNet` |
| Table 2, Formulas 1 and 2 | `formula1`, `formula2` | `XorAlignments.lean` | defined |
| Perfect mappings for Formula 1 (two locations) and Formula 2 | `formula1_perfect_upper`, `formula1_perfect_lower`, `formula2_perfect_upper` | `XorAlignments.lean` | proved on `xorNet`; disjoint (`perfect_mappings_isDisjoint`). Formula 2 is Formula 1 with `P`, `Q` swapped and every gate negated, on the same two neurons: a relabeling, as in the paper's Table 2 |
| Question (iii): the algorithm is not unique | `algorithm_not_identifiable` | `XorAlignments.lean` | proved on `xorNet` |
| Question (iv): the location of an algorithm is not unique | `location_not_identifiable` | `XorAlignments.lean` | proved on `xorNet` |
| What-then-where is not identifiable | `whatThenWhere_not_identifiable` | `XorAlignments.lean` | proved on `xorNet` |
| Sec. 4.3: valid circuits of the second half extend to valid circuits of the whole network | `glue_valid`, `encard_valid_le` | `Composition.lean` | proved, assuming an exact first-half circuit and an injective gluing; hypotheses hold in `encard_valid_le_example` |

## Out of scope

The paper's experiments train networks and count what a search finds. We do not formalize them.
* Sec. 4.1, 4.1.1, 4.1.2 (counts against architecture size and number of tasks), Sec. 4.2
  (training dynamics), App. D, Figs. 3 and 5 to 9, Tables 3 and 4.
* The counts of Sec. 3 and Fig. 2: 85 perfect circuits, 535.8 interpretations per circuit, 159
  perfect minimal mappings, 45,543 abstractions; the 59 circuits and 114,230 interpretations of
  App. B.1; the 24 rows of Table 1 and the mappings of Formulas 39 and 40 in Table 2. They depend
  on trained weights that the paper does not print.
* The 56 XOR formulas of depth 3 (Sec. 3, App. B.2). The count depends on conventions for
  commutativity and negation that the paper does not pin down.
* The MNIST network of Sec. 4.3 and its 3,209 circuits. We prove the counting argument, not the
  count.
* Sec. 5 (discussion) makes no formal claims.

## Findings

These are places where the paper's statement needed a reading, a change or an extra hypothesis.

1. **Def. 5 reads the network at a high-level variable.** The high-level interchange is printed
   `(A_{A_k ← N[source, A_k]})[base, A_out]` and named `II_high(N, …)`. We read `A[source, A_k]`
   and `II_high(A, …)`, following Geiger et al. (2022b). Def. 5 also types the inputs as
   `ℝ^{|V_j|}` where it means network inputs. Def. 6 sums over high-level inputs and feeds them to
   the network, which needs an encoding (`embed`, here `bitInput`). The printed term also admits
   a second reading, `τ_k(N[e(source), V_k])`: the network's value of `V_k`, read through `τ_k`.
   We do not formalize that reading.
2. **IIA never reads the maps `τ_k` of intermediate variables.** It uses only the group `V_k` and
   the read-out of the output (`iiaOf_eq_of_group_eq`). A perfect mapping can read its variable
   wrongly on the data: `formula1_misread` reads `P = 0` where Formula 1 has `P = 1`, with IIA `1`.
   This finding depends on the reading of Finding 1. Under the second reading, IIA reads `τ_k`
   and the mapping of `formula1_misread` is not perfect: on base and source `(0, 0)` the algorithm
   outputs `1` and the network `0` (a hand computation, not in Lean). Questions (iii) and (iv)
   do not depend on the reading, since our perfect mappings read every variable correctly on the
   data, but we prove them only under our reading.
3. **Def. 3 as printed admits almost no interpretation.** If a neuron has two parents with nonzero
   weights and the square commutes on all of `ℝ^{|V_{PA_j}|}`, then the neuron's read-out is
   constant (`literal_consistency_forces_constant`, via `const_of_finite_translates`). This is
   `τ(σ(z + c))` constant in `z`, so it contradicts the surjectivity of Def. 2 only when the
   activation `σ` reaches enough values: at the linear output neuron of `xorNet` it does. At a
   ReLU neuron it need not: `relu(h₁ + h₂)` read by `τ(r) = (0 ≤ r)` with a constant gate
   satisfies the printed square for every `h`, and `τ` is surjective (`-1 ↦ false`). The
   theorem also assumes each parent is read by its own map; parents read jointly as one group
   escape it. So no mapping of the XOR network's full circuit with
   single-neuron groups is consistent in the printed sense (`xorNet_not_consistentEverywhere`),
   when the arrow `NN` computes the output as `g' - 2 k'`. Two interpretations are consistent on
   the data (`orInterpretation_not_consistentEverywhere`). With one nonzero weight the printed form
   can hold (`literal_consistency_one_weight`). The paper's search checks the square on the data
   only, so we use `ConsistentOn` for questions (i) and (ii). This finding needs the total
   read-out maps of Def. 2. Under the partial maps that Fig. 1 describes, a read-out may leave
   activations unassigned, and the square can commute: reading the parents only near `0` and `1`
   and reading `y` as `1` exactly on `[0.7, 1.3]` matches `g' ∧ ¬k'` wherever both sides are
   defined. This example is a hand computation and is not in the library.
4. **Fig. 1 describes a partial mapping, Def. 2 a total one.** Feature `F1` "only maps specific
   intervals, leaving some activations unassigned", while Def. 2 gives a total `τ_j`. We follow
   Def. 2.
5. **"Minimal" is stated as maximality.** Sec. 3 calls a perfect mapping minimal when "there is no
   other mapping with larger images (set inclusion-wise)". We do not formalize minimality; the
   perfect mappings we use put each variable on a single neuron.
6. **Sec. 4.3 needs an exact first-half circuit.** Gluing works when the first-half circuit
   reproduces the first half's activations exactly. Matching its rounded outputs is not enough
   (`glue_needs_exact`). The whole first half is always an exact circuit of itself, so the case
   "the first half has no valid circuit" does not arise under Def. 1. Conversely, a valid circuit
   of the whole network need not restrict to an exact circuit of the first half
   (`cutCircuit_first_half_not_exact`), so the bound counts only some of the valid circuits.
7. **The hand-built network is not the trained one.** Our questions (i) to (iv) are proved on
   `xorNet`, with widths `(2, 2, 2, 1)`. The paper's network has hidden layers of width 3 and
   trained weights. The claims are existential, so one network suffices to refute
   identifiability.

## Open

Nothing stated in this folder is open.

## Shared code and bridges

* Geiger et al. (`LeanInterp/Bridges/IdentifiabilityGeiger.lean`, rows in
  `LeanInterp/Bridges/STATUS.md`): a Geiger model with input interventions is a `System`. A
  constructive abstraction has IIA `1` for every variable (`iia_eq_one_of_constructive`). The
  converse fails (`Toy.iia_one_not_constructive`): IIA never sees a hidden value that no input
  produces.
