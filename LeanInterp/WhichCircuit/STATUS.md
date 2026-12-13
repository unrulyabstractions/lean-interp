# Status: "Which Circuit is it?" (LessWrong sequence and its toy study)

This folder formalizes the faithfulness scores of the LessWrong sequence *Which Circuit is it?*
(four posts: "Intro: Non-Identifiability of Explanations", "How Far Can Observation Take Us?",
"Poking and Editing the Circuits", "Comparing Across Possible Worlds";
https://www.lesswrong.com/s/yGg3GBRJboxTiNxjH) as the study's code computes them
(`identifiability-toy-study`: `src/analysis/faithfulness.py`, `scoring.py`, `counterfactual.py`,
`interventional.py`, `observational.py`, `src/circuit/circuit.py`, `src/model/mlp.py`). Every
file builds with no placeholder proofs, no added axioms and no warnings. The definitions are
abstract: a model is anything whose hidden neurons can be patched, and the concrete networks are
small ReLU networks built here.

## How to read this formalization

Read the files in this order.
* `Scores.lean`: bits, recovery and disruption, patchable models, the four per-pair scores, the
  reported means with the code's empty-patch convention, canonical pairs.
* `Symmetry.lean`: finding A, the matrix carries two numbers.
* `Granularity.lean`: finding G, every mean is `k / n`; eighths on a two-two split.
* `OneHidden.lean`: finding B, one hidden layer makes all four means equal.
* `TwoHidden.lean`: finding B, a two-hidden-layer witness where they differ.
* `Agreement.lean`: finding D, fidelity to the generator bounds rankings.
* `Net.lean`: one-hidden-layer networks, edge masks, subcircuits, the three families of scores.
* `XorNet.lean`: a ReLU network computing XOR and two edge variants of one node mask.
* `EdgeVariants.lean`: finding C, edge variants share counterfactual scores by construction.
* `XorGranularity.lean`: finding G on the XOR network.
* `Interventional.lean`: finding F, interventional faithfulness as a commuting square.
* `Domain.lean`: finding E, every finite domain has a larger one.

All names below are in the namespace `WhichCircuit`.

## Map from the sequence and the code

| Source | Lean name | File | Status |
|---|---|---|---|
| `logits_to_binary` (decision boundary `0`) | `outBit`, `bitVal` | `Scores.lean` | defined |
| `compute_recovery`, `compute_disruption` (gap below `1e-10` gives `0`) | `recovery`, `disruption` | `Scores.lean` | defined |
| A full-model run with neurons set to another input's activations | `PatchModel` | `Scores.lean` | defined |
| Post 4, the `2 × 2` matrix: sufficiency, necessity, completeness, independence | `sufficiency`, `necessity`, `completeness`, `independence` | `Scores.lean` | defined, per pair, as in `faithfulness.py` |
| `_mean_score` with empty effects when the patch list is empty | `meanScore`, `CfMatrix`, `cfMatrix` | `Scores.lean` | defined |
| `create_canonical_counterfactual_pairs` | `canonicalPairs`, `canonicalPairs_swapClosed` | `Scores.lean` | defined; swap-closed proved |
| Finding A, per pair: necessity`(c,k)` = sufficiency`(k,c)`, completeness`(c,k)` = independence`(k,c)` | `necessity_eq_sufficiency_swap`, `completeness_eq_independence_swap`, `recovery_eq_disruption_swap` | `Symmetry.lean` | proved for every patchable model, even on raw reals |
| Finding A, means: on swap-closed pairs mean necessity = mean sufficiency, mean independence = mean completeness | `cfMatrix_nec_eq_suff`, `cfMatrix_indep_eq_compl`, `cfMatrix_canonical_nec_eq_suff`, `cfMatrix_canonical_indep_eq_compl` | `Symmetry.lean` | proved for every model and node mask |
| Finding B, one hidden layer, per pair: sufficiency = independence, necessity = completeness | `sufficiency_eq_independence_compl`, `necessity_eq_completeness_compl` | `OneHidden.lean` | proved |
| Finding B, one hidden layer: all four means equal | `cfMatrix_oneHidden_all_eq` | `OneHidden.lean` | proved, when the node mask and its complement are both nonempty (see Findings) |
| The full node mask under the empty-patch convention | `cfMatrix_oneHidden_univ` | `OneHidden.lean` | proved: sufficiency `1`, completeness and independence `0` |
| Finding B, two hidden layers: the means can differ | `TwoHiddenModel`, `leakNet`, `leakMask`, `leakNet_cfMatrix`, `twoHidden_suff_ne_indep` | `TwoHidden.lean` | proved: matrix `(1, 1, 0, 0)` |
| Finding C: counterfactual scores depend on a subcircuit only through its node mask | `Subcircuit.cfScores`, `Subcircuit.cfScores_eq_of_nodes_eq` | `Net.lean`, `EdgeVariants.lean` | proved (definitional) |
| Finding C witness: a perfect and an imperfect edge variant, both with matrix `(1, 1, 1, 1)` | `allVariant_perfect`, `cutVariant_not_perfect`, `edgeVariants_cfScores`, `cfMatrix_eq_ones_of_outWeight` | `EdgeVariants.lean` | proved |
| Finding C: observational and interventional scores separate the variants (`1` versus `3/4`) | `edgeVariants_observational`, `edgeVariants_inCircuit`, `edgeVariants_outCircuit` | `EdgeVariants.lean` | proved; in-circuit for adding any value in `(−1/2, 1/2]` to neuron `h₀` |
| Valid edge masks of `enumerate_edge_configs`; zero-ablation (`separate_subcircuit`) | `EdgeMask.IsValidFor`, `OneHiddenNet.mask`, `allEdges_valid`, `cutEdges_valid` | `Net.lean`, `XorNet.lean` | defined; both witness masks valid |
| Observational score (bit match rate) and interventional scores ("add" patches) | `observationalScore`, `inCircuitScore`, `outCircuitScore`, `OneHiddenNet.intervene` | `Net.lean` | defined |
| Finding D, post 2 open question: `\|agree(S,f) − agree(S,g)\| ≤ disagree(f,g)` | `agreement`, `disagreement`, `abs_agreement_sub_le` | `Agreement.lean` | proved for any nonnegative finite weighting |
| Finding D: rankings by model and generator agree once the gap exceeds `2 · disagree(f,g)` | `agreement_lt_of_gap`, `ranking_iff_of_gap`, `agreement_gap_sanity` | `Agreement.lean` | proved; hypotheses hold in `agreement_gap_sanity` |
| Finding D: rankings can flip when the model is far from the generator | `ranking_flip` | `Agreement.lean` | proved (XOR generator, OR model) |
| Finding E, post 2 "there's always a larger one" | `exists_subcircuits_agree_on_differ_off` | `Domain.lean` | proved for every finite `D ⊂ ℝ^ι`, `ι` nonempty: two valid subcircuits of one ReLU network match the full network on `D` and differ in bit at a point outside `D`. Weak form: the network is built after `D` and its neurons are dead on `D`, so every logit there is `0`. It says nothing about the circuit of a fixed network with live neurons |
| Finding F, post 3: interventional faithfulness as a commuting square | `CommutesOn`, `inCircuitScore_eq_one_iff`, `agreement_eq_one_iff` | `Interventional.lean` | defined; in-circuit score `1` iff the square commutes under the canonical map |
| Finding F: a valid subcircuit ignores out-of-circuit neurons | `OneHiddenNet.mask_intervene_of_not_mem`, `outCircuitScore_eq_inCircuitScore` | `Net.lean`, `Interventional.lean` | proved |
| Finding F: out-of-circuit test passes iff the full model is invariant | `outCircuitScore_eq_one_iff_invariant`, `outCircuit_sanity` | `Interventional.lean` | proved, for a subcircuit that matches the full model on `D` (added hypothesis); hypotheses hold in `outCircuit_sanity` |
| Finding G: every mean is `k / n`; `2 · a · b` canonical pairs; eighths for a two-two split | `meanScore_eq_nat_div`, `card_canonicalPairs`, `cfMatrix_eighths`, `cf_scores_zero_one` | `Granularity.lean` | proved |
| Finding G on XOR: eight pairs, every mean of every node mask a multiple of `1/8` | `xorNet_card_canonicalPairs`, `xorNet_cfMatrix_eighths` | `XorGranularity.lean` | proved |

## Findings about the sequence and the code

1. **The counterfactual matrix carries two numbers.** Necessity and sufficiency are the same
   experiment on swapped pairs, and so are completeness and independence. On the canonical pairs
   the two columns of each side agree for every model and every node mask. This explains the
   replication table, where sufficiency equals necessity and completeness equals independence on
   every pattern.
2. **With one hidden layer all four means coincide** for every node mask the study scores.
   `enumerate_node_patterns` keeps at least one neuron per hidden layer and skips the full node
   mask, so both sides are nonempty. Outside that range the empty-patch convention matters: the
   code reports `0` for a side with no neurons, and the full node mask would score sufficiency `1`
   and independence `0` (`cfMatrix_oneHidden_univ`). With two hidden layers the left and right
   columns can differ (`leakNet_cfMatrix`).
3. **"All edge variants score the same" holds by construction.** The counterfactual scores patch
   the full model on the node mask. In `gate_analysis.py` the edge variants even share the node
   pattern's `CircuitStructure`. An edge variant that is wrong on a canonical input gets the same
   perfect matrix as the correct one (`edgeVariants_cfScores`). The observational and
   interventional scores run the subcircuit and do separate edge variants. The observation is
   therefore no evidence about activation-space methods in general: it reflects that the
   counterfactual scores never look at edges.
4. **Interventions add twice (read in the code, not executed).** `MLP.forward` applies a neuron
   patch for hidden layer `L` at the end of step `L − 1` and again at the start of step `L`. For
   "set" patches this is harmless. For the "add" patches of `interventional.py` the sampled value
   `v` is added as `2v`, in both the full model and the subcircuit. The in-circuit separation
   theorem covers every added value in `(−1/2, 1/2]`, which contains both readings of the
   in-distribution range except one endpoint. We could not run the code (no `torch` on this
   machine), so this point is UNVERIFIED by execution.

## Hypotheses added

* `cfMatrix_oneHidden_all_eq` asks that the node mask and its complement are nonempty. The
  complement condition is necessary under the code's convention (finding 2). The node-mask
  condition is not (an empty mask makes all four means `0`), but every mask the study scores
  meets both.
* `outCircuitScore_eq_one_iff_invariant` asks that the subcircuit matches the full model on `D`.
  Without it the test compares the intervened full model with a different function.
* `cfMatrix_eighths` asks for two canonical inputs of each bit; XOR meets it
  (`xorNet_bitClass_card`).

## Not formalized

* The random sampling of observational perturbations and intervention values. Scores are defined
  for one finite input set and one intervention value; the code averages them.
* Logit-similarity and "best" similarity variants of the scores; only bit scores are formalized.
* Parameter-space decomposition (the replication's VPD follow-up).

## Shared code and bridges

* The sibling folder `LeanInterp/BooleanCircuits/` proves exact identifiability results on the
  same networks read on the four corners. `Bridges/WhichCircuitBoolean.lean` connects them:
  `OneHiddenNet.mask` commutes with the translation to `OneLayerNet.restrict`, the output bits agree
  on every input, and observational score `1` on the canonical inputs is Boolean perfection for
  the gate of the full network. Transported corollaries: a subcircuit with score `1` keeps at least
  `w*(g)` output edges, and in a two-neuron XOR network only the full edge mask scores `1`.
* `Bridges/WhichCircuitCausal.lean`, `WhichCircuitCausalIIA.lean` and
  `WhichCircuitCausalIdentifiability.lean` connect the scores to Geiger et al. and Méloux et al.
  A one-hidden-layer model is a recursive Geiger causal model, and `PatchModel`'s "set" patches are
  Geiger's interchange interventions (`toPatchModel_eq_causal`). Mean sufficiency equals the IIA
  for the input-copy abstraction: the node mask is aligned with the middle variable of
  "output = g(input)", and that variable copies the input (`meanSufficiency_eq_iiaOn`). The
  identity holds term by term by this choice of abstraction, so it restates sufficiency. It is not
  evidence that the mask computes an intermediate variable of an algorithm. Mean sufficiency is
  `1` exactly when the pairs are nonempty and every aligned interchange agrees at the output
  (`sufficiency_eq_one_iff_agreesOnInterchanges`). The observational score is `1` minus Méloux's
  circuit error; finding E and the edge variants of finding C give criteria that are not
  identifiable in Méloux's sense (`zeroErrorOn_not_identifiable`,
  `xorNet_cfCriterion_not_identifiable`). The finding E witness has dead neurons on the domain, so
  it does not answer Méloux's question (i) for any given network.
* `Bridges/WhichCircuitCausalTwoHidden.lean` and `WhichCircuitCausalTwoHiddenIIA.lean` do the same
  for `TwoHiddenModel`. The causal model has one variable per neuron of each layer. Patching a node
  mask that spans both layers is Geiger's interchange intervention
  (`TwoHidden.toPatchModel_eq_causal`), and mean sufficiency is the IIA for the input-copy
  abstraction, with the mask's neurons in both layers aligned to the middle variable
  (`TwoHidden.meanSufficiency_eq_iiaOn`). On `leakNet` that IIA is `1` while independence is `0`
  (`TwoHidden.leakNet_iia`).
