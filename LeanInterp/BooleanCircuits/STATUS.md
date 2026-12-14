# Status: identifiability of subcircuits in the smallest Boolean MLPs

This folder answers a question from the LessWrong sequence "Which Circuit is it?": can we find
exact conditions for when a subcircuit of a tiny Boolean MLP is identifiable? The setting follows
the sequence's toy study (`identifiability-toy-study`, read only). Every file builds with no
placeholder proofs, no added axioms and no warnings.

## Setting

* Inputs are pairs of bits. A gate maps inputs to a bit (sixteen gates).
* One hidden layer: `L_M(x) = c + ∑_{i ∈ M} uᵢ σ(aᵢ · x + bᵢ)`. Two hidden layers:
  `L(x) = c + ∑_{k ∈ M₂} uₖ σ(dₖ + ∑_{i ∈ M₁} Vₖᵢ σ(aᵢ · x + bᵢ))`.
* The output bit is `1` exactly when the logit is positive. This is the toy study's
  `logits_to_binary` (`src/math/similarity.py`: `(y > 0)`). A logit equal to `0` gives `0`.
* A node mask removes a neuron with all its edges and keeps every bias, as in
  `separate_subcircuit` (`src/model/mlp.py`). This is **zero ablation**: a removed neuron's output
  is replaced by `0`. Mean and resample ablation are other choices that we do not study. An edge
  mask zeroes single weights and keeps biases.
* A mask is **perfect** for `g` when its output bit equals `g` on all four inputs. Perfection has
  no margin: a logit of `0` counts as bit `0`, so measure-zero correctness passes
  (`zeroLogitNet`). **Strict perfection** with margin `δ > 0` (`OneLayerNet.StrictPerfect`,
  `TwoLayerNet.StrictPerfect`) requires logit at least `δ` where `g = 1` and at most `-δ` where
  `g = 0`.
* **Node identifiable**: exactly one perfect node mask (`OneLayerNet.NodeIdentifiable`). When the
  full network is perfect, this says that the whole network is the only perfect mask under zero
  ablation (`nodeIdentifiable_iff_of_perfect_univ`), which is the opposite of a sparse circuit;
  inert or duplicated neurons break it. **Unique minimal perfect mask up to logit equivalence**
  (`OneLayerNet.UniqueMinimalPerfectUpToEquiv`) is an extensional output-logit notion: it forgives
  neuron copies (`dupNet_uniqueMinimalPerfectUpToEquiv`), yet it also equates two completely
  disjoint XOR mechanisms (`disjointDualXorNet`). For mechanistic uniqueness of a subcircuit up to
  duplicate or positively rescaled neuron copies, we introduce **contribution equivalence**
  (`OneLayerNet.ContributionEquiv`, `OneLayerNet.UniqueMinimalPerfectUpToContrib`) and **scaled
  contribution equivalence** (`OneLayerNet.ScaledContributionEquiv`,
  `OneLayerNet.UniqueMinimalPerfectUpToScaledContrib`), which separate `dupNet`, `rescaledDupNet`,
  and `disjointDualXorNet`.
* Lower bounds assume only `Monotone σ` (nondecreasing). The toy study trains with tanh and leaky
  ReLU, both monotone. Existence results use the ReLU (`Identifiability.relu`) or the Heaviside
  step (`heaviside`), and for the toy architecture also `Real.tanh`.

All names below are in the namespace `BooleanCircuits`.

## Map from the targets

| Target | Lean name | File | Status |
|---|---|---|---|
| 1. Orthant criterion | `OneLayerNet.perfect_iff_inOrthant` | `Basic.lean` | proved, with a correction: the orthant is half open (`L > 0` where `g = 1`, `L ≤ 0` where `g = 0`), because the threshold is strict |
| 1. The open orthant is too small | `zeroLogitNet_perfect`, `zeroLogitNet_not_inOpenOrthant` | `Basic.lean` | proved: a perfect XOR net with logit `0` on `(0, 0)` |
| 1. Strict perfection with margin `δ > 0` (one layer) | `OneLayerNet.StrictPerfect`, `OneLayerNet.StrictPerfect.perfect`, `OneLayerNet.exists_strictPerfect_iff`, `zeroLogitNet_not_strictPerfect`, `xorReluNet_strictPerfect`, `oneLayer_witnesses_strictPerfect`, `rescaledDupNet_strictPerfect` | `ToyStrict.lean`, `Coherence.lean` | proved: a margin exists iff the logit vector lies in the open orthant; `zeroLogitNet` and `cohDupNet` fail, while `xorReluNet`, `dupNet`, `signNet`, `stepNet`, `cancelNet`, `cohDupStrictNet`, `disjointDualXorNet`, and `rescaledDupNet` pass with explicit margins |
| 1. Extensional logit equivalence vs. mechanistic contribution equivalence | `OneLayerNet.LogitEquivalent`, `OneLayerNet.UniqueMinimalPerfectUpToEquiv`, `OneLayerNet.ContributionEquiv`, `OneLayerNet.ScaledContributionEquiv`, `OneLayerNet.UniqueMinimalPerfectUpToContrib`, `OneLayerNet.UniqueMinimalPerfectUpToScaledContrib`, `dupNet_uniqueMinimalPerfectUpToContrib`, `disjointDualXorNet_uniqueMinimalPerfectUpToEquiv`, `disjointDualXorNet_not_uniqueMinimalPerfectUpToScaledContrib`, `rescaledDupNet_separates_scaledContrib_and_logitEquiv` | `Basic.lean`, `WidthThree.lean` | proved: `LogitEquivalent` is extensional output-logit equality and equates disjoint XOR mechanisms in `disjointDualXorNet`; `ContributionEquiv` and `ScaledContributionEquiv` (independent per-neuron `c_i > 0`, applied only to `MinimalPerfect` masks since per-neuron scaling does not preserve `Perfect` on arbitrary masks) separate duplicated, rescaled, and disjoint subcircuits |
| 2. Threshold gates are exactly the non-XOR-like gates | `isThresholdGate_iff`, `not_xorLike_of_readout` | `Threshold.lean` | proved; the lower half reuses `Identifiability.not_xor_of_monotone` |
| 2. Lower bounds for every monotone `σ` and every mask | `OneLayerNet.not_perfect_of_card_le_one`, `OneLayerNet.not_perfect_of_card_lt_widthBound`, `widthBound_mem_lowerBounds` | `MinimalWidth.lean` | proved |
| 2. Minimal widths `0, 1, 2` (ReLU and Heaviside) | `widthBound`, `isLeast_perfectWidths_relu`, `isLeast_perfectWidths_heaviside` | `MinimalWidth.lean` | proved |
| 3. Minimal width implies node identifiability | `OneLayerNet.nodeIdentifiable_of_width_eq` | `MinimalWidth.lean` | proved (also the unique minimal perfect mask); hypotheses hold in `xorReluNet_hypotheses` |
| 3. Corollary: every perfect `2 → 2 → 1` XOR net | `OneLayerNet.nodeIdentifiable_of_xorLike_width_two` | `MinimalWidth.lean` | proved |
| 4. Flip lemma (node masks) | `OneLayerNet.flip_lemma` | `Flip.lean` | proved; general form for any gate: `OneLayerNet.exists_pos_of_rise`, `OneLayerNet.exists_neg_of_fall` |
| 4. Flip lemma (edge masks) | `OneLayerNet.edge_flip_lemma` | `Flip.lean` | proved |
| 4. Unique perfect edge mask at width 2 | `OneLayerNet.edgePerfect_eq_full_of_width_two` | `Flip.lean` | proved; hypotheses hold in `xorReluNet_edgePerfect_full` |
| 4. Opposite effective signs at width 2 | `OneLayerNet.opposite_signs_of_width_two` | `Flip.lean` | proved; the same neuron need not have one sign on both inputs (`zeroLogitNet_mixed_signs`) |
| 4. Cut neurons add a constant | `OneLayerNet.contribution_restrict_of_cut`, `biasMask_minimalEdgePerfect` | `EdgeConstant.lean` | proved: a neuron with every input edge cut can be needed in a minimal perfect edge mask. The toy study's `enumerate_edge_configs` never generates such a mask: it requires every kept neuron to keep an input edge |
| 5a. Duplicated neuron: two incomparable minimal perfect masks | `dupNet_minimalPerfect_01`, `dupNet_minimalPerfect_02`, `dupNet_not_nodeIdentifiable`, `dupNet_not_uniqueMinimalPerfect` | `WidthThree.lean` | proved, with the weights `1, -3, -3` and output bias `-1/2` |
| 5b. Width 3, identifiable | `signNet_nodeIdentifiable` (ReLU), `stepNet_nodeIdentifiable` (Heaviside) | `WidthThree.lean` | proved; see Finding 2 |
| 5. Exact condition at width 3 (and any width) | `OneLayerNet.nodeIdentifiable_iff_no_pair_inOrthant`, `OneLayerNet.nodeIdentifiable_iff_no_proper_perfect` | `WidthThree.lean` | proved; `widthThree_condition_separates` |
| 6. Upward closure under sign coherence | `InClosedOrthant`, `OneLayerNet.perfect_mono` | `Coherence.lean` | proved |
| 6. Single-deletion test under coherence | `OneLayerNet.nodeIdentifiable_iff_single_deletion`, `cohDupStrictNet`, `cohDupStrictNet_hypotheses` | `Coherence.lean` | proved; hypotheses hold in `cohDupNet_hypotheses` (boundary logit `0`) and strictly in `cohDupStrictNet_hypotheses` (margin `1/2`) |
| 6. Single-deletion test at width 3, no coherence | `OneLayerNet.nodeIdentifiable_iff_single_deletion_of_width_three` | `Coherence.lean` | proved (new); `widthThree_single_deletion_examples` |
| 6. Counterexample without coherence | `cancelNet_single_deletions`, `cancelNet_perfect_01`, `cancelNet_not_nodeIdentifiable`, `cancelNet_not_coherent` | `Coherence.lean` | proved, at width 4 (width 3 is impossible for XOR, see above) |
| 6(a). No proper perfect mask iff no removable neuron | `noProperPerfect_iff` | `UpwardClosed.lean` | proved for any finite set and any upward-closed predicate |
| 6(b). Exactly one proper perfect mask iff exactly one removable neuron | `existsUnique_properPerfect_iff` | `UpwardClosed.lean` | proved |
| 6(c). Unique minimal perfect mask iff the essential set is perfect, and then it is that set | `existsUnique_minimalPerfect_iff`, `minimalPerfect_eq_essential` | `UpwardClosed.lean` | proved |
| 6(a), 6(c) for networks | `OneLayerNet.nodeIdentifiable_iff_no_removable`, `OneLayerNet.uniqueMinimalPerfect_iff_essential` | `UpwardClosed.lean` | proved, for upward-closed perfect masks |
| Node identifiability implies the unique minimal perfect mask | `OneLayerNet.NodeIdentifiable.uniqueMinimalPerfect` | `Basic.lean` | proved |
| 6. Coherence gives upward closure; criteria (a) and (c) fail without it | `OneLayerNet.upwardClosed_of_coherent`, `cohDupNet_upwardClosed`, `cancelNet_criteria_fail` | `UpwardClosed.lean` | proved |
| 7. Two layers, XOR: `n₁ ≥ 1`, `n₂ ≥ 1`, `(n₁, n₂) ≠ (1, 1)` | `TwoLayerNet.shape_of_perfect`, `TwoLayerNet.not_perfect_of_card_le_one` | `TwoLayer.lean` | proved |
| 7. With `n₁ = 1` the first-layer neuron reads both inputs | `TwoLayerNet.reads_both_of_first_singleton`, `TwoLayerNet.exists_reader_of_perfect` | `TwoLayer.lean` | proved, for any `σ` |
| 7. ReLU witnesses for shapes `(1, 2)` and `(2, 1)` | `net12_perfect`, `net21_perfect` | `TwoLayer.lean` | proved |
| 7. Shapes `(1, 2)` and `(2, 1)` force node identifiability | `TwoLayerNet.nodeIdentifiable_of_three_neurons`, `net12_net21_nodeIdentifiable` | `TwoLayer.lean` | proved for any `2 → h₁ → h₂ → 1` net with `h₁ + h₂ = 3`, a monotone `σ`, an XOR-like gate and a perfect full mask |
| 7. Toy study's 48 patterns: index map | `toyLayerMasks`, `toyNodeMask`, `toyShape` | `ToyStudy.lean` | defined from `enumerate_node_patterns` |
| 7. The 9 ruled-out patterns `0, 1, 3, 7, 8, 10, 21, 22, 24`; 39 allowed | `toy_shape_one_one`, `toy_allowed_card`, `toy_layers_nonempty` | `ToyStudy.lean` | proved by `decide` |
| 7. Reported perfect `#34, #43, #44, #47` have allowed shapes `(2,3), (3,1), (3,2), (3,2)` | `toy_reported_masks`, `toy_reported_allowed` | `ToyStudy.lean` | proved by `decide` |
| 7. Ruled-out patterns never perfect | `toy_not_perfect_of_shape_one_one` | `ToyStudy.lean` | proved for every `2 → 3 → 3 → 1` net and monotone `σ` |
| 8. Heaviside `2 → 2 → 1` XOR nets, exactly | `OneLayerNet.heaviside_xor_completable_iff`, `xor_decomposition_iff` | `HeavisideXor.lean` | proved: a hidden layer completes to XOR iff its two hidden gates isolate two distinct corners on one diagonal; `xorStepNet_isolates_corners` |
| 9. All sixteen gates: least width (ReLU, Heaviside) and identifiability at that width | `gateWidth`, `widthBound_gateOf`, `gate_table`, `gate_table_hypotheses` | `Gates.lean` | proved: width `0` for the constants, `2` for XOR and XNOR, `1` otherwise; every perfect network of that width is node identifiable, for every monotone `σ` |
| 9. Swapping or negating inputs is an exact symmetry (mask by mask) | `perfect_swapInputs_iff`, `perfect_flipInput_iff`, `nodeIdentifiable_swapInputs_iff`, `nodeIdentifiable_flipInput_iff`, `perfectWidths_comp_swapBits`, `perfectWidths_comp_flipBit`, `gateOf_symmetries` | `Gates.lean` | proved for every activation |
| 9. Negating the output keeps the computable widths, after a bias shift | `OneLayerNet.exists_perfect_compl`, `perfectWidths_compl`, `widthBound_compl`, `zeroLogitNet_compl` | `Gates.lean` | proved for every activation |
| 9. Plain output negation needs the open orthant | `perfect_and_perfect_negOut_iff`, `zeroLogitNet_negOut` | `Gates.lean` | proved: a mask and its negation are perfect for `g` and `¬g` iff every masked logit is nonzero with the sign `g` asks for (the open orthant of `g`); fails for `zeroLogitNet` |
| 9. Width zero | `perfect_falseGate_width_zero_iff`, `perfect_trueGate_width_zero_iff`, `nodeIdentifiable_width_zero_iff`, `width_zero_negOut_asymmetry` | `Gates.lean` | proved: constant `0` iff `c ≤ 0`, constant `1` iff `c > 0`; node identifiability at width `0` is just perfection (one mask) |

## Findings

1. **The orthant is half open.** The toy study thresholds at `y > 0`. So a perfect mask needs
   `L > 0` where `g = 1` and only `L ≤ 0` where `g = 0`. The open-orthant version is false:
   `zeroLogitNet` (`relu(x₀ - x₁) + relu(x₁ - x₀)`) is perfect for XOR with logit `0` on `(0, 0)`.
2. **Target 5b mixes two activations.** The hand-derived identifiable example is
   `H(x₀ + x₁ - 1/2) - (3/10) relu(x₀) - (3/10) relu(x₁) - 1/2`, with a step neuron and two ReLU
   neurons. Our networks use one activation. On bits `relu(xⱼ) = H(xⱼ - 1/2) = xⱼ`, so the
   all-Heaviside `stepNet` has the same logits on all four inputs, and we prove it node
   identifiable. We also give an all-ReLU example, `signNet`
   (`-2 relu(x₀ + x₁ - 1) + relu(x₀) + relu(x₁) - 1/2`).
3. **At width 3 the single-deletion test is exact for XOR and XNOR, with no coherence.** A double deletion
   leaves one neuron, which never computes XOR. So the coherence counterexample of target 6 needs
   width 4 (`cancelNet`). For other gates a smaller counterexample may exist.
4. **None of criteria (a) to (c) assumes that the full mask is perfect.** Under upward closure any
   perfect mask makes the full mask perfect anyway. Without upward closure, (a) and (c) fail on
   `cancelNet` (`cancelNet_criteria_fail`). By hand (b) fails there too, since `{0, 1}` is its only
   proper perfect mask and no neuron is removable; this is not in Lean.
5. **The toy study's enumeration leaves out the full mask** and every pattern with an empty layer.
   Our identifiability counts the full mask. For a non-constant gate a mask with an empty layer is
   never perfect (`TwoLayerNet.not_perfect_of_empty`). So when the full network is perfect for a
   non-constant gate, "exactly one perfect mask" means "no perfect pattern in the toy study's
   list". This last step is `TwoLayerNet.toy_nodeIdentifiable_iff_no_pattern` (`ToyIdentifiable.lean`).
6. **The flip lemma holds for every gate.** A gate that rises in bit `j` somewhere needs a kept
   neuron with `uᵢ aᵢⱼ > 0`, and one that falls needs `uᵢ aᵢⱼ < 0`. XOR and XNOR rise and fall in
   both bits.

## Out of scope

* The toy study's trained weights, its metrics and its 20,056-net numerical exploration. Our
  results hold for every weight, so they do not depend on training.
* A bridge to `Identifiability.MLP`. That structure reads a logit as `1` above `1/2` (Méloux et
  al.), while the toy study and this folder read it as `1` above `0`. We reuse its `relu` and
  `not_xor_of_monotone` and keep our own two specialised network structures.

## Shared code and bridges

* Reused from `LeanInterp/Identifiability/`: `relu` and `not_xor_of_monotone` (the lower half of
  `isThresholdGate_iff` and every width lower bound).
* The sibling folder `LeanInterp/WhichCircuit/` formalizes the sequence's faithfulness scores. Its
  `OneHiddenNet`, `EdgeMask` and `OneHiddenNet.mask` follow the same toy-study semantics as our
  `OneLayerNet`, `EdgeMask` and `OneLayerNet.restrict` (zeroed weights, kept biases, threshold
  `0`). `Bridges/WhichCircuitBoolean.lean` connects them: masking commutes with the translation,
  the output bits agree on every input, and a perfect edge mask for the gate of the full network is
  one with observational score `1` on the canonical inputs. Off the corners, and for edge masks
  that the sequence calls invalid, the two differ (see `Bridges/STATUS.md`).

## Open

Nothing stated in the two-bit part of this folder is open. For parity, see the open items at the
end of this file.

## Exact results for the toy architecture `2 → 3 → 3 → 1`

Files `IntNet.lean`, `DeepCriterion.lean`, `ToyWitnesses.lean`, `ToyIdentifiable.lean`,
`ToyRealizable.lean`, for `tanh` `ToyTanhEnclosure.lean`, `ToyTanhCert.lean`, `ToyRelabel.lean`,
`ToyTanh.lean`, for the leaky ReLU `ToyLeaky.lean`, `ToyLeakyQuad.lean`, `ToyLeakyAll.lean`, and
for strict and non-degenerate witnesses `ToyStrict.lean`, `ToyStrictStep.lean`,
`ToyNonDegenerate.lean`, `ToyLiveWitnesses.lean`, `ToyNonDegenerateClass.lean`.

**Warning on `ToyWitnesses.lean`, `ToyLeaky.lean`, and `TwoLayerNet.NonDegenerate`.** All twelve
integer witnesses in `ToyWitnesses.lean` sit on the half-open orthant boundary (full logit `0` on
an even corner), and all five Heaviside witnesses also have hidden pre-activations equal to `0`.
Moreover, seven of the twelve (`toyRelu22`, `23`, `31`, `32`; `toyStep23`, `31`, `32`) drop dead,
constant, zero-weight or cancelling neurons, and three more (`toyRelu12`, `toyStep21`, `toyStep22`)
match the full network's logits on all four inputs. The small-slope leaky ReLU witnesses
(`leakyBase`) are the ReLU witnesses of `ToyWitnesses.lean` rescaled to logit `2L - 1`. Even the
first non-degeneracy predicate `TwoLayerNet.NonDegenerate` checks layer-2 liveness and distinctness
only under `Finset.univ`, not inside the kept mask `(M₁, M₂)`, and omits per-neuron full-network
causal activity: four base witnesses (`liveRelu13`, `liveRelu23`, `liveStep23`, `tanhNet13`) have
constant, disconnected, or duplicate kept layer-2 neurons under `M₁`. The stronger predicate
`TwoLayerNet.StronglyNonDegenerate` and its witnesses (`strongRelu13`, `strongRelu22`,
`strongRelu23`, `strongStep23`, `strongTanhNet13`) close these gaps for ReLU, Heaviside, and `tanh`
(leaky ReLU has strict-margin classification in `ToyStrict.lean`, not `StronglyNonDegenerate`).
Note on scope: `StronglyNonDegenerate` checks raw pointwise activation inequality (`≠`) on the four
corners, not affine independence, positive-rescaling equivalence, or a minimum spread margin (for
instance, `strongRelu13` keeps an affine-copy pair under `M₁ = {0}`, `liveStep22.halfShift` keeps
complementary bits under `univ`, and the dropped neuron of `tanhNet22` is nearly saturated).

ReLU and Heaviside witness networks have integer weights in `{-1, 0, 1}` (except `liveStep21`,
which uses weights in `{-2, …, 2}`). Every claim about such a witness is checked in Lean by
computation over the integers (`decide +kernel`, no `native_decide`) and transferred to the reals
by `IntTwoLayerNet.perfect_toReal_iff` (or `nonDegenerate_of_nondegB`). The `tanh` witnesses have
weights in multiples of `1/4`. Lean checks them by interval arithmetic over the rationals, with
certified bounds on `tanh`, again by `decide +kernel`. The leaky ReLU witnesses for all slopes in
`[0, 1)` have weights in multiples of `1/2`. Lean checks them exactly, with the slope as a
variable, again by `decide +kernel`.

| Target | Lean name | File | Status |
|---|---|---|---|
| 1. Orthant criterion for two hidden layers (half open) | `TwoLayerNet.perfect_iff_inOrthant`, `outputBit_eq_iff_inOrthant` | `DeepCriterion.lean` | proved, for any `σ`, any widths and any gate |
| 1. Reduction to one layer: for fixed `M₁` the second layer is a readout of the first-layer pattern | `Readout`, `Readout.perfect_iff_inOrthant`, `OneLayerNet.perfect_iff_toReadout`, `TwoLayerNet.perfect_iff_secondLayer` | `DeepCriterion.lean` | proved |
| 1. When the first-layer pattern is the bits, the two criteria coincide | `TwoLayerNet.perfect_iff_oneLayer_of_output_eq_bits` | `DeepCriterion.lean` | proved; hypothesis holds in `bitPassNet_output_eq_bits`; sanity `bitPassNet_criterion` |
| 2. Identifiability through the criterion, any widths | `TwoLayerNet.nodeIdentifiable_iff_existsUnique_inOrthant` | `DeepCriterion.lean` | proved |
| 2. `2 → 3 → 3 → 1`: identifiable iff exactly one of the 49 candidates (full mask, 48 patterns) is perfect | `TwoLayerNet.toy_nodeIdentifiable_iff_existsUnique` | `ToyIdentifiable.lean` | proved for any non-constant gate and any `σ`; the full mask need not be perfect |
| 2. With a perfect full mask: identifiable iff no pattern is perfect | `TwoLayerNet.toy_nodeIdentifiable_iff_no_pattern` | `ToyIdentifiable.lean` | proved; this is the last step of Finding 5 |
| 2. XOR, XNOR, monotone `σ`: identifiable iff none of the 39 allowed patterns is in the orthant | `TwoLayerNet.toy_nodeIdentifiable_iff_no_allowed_inOrthant` | `ToyIdentifiable.lean` | proved |
| 2. Node identifiability passes the single-deletion test | `TwoLayerNet.passesSingleDeletionTest_of_nodeIdentifiable` | `ToyIdentifiable.lean` | proved, any widths |
| 2. Upward closure in both layers makes the single-deletion test exact | `TwoLayerNet.nodeIdentifiable_iff_passesSingleDeletionTest` | `ToyIdentifiable.lean` | proved, any widths; hypotheses hold in `upwardClosed_example` |
| 2. Without upward closure the test gives a false positive at `2 → 3 → 3 → 1` | `singleDeletion_counterexample` | `ToyIdentifiable.lean` | proved: ReLU network `toyRelu22`, perfect, no perfect single deletion, but pattern `({0, 1}, {0, 1})` perfect |
| 2. False positives of the test for 33 of the 48 patterns | `TwoLayerNet.UniquePerfectPattern.singleDeletion_unsound`, `singleDeletion_unsound_relu`, `toy_not_single_deletion_card` | `ToyRealizable.lean` | proved (ReLU): every pattern of shape other than `(1, 1)`, `(2, 3)`, `(3, 2)` |
| 2. tanh: false positives of the single-deletion test for 33 patterns | `singleDeletion_unsound_tanh` | `ToyTanh.lean` | proved, for XOR |
| 3. ReLU: pattern `k` is the unique perfect pattern of some perfect net iff `toyShape k ≠ (1, 1)` (39 patterns) | `patternRealizable_relu_iff` | `ToyRealizable.lean` | proved, for XOR and XNOR |
| 3. Heaviside: iff the pattern keeps at least two first-layer neurons (27 patterns) | `patternRealizable_heaviside_iff`, `toy_two_first_card` | `ToyRealizable.lean` | proved, for XOR and XNOR |
| 3. Heaviside: one first-layer neuron never computes XOR or XNOR | `TwoLayerNet.not_perfect_heaviside_of_first_singleton` | `ToyRealizable.lean` | proved, any widths |
| 3. Any monotone `σ`: shape `(1, 1)` is never realizable | `PatternRealizable.shape_ne` | `ToyRealizable.lean` | proved |
| 3. Witnesses, one per shape, relabeled to every pattern | `toyRelu12` … `toyRelu32`, `toyStep21` … `toyStep32`, `toyWitness`, `reluWitness_uniqueB`, `stepWitness_uniqueB` | `ToyWitnesses.lean`, `ToyRealizable.lean` | proved by computation; sanity `patternRealizable_examples` |
| 3. tanh: pattern `k` is the unique perfect pattern of some perfect net iff `toyShape k ≠ (1, 1)` (39 patterns, the same as the ReLU) | `patternRealizable_tanh_iff`, `patternRealizable_tanh_iff_relu` | `ToyTanh.lean` | proved, for XOR and XNOR; sanity `patternRealizable_tanh_examples` (pattern `2` is realizable with tanh, not with the step) |
| 3. tanh witnesses: one rational net per shape, certified by interval arithmetic | `tanhNet12` … `tanhNet32`, `tanhBase`, `tanhNet12_certB` … `tanhNet32_certB`, `RatTwoLayerNet.certB`, `RatTwoLayerNet.strictUniquePattern_of_certB` | `ToyTanh.lean`, `ToyTanhCert.lean` | proved by computation in the kernel; negating the output turns a strict XOR certificate into an XNOR one (`TwoLayerNet.StrictUniquePattern.negOut`) |
| 3. Certified rational bounds on tanh; tanh strictly increasing | `tanhBounds`, `tanhBounds_spec`, and in the root namespace `Real.tanh_strictMono`, `Real.tanh_eq_one_sub` | `ToyTanhEnclosure.lean` | proved for every rational, from Mathlib's Taylor bounds on `exp`; sanity `tanhBounds_half` |
| 3. Relabeling neurons moves the unique perfect pattern, any activation | `TwoLayerNet.relabel`, `TwoLayerNet.logit_relabel`, `TwoLayerNet.UniquePerfectPattern.relabel`, `image_layerRelabel_toyNodeMask`, `patternRealizable_of_strictUniquePattern` | `ToyRelabel.lean`, `ToyTanh.lean` | proved; sanity `firstPattern_example` |
| 3. Leaky ReLU `max(x, α x)`: for `0 ≤ α ≤ 3/20` or `α ≥ 20/3`, pattern `k` is the unique perfect pattern of some perfect net iff `toyShape k ≠ (1, 1)` (the 39 patterns of the ReLU) | `leakyRelu`, `patternRealizable_leaky_iff`, `patternRealizable_leaky_pytorch`, `patternRealizable_leaky_iff_relu` | `ToyLeaky.lean` | proved, for XOR and XNOR; includes PyTorch's slope `1/100`; sanity `patternRealizable_leaky_examples` |
| 3. Leaky ReLU witnesses: the ReLU witnesses with logit `2L - 1`, certified for every slope in `[0, 3/20]` by one interval certificate each | `IntTwoLayerNet.oddRat`, `leakyBase`, `leakyEnclosure`, `isEnclosure_leakyRelu`, `leakyNet12_certB` … `leakyNet32_certB` | `ToyLeaky.lean` | proved by computation in the kernel |
| 3. A nonzero factor on the activation changes no realizable pattern; slopes `α` and `1/α` realize the same patterns | `TwoLayerNet.logit_divOuter`, `patternRealizable_mul_iff`, `patternRealizable_leaky_inv_iff` | `ToyLeaky.lean` | proved, for every activation and every `α > 0` |
| 3. Slope `1` (the identity) realizes no pattern | `not_patternRealizable_leaky_one`, `TwoLayerNet.isAffineFun_logit_id` | `ToyLeaky.lean` | proved, for XOR and XNOR |
| 3. Leaky ReLU: false positives of the single-deletion test for 33 patterns | `singleDeletion_unsound_leaky` | `ToyLeaky.lean` | proved, for XOR, for the slopes above |
| 3. Leaky ReLU, slopes `3/20 < α < 20/3` with `α ≠ 1` | `LeakyMiddleSlopes`, `leakyMiddleSlopes` | `ToyLeaky.lean`, `ToyLeakyAll.lean` | proved |
| 3. Leaky ReLU, every slope `α ≥ 0` with `α ≠ 1`: pattern `k` is the unique perfect pattern of some perfect net iff `toyShape k ≠ (1, 1)` (39 patterns) | `patternRealizable_leaky_iff_of_ne_one`, `patternRealizable_leaky_of_lt_one`, `patternRealizable_leaky_iff_relu_of_ne_one` | `ToyLeakyAll.lean` | proved, for XOR and XNOR; with `not_patternRealizable_leaky_one` this settles every slope `α ≥ 0`; sanity `patternRealizable_leaky_middle_examples` (slopes `1/2` and `99/100`) |
| 3. Leaky ReLU witnesses for every slope in `[0, 1)` at once: fixed rational weights, biases `b + b' α` (all fixed in `leakyNet32`) | `SlopeNet`, `SlopeNet.atSlope`, `leakyNet12` … `leakyNet32`, `leakyNetBase`, `leakyBreaks`, `leakyNet12_piecesCertB` … `leakyNet32_piecesCertB` | `ToyLeakyAll.lean`, `ToyLeakyQuad.lean` | proved by exact computation in the kernel, piece by piece over at most three pieces of `[0, 1)` |
| 3. Exact certificates in the slope: each masked logit is a quadratic in `α` on a piece; Bernstein coefficients certify its sign | `SlopeQuad`, `SlopeQuad.quadSign`, `SlopeQuad.ne_zero_and_outputBit_of_quadSign`, `SlopeNet.logit_eq_eval`, `SlopeNet.piecesCertB`, `SlopeNet.strictUniquePattern_of_piecesCertB` | `ToyLeakyQuad.lean` | proved |
| 3. Leaky ReLU, every slope `α ≥ 0` with `α ≠ 1`: false positives of the single-deletion test for 33 patterns | `singleDeletion_unsound_leaky_of_ne_one` | `ToyLeakyAll.lean` | proved, for XOR |
| 4. Strict perfection with margin `δ > 0` (two layers) and strict pattern classification for ReLU, `tanh`, leaky ReLU (`α ≠ 1`) and Heaviside | `TwoLayerNet.StrictPerfect`, `TwoLayerNet.exists_strictPerfect_iff`, `StrictPatternRealizable`, `strictPatternRealizable_relu_iff`, `strictPatternRealizable_tanh_iff`, `strictPatternRealizable_leaky_iff_of_ne_one`, `strictPatternRealizable_heaviside_iff`, `IntTwoLayerNet.halfShift`, `IntTwoLayerNet.halfShift_preact_ne_zero`, `IntTwoLayerNet.halfShift_midPreact_ne_zero` | `ToyStrict.lean`, `ToyStrictStep.lean` | proved, for XOR and XNOR; ReLU uses `leakyBase` at slope `0`, Heaviside uses `halfShift` (every pre-activation and logit odd); sanity `TwoLayerNet.bitPassNet_strictPerfect`, `strictPatternRealizable_examples`, `halfShift_examples` |
| 4. Non-degenerate realizations, minimal perfect masks and logit equivalence | `TwoLayerNet.NonDegenerate`, `TwoLayerNet.MinimalPerfect`, `TwoLayerNet.LogitEquivalent`, `TwoLayerNet.UniquePerfectPattern.minimalPerfect_iff`, `TwoLayerNet.NonDegenerate.not_logitEquivalent`, `NonDegeneratePatternRealizable`, `NonDegeneratePatternRealizable.exists_unique_minimal` | `ToyNonDegenerate.lean` | proved: no constant neuron, no duplicate neuron in a layer, nonzero outgoing weights, logits differ from the full mask; a unique perfect pattern is the unique minimal perfect mask |
| 4. Non-degenerate strict pattern classifications (ReLU 39, Heaviside 27, `tanh` 39) and non-degenerate single-deletion false positives (ReLU 33, `tanh` 33, Heaviside 21) | `liveRelu12` … `liveRelu32`, `liveStep21` … `liveStep32`, `nonDegeneratePatternRealizable_relu_iff`, `nonDegeneratePatternRealizable_heaviside_iff`, `nonDegeneratePatternRealizable_tanh_iff`, `singleDeletion_unsound_nonDegenerate_relu`, `singleDeletion_unsound_nonDegenerate_heaviside`, `singleDeletion_unsound_nonDegenerate_tanh`, `RatTwoLayerNet.nondegB`, `RatTwoLayerNet.nonDegenerate_of_nondegB` | `ToyLiveWitnesses.lean`, `ToyNonDegenerateClass.lean` | proved by computation in the kernel (`NonDegenerate` checks layer 2 only under `univ`); sanity `toyRelu22_not_nonDegenerate`, `nonDegeneratePatternRealizable_examples` |
| 4. Strongly non-degenerate strict pattern classifications (layer-2 liveness/distinctness/connectivity inside `(M₁, M₂)` plus individual full-network causal activity: ReLU 39, Heaviside 27, `tanh` 39) and single-deletion false positives (33, 21, 33) | `TwoLayerNet.StronglyNonDegenerate`, `StronglyNonDegeneratePatternRealizable`, `strongRelu13`, `strongRelu22`, `strongRelu23`, `strongStep23`, `strongTanhNet13`, `stronglyNonDegeneratePatternRealizable_relu_iff`, `stronglyNonDegeneratePatternRealizable_heaviside_iff`, `stronglyNonDegeneratePatternRealizable_tanh_iff`, `singleDeletion_unsound_stronglyNonDegenerate_relu`, `singleDeletion_unsound_stronglyNonDegenerate_heaviside`, `singleDeletion_unsound_stronglyNonDegenerate_tanh`, `liveRelu23_nonDegenerate_not_stronglyNonDegenerate`, `inertDroppedNet_nonDegenerate_not_stronglyNonDegenerate` | `ToyNonDegenerate.lean`, `ToyLiveWitnesses.lean`, `ToyTanh.lean`, `ToyNonDegenerateClass.lean` | proved by computation in the kernel (raw pointwise `≠` distinctness, not affine independence or spread margin; ReLU/Heaviside/`tanh` only, not leaky ReLU); separates `StronglyNonDegenerate` from `NonDegenerate` on both kept-L2 degeneracy (`liveRelu23`) and inert dropped neurons (`inertDroppedNet`) |

### Findings for `2 → 3 → 3 → 1`

7. **Single deletion does not decide identifiability in two layers.** In one hidden layer of
   width three it does, because a double deletion leaves one neuron. In two layers a double
   deletion can leave the shape `(2, 2)`, and with the ReLU every allowed shape can be the unique
   perfect pattern. So any unique perfect pattern that is not itself a single deletion gives a
   false positive of the test.
8. **The activation changes the answer.** With the Heaviside step a single first-layer neuron
   outputs one bit, so patterns with `n₁ = 1` are never perfect: 12 patterns that the ReLU can
   realize are impossible for the step. The impossibility of shape `(1, 1)` holds for every
   monotone `σ`. The toy study trains with tanh and leaky ReLU. For tanh the answer is the ReLU's:
   the same 39 patterns (`patternRealizable_tanh_iff`). A single tanh neuron takes up to four
   values on the four inputs. In the `(1, 2)` witness the kept neuron gives `01` and `10` the same
   middle value, and the logit, as a function of that neuron's value, is positive in the middle and
   negative at both ends. The leaky ReLU `max(x, α x)` gives the same 39 patterns for every slope
   `α ≥ 0` with `α ≠ 1` (`patternRealizable_leaky_iff_of_ne_one`), including PyTorch's default
   `1/100`. Slope `1` is the identity and realizes nothing. For small slopes the ReLU witnesses,
   with logit `2L - 1`, suffice. Take a witness for slopes up to `1` whose parameters converge as
   the slope tends to `1`. Its logits on a perfect mask tend to `0`, since an affine logit with the
   signs of XOR vanishes on all four inputs (a hand argument, not in Lean). Our witnesses for
   `[0, 1)` are of this kind, so we certify them exactly in the slope rather than with intervals.
   Some of their biases move with the slope, such as the output bias `1/2 + α/2` of `leakyNet12`.
   This only gave the numerical search more room. Fixed biases can suffice: `leakyNet32` keeps
   every bias fixed.
9. **"Unique perfect pattern" is the toy study's notion.** It counts the 48 patterns and leaves
   out the full mask. A network with a unique perfect pattern is never node identifiable in the
   sense of `TwoLayerNet.NodeIdentifiable` (`TwoLayerNet.UniquePerfectPattern.not_nodeIdentifiable`).

## Parity of n bits (generalizing XOR)

Networks on `n` bits are `CubeNet n w` (`ParityBasic.lean`), with the same toy-study semantics as
`OneLayerNet`. A `OneLayerNet w` is literally a `CubeNet 2 w` (`OneLayerNet.toCubeNet`,
`OneLayerNet.perfect_toCubeNet_iff`, `OneLayerNet.nodeIdentifiable_toCubeNet_iff`,
`OneLayerNet.edgePerfect_toCubeNet_iff`), and `parityGate_two : parityGate 2 = xorGate`.

| Target | Lean name | File | Status |
|---|---|---|---|
| P1. Two neurons are necessary for parity of `n ≥ 2` bits, every monotone `σ`, every mask | `CubeNet.two_le_card_of_perfect`, `two_mem_lowerBounds_cubeWidths` | `ParityBasic.lean`, `ParityWidth.lean` | proved, by restriction to XOR (`CubeNet.perfect_firstTwo`) |
| P1. The bound "`n` neurons" is false for monotone `σ`: two floor neurons suffice for every `n` | `floorNet`, `floorNet_perfect`, `isLeast_cubeWidths_floorAct` | `ParityWidth.lean` | proved (correction to the target): least width `2` for every `n ≥ 2` |
| P1. Heaviside, upper bound `n` | `stairNet`, `stairNet_perfect` | `ParityWidth.lean` | proved |
| P1. Heaviside, lower bound `n` for sign-consistent neurons (chain argument) | `CubeNet.le_card_of_perfect_heaviside` | `ParityChain.lean` | proved, with the added hypothesis that every kept neuron's input weights share one sign |
| P1. Heaviside, lower bound `3` for three bits, all weights | `CubeNet.three_le_card_of_perfect_heaviside`, `heaviside_parity_isLeast_three` | `ParityThree.lean` | proved |
| P1. Heaviside, lower bound `3` for every `n ≥ 3`, all weights | `three_mem_lowerBounds_heaviside` | `ParityLower.lean` | proved, from three bits by restriction (`cubeWidths_parity_subset`) |
| P1. Heaviside, lower bound `n` for all weights | `HeavisideParityWidth`, `heavisideParityWidth_iff` | `ParityChain.lean`, `ParityLower.lean` | open; Lean has `n ≤ 3` and reduces the statement to `n ≥ 4`. Known for `n = 4` (Fung and Li, Neural Computation 2001) and for `n = 5` (the hidden layer must slice every edge of the cube, and four hyperplanes never slice all edges of the 5-cube: Sohler and Ziegler, CCCG 2000, by computer). See the evidence table below |
| P1. ReLU, upper bound `n` | `reluStairNet`, `reluStairNet_perfect` | `ParityWidth.lean` | proved |
| P1. ReLU, upper bound `n - 1` for `n ≥ 4`: the bound "`n`" is false for the ReLU | `reluShortNet`, `reluShortNet_perfect`, `reluShortNet_four` | `ParityWidth.lean` | proved (correction to the target) |
| P1. ReLU, lower bound `3` for three bits, all weights | `CubeNet.three_le_card_of_perfect_relu`, `pairLogit_not_alternates` | `ParityReluThree.lean`, `ParityReluSquares.lean` | proved: second differences on the faces force opposite output signs and matching weight signs, then four edges give a contradiction |
| P1. ReLU, least width `3` for three bits and for four bits | `relu_parity_isLeast_three`, `relu_parity_isLeast_four` | `ParityReluSquares.lean`, `ParityLower.lean` | proved |
| P1. ReLU, lower bound `3` for every `n ≥ 3`, all weights | `three_mem_lowerBounds_relu` | `ParityLower.lean` | proved, by restriction |
| P1. ReLU, lower bound `n - 1` for symmetric neurons (all input weights of a neuron equal) | `CubeNet.le_card_of_perfect_relu_symmetric`, `relu_symmetric_isLeast` | `ParityReluSymmetric.lean` | proved, with the added hypothesis that every kept neuron is symmetric; sharp for `n ≥ 4` (`reluShortNet_isSymmetric`) |
| P1. ReLU, exact least width | `ReluParityWidth`, `reluParityWidth_iff` | `ParityChain.lean`, `ParityLower.lean` | open conjecture (`n` for `n ≤ 3`, `n - 1` for `n ≥ 4`); Lean has `n ≤ 4` and reduces the statement to `n ≥ 5`. See the evidence table below |
| P1. Small cases and monotonicity in `n` | `parity_isLeast_zero`, `relu_parity_isLeast_one`, `heaviside_parity_isLeast_one`, `one_mem_lowerBounds_parity`, `cubeWidths_parity_subset`, `mem_lowerBounds_parity_of_le`, `CubeNet.perfect_firstBits` | `ParityLower.lean` | proved: a parity network on `n` bits restricts to one on `k ≤ n` bits with the same neurons |
| P2. Least width forces node identifiability, any `σ`, any gate on `n` bits | `CubeNet.nodeIdentifiable_of_isLeast`, `CubeNet.nodeIdentifiable_of_le_card`, `CubeNet.perfect_subnet` | `ParityBasic.lean` | proved; generalizes `OneLayerNet.nodeIdentifiable_of_width_eq` |
| P2. Instances: width 2 with monotone `σ`; width `n` sign-consistent Heaviside | `CubeNet.nodeIdentifiable_of_width_two`, `floorNet_three_nodeIdentifiable`, `CubeNet.nodeIdentifiable_of_signConsistent`, `stairNet_nodeIdentifiable` | `ParityWidth.lean`, `ParityChain.lean` | proved |
| P2. Is every minimal-width perfect parity net edge identifiable? | `edgeNet`, `edgeNet_nodeIdentifiable`, `edgeNet_not_edgeIdentifiable` | `ParityEdge.lean` | no: a Heaviside net on three bits of least width `3`, all weights nonzero, with at least two perfect edge masks (the full mask and `edgeNetCut`; the cut changes neuron `2` at input `110`). By hand there are three: cutting also input `2` to neuron `2` stays perfect |
| P3. Width `n + 1`, not node identifiable, non-degenerate | `stairPlusNet`, `stairPlusNet_not_nodeIdentifiable`, `stairPlusNet_nondegenerate` | `ParityEdge.lean` | proved: staircase plus `(1/4) H(2x₀ + x₁ + ⋯ + xₙ₋₁ - 3/2)`; every neuron sign consistent, new neuron reads every input |
| Sanity, `n = 2` | `parityGate_two_isLeast`, `cubeWidths_two`, `OneLayerNet.nodeIdentifiable_xor_of_width_two` | `ParityWidth.lean` | proved: recovers `isLeast_perfectWidths_relu/heaviside` for XOR and `nodeIdentifiable_of_xorLike_width_two` |
| Sanity, `n = 3` | `stairNet_nodeIdentifiable`, `floorNet_three_nodeIdentifiable`, `heaviside_parity_isLeast_three`, `edgeNet_perfect`, `stairPlusNet_three` | several | proved |

### Findings (parity)

10. **The lower bound "`n` neurons" depends on the activation.** For a general monotone activation
   the least width is `2` for every `n ≥ 2`: the floor network `⌊t/2 + 1/2⌋ - ⌊t/2 + 1/4⌋ - 1/2`
   with `t = |x|` computes parity. For the ReLU, `n - 1` neurons suffice from `n = 4` on. For the
   Heaviside step the chain argument gives `n` only when every neuron reads with one sign. Without
   that hypothesis the bound is open beyond `n = 4` (beyond `n = 3` in Lean).
11. **Least width forces node identifiability but not edge identifiability.** The first holds for
   every activation and gate (`CubeNet.nodeIdentifiable_of_isLeast`). The second fails already for
   parity of three bits with Heaviside neurons (`edgeNet_not_edgeIdentifiable`). Whether a sign-consistent example exists is
   not settled here.

### Open (parity)

* `HeavisideParityWidth`: `n` Heaviside neurons are necessary for parity of `n` bits. Lean has
  `n ≤ 3`; `heavisideParityWidth_iff` reduces it to `n ≥ 4`.
* `ReluParityWidth`: the least ReLU width is `n` for `n ≤ 3` and `n - 1` for `n ≥ 4`. Lean has
  `n ≤ 4`; `reluParityWidth_iff` reduces it to `n ≥ 5`.

### Least widths known (parity)

| `n` | ReLU | how | Heaviside | how |
|---|---|---|---|---|
| 2 | 2 | Lean | 2 | Lean |
| 3 | 3 | Lean | 3 | Lean |
| 4 | 3 | Lean | 4 | upper bound Lean (`stairNet`); lower bound literature (Fung and Li 2001), exhaustive search below |
| 5 | 3 or 4 | Lean bounds; search finds no width 3 | 5 | upper bound Lean; lower bound literature (slicing, Sohler and Ziegler 2000) |
| 6 | 3 to 5 | Lean bounds | 5 or 6 | upper bound Lean; lower bound `5` from `n = 5` by restriction. Paterson's five hyperplanes slice the 6-cube but give no network, so slicing alone cannot raise it |

A Heaviside hidden layer must cut every edge of the cube, since parity differs at its two ends. So
the least Heaviside width is at least the least number of hyperplanes that cut all edges of the
`n`-cube. That number is `4` for `n = 4`, `5` for `n = 5` and `5` for `n = 6`.

### Computer evidence (parity; not proofs)

Scripts: `scripts/parity_width/` (Python with NumPy and SciPy's HiGHS; local CPU; the annealing
runs are seeded). A ReLU net is written `c + Σ sᵢ relu(gᵢ(x))` with `sᵢ = ±1`. Once the set where
each `gᵢ ≥ 0` is fixed, feasibility is a linear program. Exhaustive runs enumerate these sets over
all threshold functions (counts `14, 104, 1882, 94572` for `n = 2, …, 5`, as in OEIS A000609).

The MILP runs bound every hidden weight and bias by `M` and ask for logit `≥ 1` on odd inputs and
`≤ 0` on even ones. `milp.py` uses `M = 40` and also bounds the output bias by `50 (w + 1)`.
`milp_grid.py` uses `M = 40` and leaves the output bias free. `milp_sym.py` leaves the output bias
free and cuts the copies of a solution that permute neurons of one sign or permute the bits. A run
with bound `M` and a free output bias covers exactly the nets whose smallest odd logit is at least
`1/M` times their largest hidden weight or bias. Every net has some such `M`, but no run covers all
of them, and HiGHS works in floating point. So infeasibility is evidence only. "Grid" runs
restrict to nets whose neurons give equal weights within each block of a partition of the inputs.

All runs below were repeated on 2026-12-12 (SciPy 1.18.1, local CPU) with the logs in
`scripts/parity_width/runs-2026-12-12.txt`. Times are wall clock on a shared 16-core machine under
heavy load. MILP status `2` is HiGHS's verdict "infeasible"; no run below hit its time limit.

| question | method | result |
|---|---|---|
| ReLU, `n = 3`, width `2` | `relu.py`: exhaustive over activation sets, 3708 LPs, 2 s | none (now proved in Lean) |
| ReLU, `n = 4`, width `2` | `relu.py`: exhaustive over activation sets, 195624 LPs, 293 s | none (follows from Lean) |
| Heaviside, `n = 4`, width `3` | `heav_exact.py`: exhaustive over the 1880 nonconstant threshold functions, 4 s | no three of them cut all 32 edges |
| ReLU, `n = 5`, width `3` | `milp.py`, `M = 40`, each of the four sign patterns of `s` up to order, time limit 14400 s each | all four infeasible, after 956 s, 1722 s, 1820 s and 1638 s for 3, 2, 1 and 0 signs `+1` |
| ReLU, `n = 5`, width `3` | `milp_sym.py`, free output bias, `M = 40` and `M = 200`, four sign patterns each, time limit 14400 s each | all eight infeasible, after 197 s to 508 s each |
| ReLU, `n = 5`, width `3`, grid | `milp_grid.py`, blocks `4+1`, `3+2`, `3+1+1`, `2+2+1`, `2+1+1+1`, four sign patterns each, time limit 3600 s each | all infeasible, the slowest after 863 s |
| ReLU, `n = 6`, width `4`, grid | `milp_grid.py`, blocks `5+1`, `4+2`, `3+3`, five sign patterns each, time limit 3600 s each | all infeasible, the slowest after 1427 s |
| Heaviside, `n = 6`, width `5`: Paterson's hyperplanes | `heavi_check.py`: LP on the 20 hidden codes | they cut all 192 edges, but parity is not a threshold function of the codes |
| Heaviside, `n = 6`, width `5`, grid | `heav_grid.py`: exhaustive over integer hyperplanes with weights in `[-10, 10]`, 4 s or less per block | blocks `5+1`, `4+2`, `3+3`: no five hyperplanes cut all edges, so no net. Blocks `4+1+1`, `3+2+1` (Paterson's shape), `2+2+2`: not settled by the search |
| Heaviside, `n = 6`, width `5` | `anneal.py`: annealing over integer weights in `[-9, 9]`, seeds 0 to 5, 20000 steps each | none found |
