import LeanInterp.WhichCircuit
import LeanInterp.BooleanCircuits

/-!
# Bridge: the "Which Circuit is it?" scores and the Boolean identifiability results

Two folders formalize the same toy study, the one behind the LessWrong sequence "Which Circuit is
it?". Below, "the sequence" means that series of posts and the folder `LeanInterp/WhichCircuit/`.
That folder defines the faithfulness scores on networks `OneHiddenNet` with real inputs.
`LeanInterp/BooleanCircuits/` proves exact identifiability results on networks `OneLayerNet` read on
the four bit pairs. Both follow the study's semantics: a masked weight is set to `0`, biases stay,
and the output bit is `1` exactly when the logit is positive. This file translates between the two
folders and proves where they agree and where they differ.

A **subcircuit** of the sequence is a node set with an edge mask. Its **observational score** on a
finite set of inputs is the fraction of inputs on which its output bit matches the full network's.
The **canonical inputs** are the four corners `(0, 0), (0, 1), (1, 0), (1, 1)` of the unit square.
We write `w*(g)` (`widthBound g`) for the least width of a network that computes the gate `g`.

**The dictionary.** A `OneLayerNet w` with activation `σ` is a `OneHiddenNet (Fin 2) (Fin w)`
whose `act` field is `σ` (`toNet`, `ofNet`, inverse to each other). An input of bits `x` is the
real point `(x₀, x₁)` of the unit square (`toPoint`), which is the sequence's `canonicalInput`. A
Boolean edge mask (input edges `keepIn`, output edges `keepOut`) is a sequence edge mask with the
same input edges and an output edge exactly at the neurons of `keepOut` (`toEdgeMask`,
`ofEdgeMask`, inverse to each other).

**Where the semantics differ, and how we bridge.**
* Removing a neuron. The sequence sets its output weight to `0`. The Boolean folder drops it from
  the sum. The logits agree (`logit_zeroOutside`), so masking commutes with the translation
  (`mask_toNet`) and the output bits agree on every input (`outBit_mask_toNet`).
* The reference function. The observational score compares a subcircuit with the full network. A
  Boolean perfect mask matches a gate `g`. The two coincide when the full network computes `g`, a
  hypothesis we state.
* The input domain. A sequence network runs on every real point. The Boolean folder only reads the
  four corners. So, when the full network computes `g`, a Boolean perfect mask for `g` is one whose
  observational score on the canonical inputs is `1` (`edgePerfect_iff_observationalScore_eq_one`).
  On a domain with a point off the corners the score can be `0` (`offCorner_counterexample`).
* Validity. The sequence scores only valid edge masks (`EdgeMask.IsValidFor`): every kept neuron
  keeps an input and an output edge, and every input keeps an edge. The Boolean folder allows every
  edge mask. Its minimal perfect `biasMask` translates to a mask that is valid for no
  node set (`biasMask_not_valid`).
* The activation, the read-out and the bit values are the same functions under different names
  (`relu_eq`, `outBit_eq`, `bitVal_eq`).

**No margin.** Neither folder asks for a margin. A logit of exactly `0` reads as the bit `0`, so a
mask can be perfect, and score `1`, with its logit on the decision boundary at a corner. Existence
results read through this bridge inherit that weakness. Lower bounds and impossibility results hold
for every stricter notion.

## Main declarations

* `toNet`, `ofNet`, `toPoint`, `toEdgeMask`, `ofEdgeMask`: the dictionary.
* `mask_toNet`, `logit_mask_toNet`, `outBit_mask_toNet`: masking commutes with the translation.
* `observationalScore_eq_one_iff`, `edgePerfect_iff_observationalScore_eq_one`,
  `perfect_iff_observationalScore_eq_one`, `nodeIdentifiable_iff_existsUnique_score_one`.
* Transported corollaries: `card_le_of_score_eq_one` (a subcircuit with score `1` keeps at least
  `w*(g)` output edges), `outEdge_of_score_eq_one` (all of them at width `w*(g)`),
  `edges_eq_full_of_score_eq_one` (in a two-neuron XOR network only the full
  edge mask scores `1`), `xorNet_edgeVariants` (the sequence's edge variants, read as Boolean
  edge masks).
* `offCorner_counterexample`, `biasMask_not_valid`: where the two folders differ.
-/

namespace Bridges.WhichCircuitBoolean

open BooleanCircuits

/-! ## The shared primitives -/

/-- The two ReLUs are the same function, `max z 0`. -/
theorem relu_eq : WhichCircuit.relu = Identifiability.relu := rfl

/-- The two read-outs are the same function: a logit gives the bit `1` exactly when it is
positive. -/
theorem outBit_eq : WhichCircuit.outBit = outputBit := rfl

/-- The two encodings of a bit as a number are the same: `1` for `true`, `0` for `false`. -/
theorem bitVal_eq : WhichCircuit.bitVal = bitValue := rfl

/-! ## Inputs -/

/-- The real point `(x₀, x₁)` of an input of bits, a corner of the unit square. -/
def toPoint (x : Input) : Fin 2 → ℝ := fun j ↦ bitValue (x j)

/-- The input of bits `![p, q]` for a pair `(p, q)`. -/
def ofPair (b : Bool × Bool) : Input := ![b.1, b.2]

/-- The sequence's canonical input of a pair is the real point of the same bits. -/
theorem canonicalInput_eq_toPoint (b : Bool × Bool) :
    WhichCircuit.canonicalInput b = toPoint (ofPair b) := by
  funext j
  fin_cases j <;> rfl

/-- A statement holds for every pair, read as an input, exactly when it holds for every input. -/
theorem forall_ofPair_iff {P : Input → Prop} : (∀ b, P (ofPair b)) ↔ ∀ x, P x := by
  refine ⟨fun h x ↦ ?_, fun h b ↦ h _⟩
  have hx : x = ofPair (x 0, x 1) := by
    funext j
    fin_cases j <;> rfl
  rw [hx]
  exact h _

/-! ## Networks -/

variable {w : ℕ}

/-- **A Boolean network as a sequence network.** The weights and biases are the same, and the
activation `σ` becomes the network's `act` field. -/
def toNet (σ : ℝ → ℝ) (N : OneLayerNet w) : WhichCircuit.OneHiddenNet (Fin 2) (Fin w) :=
  ⟨N.inWeight, N.inBias, N.outWeight, N.outBias, σ⟩

/-- **A sequence network on two inputs as a Boolean network.** Its activation is `net.act`. -/
def ofNet (net : WhichCircuit.OneHiddenNet (Fin 2) (Fin w)) : OneLayerNet w :=
  ⟨net.inWeight, net.inBias, net.outWeight, net.outBias⟩

/-- Translating a Boolean network and back gives it back. -/
@[simp] theorem ofNet_toNet (σ : ℝ → ℝ) (N : OneLayerNet w) : ofNet (toNet σ N) = N := rfl

/-- Translating a sequence network and back, with its own activation, gives it back. -/
@[simp] theorem toNet_ofNet (net : WhichCircuit.OneHiddenNet (Fin 2) (Fin w)) :
    toNet net.act (ofNet net) = net := rfl

/-- **The logits agree on the corners.** The sequence network computes, at the real point of `x`,
the logit of the Boolean network with every neuron kept. -/
theorem logit_toNet (σ : ℝ → ℝ) (N : OneLayerNet w) (x : Input) :
    (toNet σ N).logit (toPoint x) = N.logit σ Finset.univ x := rfl

/-! ## Masks -/

/-- **A Boolean edge mask as a sequence edge mask.** Same input edges; an output edge exactly at
the neurons of `keepOut`. -/
def toEdgeMask (m : EdgeMask w) : WhichCircuit.EdgeMask (Fin 2) (Fin w) :=
  ⟨m.keepIn, fun i ↦ decide (i ∈ m.keepOut)⟩

/-- **A sequence edge mask as a Boolean edge mask.** `keepOut` is the set of neurons whose output
edge is kept. -/
def ofEdgeMask (e : WhichCircuit.EdgeMask (Fin 2) (Fin w)) : EdgeMask w :=
  ⟨e.inEdge, Finset.univ.filter fun i ↦ e.outEdge i = true⟩

/-- Translating a Boolean edge mask and back gives it back. -/
@[simp] theorem ofEdgeMask_toEdgeMask (m : EdgeMask w) : ofEdgeMask (toEdgeMask m) = m := by
  ext i j
  · rfl
  · simp [ofEdgeMask, toEdgeMask]

/-- Translating a sequence edge mask and back gives it back. -/
@[simp] theorem toEdgeMask_ofEdgeMask (e : WhichCircuit.EdgeMask (Fin 2) (Fin w)) :
    toEdgeMask (ofEdgeMask e) = e := by
  cases e
  simp [ofEdgeMask, toEdgeMask]

/-- The network with the output weight of every neuron outside `M` set to `0`. This is how the
sequence removes a neuron. -/
def zeroOutside (N : OneLayerNet w) (M : Finset (Fin w)) : OneLayerNet w :=
  { N with outWeight := fun i ↦ if i ∈ M then N.outWeight i else 0 }

/-- **Zeroing an output weight is dropping the neuron.** With every neuron kept, the network
`zeroOutside N M` has the logit of `N` masked to `M`. -/
theorem logit_zeroOutside (σ : ℝ → ℝ) (N : OneLayerNet w) (M : Finset (Fin w)) (x : Input) :
    (zeroOutside N M).logit σ Finset.univ x = N.logit σ M x := by
  simp only [OneLayerNet.logit, OneLayerNet.contribution, zeroOutside, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  rfl

/-- **Masking commutes with the translation.** Masking the translated network with the
translated edge mask is translating the Boolean network whose input edges are restricted to
`keepIn` and whose output weights are zeroed outside `keepOut`. -/
theorem mask_toNet (σ : ℝ → ℝ) (N : OneLayerNet w) (m : EdgeMask w) :
    (toNet σ N).mask (toEdgeMask m) = toNet σ (zeroOutside (N.restrict m.keepIn) m.keepOut) := by
  simp only [WhichCircuit.OneHiddenNet.mask, toNet, toEdgeMask, zeroOutside,
    OneLayerNet.restrict, decide_eq_true_eq]
  congr

/-- **The logits of a masked network agree on the corners.** The masked sequence network computes
the logit of the Boolean edge mask: input edges restricted to `keepIn`, neurons of `keepOut`. -/
theorem logit_mask_toNet (σ : ℝ → ℝ) (N : OneLayerNet w) (m : EdgeMask w) (x : Input) :
    ((toNet σ N).mask (toEdgeMask m)).logit (toPoint x) =
      (N.restrict m.keepIn).logit σ m.keepOut x := by
  rw [mask_toNet, logit_toNet, logit_zeroOutside]

/-- **The output bits of a masked network agree on every input.** -/
theorem outBit_mask_toNet (σ : ℝ → ℝ) (N : OneLayerNet w) (m : EdgeMask w) (x : Input) :
    WhichCircuit.outBit (((toNet σ N).mask (toEdgeMask m)).logit (toPoint x)) =
      outputBit ((N.restrict m.keepIn).logit σ m.keepOut x) := by
  rw [logit_mask_toNet, outBit_eq]

/-- A node mask `M` is the edge mask that keeps every input edge and the output edges of `M`.
Masking with it gives the node-masked logit. -/
theorem logit_mask_ofNodes (σ : ℝ → ℝ) (N : OneLayerNet w) (M : Finset (Fin w)) (x : Input) :
    ((toNet σ N).mask (toEdgeMask (EdgeMask.ofNodes M))).logit (toPoint x) = N.logit σ M x := by
  rw [logit_mask_toNet]
  simp [EdgeMask.ofNodes]

/-! ## Perfect masks are the masks with observational score `1` -/

/-- The gate a Boolean network computes with every neuron kept. -/
noncomputable def fullGate (σ : ℝ → ℝ) (N : OneLayerNet w) : Gate :=
  fun x ↦ outputBit (N.logit σ Finset.univ x)

/-- A network computes `g` with every neuron kept exactly when `g` is its full gate. -/
theorem perfect_univ_iff_fullGate (σ : ℝ → ℝ) (N : OneLayerNet w) (g : Gate) :
    N.Perfect σ Finset.univ g ↔ fullGate σ N = g := by
  rw [funext_iff]
  exact forall_congr' fun x ↦ Iff.rfl

/-- **Observational score `1` is Boolean perfection for the full gate.** A subcircuit of a
sequence network on two inputs has observational score `1` on the canonical inputs exactly when
its edge mask, read as a Boolean edge mask, is perfect for the gate the full network computes. -/
theorem observationalScore_eq_one_iff (net : WhichCircuit.OneHiddenNet (Fin 2) (Fin w))
    (sc : WhichCircuit.Subcircuit (Fin 2) (Fin w)) :
    WhichCircuit.observationalScore net sc WhichCircuit.canonicalInputs = 1 ↔
      (ofNet net).EdgePerfect net.act (ofEdgeMask sc.edges) (fullGate net.act (ofNet net)) := by
  have hmask : net.mask sc.edges = (toNet net.act (ofNet net)).mask
      (toEdgeMask (ofEdgeMask sc.edges)) := by rw [toNet_ofNet, toEdgeMask_ofEdgeMask]
  rw [WhichCircuit.observationalScore, WhichCircuit.agreement_canonicalInputs,
    WhichCircuit.agreement_eq_one_iff Finset.univ_nonempty]
  simp only [Finset.mem_univ, forall_const, Function.comp, canonicalInput_eq_toPoint]
  rw [OneLayerNet.EdgePerfect, OneLayerNet.Perfect, ← forall_ofPair_iff]
  refine forall_congr' fun b ↦ ?_
  rw [hmask, outBit_mask_toNet]
  exact eq_comm

/-- **A Boolean perfect edge mask is one whose observational score is `1`.** Let the full network
compute `g`, and let `S` be any node set. An edge mask `m` is perfect for `g` exactly when the
subcircuit `(S, toEdgeMask m)` has observational score `1` on the canonical inputs. The node set
plays no role, because the observational score reads only edges. -/
theorem edgePerfect_iff_observationalScore_eq_one {σ : ℝ → ℝ} {N : OneLayerNet w} {g : Gate}
    (hN : N.Perfect σ Finset.univ g) (m : EdgeMask w) (S : Finset (Fin w)) :
    N.EdgePerfect σ m g ↔
      WhichCircuit.observationalScore (toNet σ N) ⟨S, toEdgeMask m⟩
        WhichCircuit.canonicalInputs = 1 := by
  rw [observationalScore_eq_one_iff]
  change N.EdgePerfect σ m g ↔ N.EdgePerfect σ (ofEdgeMask (toEdgeMask m)) (fullGate σ N)
  rw [ofEdgeMask_toEdgeMask, (perfect_univ_iff_fullGate σ N g).1 hN]

/-- **A Boolean perfect node mask is one whose observational score is `1`**, when the full network
computes `g`. -/
theorem perfect_iff_observationalScore_eq_one {σ : ℝ → ℝ} {N : OneLayerNet w} {g : Gate}
    (hN : N.Perfect σ Finset.univ g) (M : Finset (Fin w)) :
    N.Perfect σ M g ↔
      WhichCircuit.observationalScore (toNet σ N) ⟨M, toEdgeMask (EdgeMask.ofNodes M)⟩
        WhichCircuit.canonicalInputs = 1 := by
  rw [← edgePerfect_iff_observationalScore_eq_one hN, OneLayerNet.edgePerfect_ofNodes]

/-- **Node identifiability is "exactly one node mask scores `1`".** When the full network computes
`g`, it is node identifiable for `g` exactly when one node mask, run as a subcircuit with all its
edges, has observational score `1` on the canonical inputs. -/
theorem nodeIdentifiable_iff_existsUnique_score_one {σ : ℝ → ℝ} {N : OneLayerNet w} {g : Gate}
    (hN : N.Perfect σ Finset.univ g) :
    N.NodeIdentifiable σ g ↔
      ∃! M : Finset (Fin w), WhichCircuit.observationalScore (toNet σ N)
        ⟨M, toEdgeMask (EdgeMask.ofNodes M)⟩ WhichCircuit.canonicalInputs = 1 := by
  simp only [OneLayerNet.NodeIdentifiable, ← perfect_iff_observationalScore_eq_one hN]

/-! ## Transported corollaries -/

/-- The full network of a sequence network computes `g` on the canonical inputs. -/
def ComputesOnCorners (net : WhichCircuit.OneHiddenNet (Fin 2) (Fin w)) (g : Gate) : Prop :=
  ∀ b, WhichCircuit.outBit (net.logit (WhichCircuit.canonicalInput b)) = g (ofPair b)

/-- A sequence network computes `g` on the canonical inputs exactly when its Boolean translation
computes `g` with every neuron kept. -/
theorem computesOnCorners_iff (net : WhichCircuit.OneHiddenNet (Fin 2) (Fin w)) (g : Gate) :
    ComputesOnCorners net g ↔ (ofNet net).Perfect net.act Finset.univ g := by
  rw [OneLayerNet.Perfect, ← forall_ofPair_iff]
  refine forall_congr' fun b ↦ ?_
  rw [canonicalInput_eq_toPoint, ← toNet_ofNet net, logit_toNet, outBit_eq]
  rfl

/-- A subcircuit with observational score `1` of a network that computes `g` is a Boolean perfect
edge mask for `g`. -/
theorem edgePerfect_of_score_eq_one {net : WhichCircuit.OneHiddenNet (Fin 2) (Fin w)} {g : Gate}
    (hnet : ComputesOnCorners net g) {sc : WhichCircuit.Subcircuit (Fin 2) (Fin w)}
    (hsc : WhichCircuit.observationalScore net sc WhichCircuit.canonicalInputs = 1) :
    (ofNet net).EdgePerfect net.act (ofEdgeMask sc.edges) g := by
  have hfull := (perfect_univ_iff_fullGate _ _ g).1 ((computesOnCorners_iff net g).1 hnet)
  rw [← hfull]
  exact (observationalScore_eq_one_iff net sc).1 hsc

/-- **A subcircuit with score `1` keeps at least `w*(g)` output edges.** This is
`OneLayerNet.widthBound_le_card` read through the bridge. Let a sequence network with a monotone
activation compute `g` on the canonical inputs. A subcircuit whose observational score on them is
`1` keeps the output edges of at least `w*(g)` neurons: zero for a constant, one for another
threshold gate, two for XOR and XNOR. -/
theorem card_le_of_score_eq_one {net : WhichCircuit.OneHiddenNet (Fin 2) (Fin w)} {g : Gate}
    (hσ : Monotone net.act) (hnet : ComputesOnCorners net g)
    {sc : WhichCircuit.Subcircuit (Fin 2) (Fin w)}
    (hsc : WhichCircuit.observationalScore net sc WhichCircuit.canonicalInputs = 1) :
    widthBound g ≤ (Finset.univ.filter fun i ↦ sc.edges.outEdge i = true).card :=
  ((ofNet net).restrict sc.edges.inEdge).widthBound_le_card hσ
    (edgePerfect_of_score_eq_one hnet hsc)

/-- **At minimal width only subcircuits keeping every output edge score `1`.** In a network of
width `w*(g)` with a monotone activation that computes `g` on the canonical inputs, a subcircuit
with observational score `1` keeps the output edge of every neuron. -/
theorem outEdge_of_score_eq_one {g : Gate} (hw : w = widthBound g)
    {net : WhichCircuit.OneHiddenNet (Fin 2) (Fin w)} (hσ : Monotone net.act)
    (hnet : ComputesOnCorners net g) {sc : WhichCircuit.Subcircuit (Fin 2) (Fin w)}
    (hsc : WhichCircuit.observationalScore net sc WhichCircuit.canonicalInputs = 1)
    (i : Fin w) : sc.edges.outEdge i = true := by
  have hle := card_le_of_score_eq_one hσ hnet hsc
  have huniv : (Finset.univ.filter fun i ↦ sc.edges.outEdge i = true) = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa [← hw] using hle))
  have hi : i ∈ Finset.univ.filter fun i ↦ sc.edges.outEdge i = true := by
    rw [huniv]
    exact Finset.mem_univ i
  exact (Finset.mem_filter.1 hi).2

/-- The sequence edge mask that keeps every edge. -/
def fullEdges : WhichCircuit.EdgeMask (Fin 2) (Fin w) := ⟨fun _ _ ↦ true, fun _ ↦ true⟩

/-- **In a two-neuron XOR network only the full edge mask scores `1`.** This is
`OneLayerNet.edgePerfect_eq_full_of_width_two` read through the bridge. Let a sequence network with
two hidden neurons and a monotone activation compute XOR or XNOR on the canonical inputs. Every
subcircuit whose observational score on them is `1` keeps every edge. -/
theorem edges_eq_full_of_score_eq_one {net : WhichCircuit.OneHiddenNet (Fin 2) (Fin 2)}
    {g : Gate} (hσ : Monotone net.act) (hg : IsXorLike g) (hnet : ComputesOnCorners net g)
    {sc : WhichCircuit.Subcircuit (Fin 2) (Fin 2)}
    (hsc : WhichCircuit.observationalScore net sc WhichCircuit.canonicalInputs = 1) :
    sc.edges = fullEdges := by
  have hfull := (ofNet net).edgePerfect_eq_full_of_width_two hσ hg
    (edgePerfect_of_score_eq_one hnet hsc)
  have h := congrArg toEdgeMask hfull
  rw [toEdgeMask_ofEdgeMask] at h
  rw [h]
  simp only [toEdgeMask, EdgeMask.full, fullEdges, Finset.mem_univ, decide_true]

/-- **Sanity check of the hypotheses.** The ReLU network `xorReluNet` of the Boolean folder, run as
a sequence network, has a monotone activation, computes XOR on the canonical inputs, and its full
edge mask scores `1`. Its width is `2 = w*(XOR)`. So `card_le_of_score_eq_one`,
`outEdge_of_score_eq_one` and `edges_eq_full_of_score_eq_one` apply to it. -/
theorem xorReluNet_hypotheses :
    Monotone (toNet Identifiability.relu xorReluNet).act ∧ 2 = widthBound xorGate ∧
      ComputesOnCorners (toNet Identifiability.relu xorReluNet) xorGate ∧
      WhichCircuit.observationalScore (toNet Identifiability.relu xorReluNet)
        ⟨Finset.univ, fullEdges⟩ WhichCircuit.canonicalInputs = 1 := by
  refine ⟨relu_monotone, widthBound_xor.symm, (computesOnCorners_iff _ _).2 xorReluNet_perfect,
    ?_⟩
  have h := (edgePerfect_iff_observationalScore_eq_one xorReluNet_perfect (EdgeMask.full 2)
    Finset.univ).1 (by simpa [OneLayerNet.EdgePerfect, EdgeMask.full] using xorReluNet_perfect)
  simpa [toEdgeMask, EdgeMask.full, fullEdges] using h

/-- **The sequence's edge variants, read as Boolean edge masks.** The sequence's `xorNet`
(width three) translates to a Boolean ReLU network that computes XOR. Its all-edges variant is a
Boolean perfect edge mask for XOR and its cut variant is not. We derive both from the observational
scores `1` and `3/4` of `WhichCircuit.edgeVariants_observational`. -/
theorem xorNet_edgeVariants :
    (ofNet WhichCircuit.xorNet).Perfect Identifiability.relu Finset.univ xorGate ∧
      (ofNet WhichCircuit.xorNet).EdgePerfect Identifiability.relu
        (ofEdgeMask WhichCircuit.allEdges) xorGate ∧
      ¬ (ofNet WhichCircuit.xorNet).EdgePerfect Identifiability.relu
        (ofEdgeMask WhichCircuit.cutEdges) xorGate := by
  have hcorners : ComputesOnCorners WhichCircuit.xorNet xorGate := fun b ↦ by
    rw [WhichCircuit.xorNet_outBit]
    rfl
  have hfull := (computesOnCorners_iff _ _).1 hcorners
  have hall := (edgePerfect_iff_observationalScore_eq_one hfull
    (ofEdgeMask WhichCircuit.allEdges) WhichCircuit.xorMask).2
  have hcut := (edgePerfect_iff_observationalScore_eq_one hfull
    (ofEdgeMask WhichCircuit.cutEdges) WhichCircuit.xorMask).1
  simp only [toEdgeMask_ofEdgeMask] at hall hcut
  have hscores := WhichCircuit.edgeVariants_observational
  refine ⟨hfull, hall hscores.1, fun hp ↦ ?_⟩
  have h := hscores.2.symm.trans (hcut hp)
  norm_num at h

/-! ## Where the two folders differ -/

/-- A width-one network. With the ReLU its neuron is `relu(x₀ - 1)`, which is `0` on every corner.
Its output weight is `1` and its output bias `0`. -/
noncomputable def offCornerNet : OneLayerNet 1 :=
  ⟨fun _ ↦ ![1, 0], fun _ ↦ -1, fun _ ↦ 1, 0⟩

/-- The real point `(2, 0)`, off the corners of the unit square. -/
def offCornerPoint : Fin 2 → ℝ := ![2, 0]

/-- **Boolean perfection only sees the corners.** The empty node mask of `offCornerNet` is a
Boolean perfect mask for the gate the full network computes (the constant `0`), and its
observational score on the canonical inputs is `1`. On the one-point domain `{(2, 0)}` its
observational score is `0`: there the neuron fires and the full network outputs `1`. -/
theorem offCorner_counterexample :
    offCornerNet.Perfect Identifiability.relu ∅ (fullGate Identifiability.relu offCornerNet) ∧
      WhichCircuit.observationalScore (toNet Identifiability.relu offCornerNet)
        ⟨∅, toEdgeMask (EdgeMask.ofNodes ∅)⟩ WhichCircuit.canonicalInputs = 1 ∧
      WhichCircuit.observationalScore (toNet Identifiability.relu offCornerNet)
        ⟨∅, toEdgeMask (EdgeMask.ofNodes ∅)⟩ {offCornerPoint} = 0 := by
  have hperfect : offCornerNet.Perfect Identifiability.relu ∅
      (fullGate Identifiability.relu offCornerNet) := by
    unfold OneLayerNet.Perfect fullGate
    rw [Input.forall_iff]
    norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq, offCornerNet,
      Identifiability.relu, outputBit]
  have hfull : offCornerNet.Perfect Identifiability.relu Finset.univ
      (fullGate Identifiability.relu offCornerNet) :=
    (perfect_univ_iff_fullGate _ _ _).2 rfl
  refine ⟨hperfect, (perfect_iff_observationalScore_eq_one hfull ∅).1 hperfect, ?_⟩
  simp only [WhichCircuit.observationalScore, WhichCircuit.agreement, Finset.sum_singleton,
    WhichCircuit.uniformWeight]
  norm_num [WhichCircuit.OneHiddenNet.logit, WhichCircuit.OneHiddenNet.readout,
    WhichCircuit.OneHiddenNet.hidden, WhichCircuit.OneHiddenNet.mask, toNet, toEdgeMask,
    EdgeMask.ofNodes, offCornerNet, offCornerPoint, WhichCircuit.outBit, Identifiability.relu]

/-- **A Boolean minimal perfect edge mask that the sequence never scores.** The Boolean folder's
`biasMask` keeps neuron `2` (the third neuron, counting from `0`) with both input edges cut
(`biasMask_minimalEdgePerfect`). Its translation is a valid edge mask for no node set `S`. Validity
puts every neuron with an output edge in `S`, and it asks every neuron of `S` to keep an input edge.
Neuron `2` keeps its output edge but no input edge. -/
theorem biasMask_not_valid (S : Finset (Fin 3)) : ¬ (toEdgeMask biasMask).IsValidFor S := by
  -- `hout`: the output edges are exactly at `S`. `hin`: every neuron of `S` keeps an input edge.
  rintro ⟨-, -, hout, hin, -⟩
  have h2 : (2 : Fin 3) ∈ S := (hout 2).1 (by simp [toEdgeMask, biasMask])
  obtain ⟨j, hj⟩ := hin 2 h2
  simp [toEdgeMask, biasMask] at hj

end Bridges.WhichCircuitBoolean
