import LeanInterp.Bridges.WhichCircuitBoolean
import LeanInterp.Identifiability

/-!
# Bridge: the sequence's non-identifiability results as Méloux et al.'s non-identifiability

Méloux, Maniu, Portet and Peyrard call an interpretability criterion **identifiable** when at most
one explanation meets it (`Identifiability.Identifiable`, Section 2.4). Here an explanation is a
subcircuit. Two explanations that both meet a criterion but differ make it non-identifiable; the
paper calls them **incompatible**. Their first criterion asks for a circuit with zero **circuit
error** on the data (Definition 4): the circuit's output agrees with the full network's on every
observed input. The sequence "Which Circuit is it?" (`LeanInterp/WhichCircuit/`) and the Boolean
circuits study (`LeanInterp/BooleanCircuits/`) prove non-identifiability results of the same shape
with their own definitions. This file states them with Méloux's.

**The dictionary.** The sequence's **observational score** of a subcircuit on a finite set of
inputs is the fraction of inputs on which its output bit matches the full network's. It is `1`
minus Méloux's circuit error of the subcircuit's output bits against the full network's
(`observationalScore_eq_one_sub_circuitError`). A subcircuit is **valid** when its edge mask is one
the study enumerates (`WhichCircuit.EdgeMask.IsValidFor`). A valid subcircuit with zero circuit
error on `D` (`ZeroErrorOn`) is one with observational score `1` on `D`. In the Boolean study a
node mask is **perfect** for a gate `g` when its output bit equals `g` on all four bit pairs, and a
network is **node identifiable** when exactly one node mask is perfect. Node identifiability is
"some node mask is perfect, and the criterion 'perfect' is identifiable"
(`nodeIdentifiable_iff_identifiable`).

**The instances.**
* Post 2, "there's always a larger one": for every finite nonempty set `D` of inputs, some ReLU
  network has two valid subcircuits with zero circuit error on `D` that disagree at a point outside
  `D` (`exists_incompatible_zeroError`). So zero circuit error on `D` is not identifiable
  (`zeroErrorOn_not_identifiable`). For every finite set of observations, some network has a
  subcircuit that those observations do not pin down. The witness network is built after `D`, and
  its neurons are dead on `D`, so it says nothing about the circuit of a fixed network with live
  neurons (`WhichCircuit/Domain.lean`).
* Post 4, edge variants: a criterion on the counterfactual scores cannot separate two valid edge
  masks of one node mask (`not_identifiable_cfScores_of_edgeVariants`). On the XOR network the
  criterion "matrix `(1, 1, 1, 1)`" is not identifiable, although only one of the two variants has
  zero circuit error on the canonical inputs (`xorNet_cfCriterion_not_identifiable`).
* The Boolean study's `dupNet`, an XOR network of width `3` with a duplicated neuron, with the
  ReLU: the criterion "perfect for XOR" on node masks is not
  identifiable (`dupNet_not_identifiable`). Read in the sequence's terms, two node masks of the
  translated network have zero circuit error on the canonical inputs
  (`dupNet_zeroError_not_identifiable`).

## Main declarations

* `observationalScore_eq_one_sub_circuitError`, `ZeroErrorOn`, `zeroErrorOn_iff_observationalScore`,
  `zeroErrorOn_iff`.
* `exists_incompatible_zeroError`, `zeroErrorOn_not_identifiable`,
  `zeroErrorOn_not_identifiable_canonical`.
* `not_identifiable_cfScores_of_edgeVariants`, `xorNet_cfCriterion_not_identifiable`.
* `nodeIdentifiable_iff_identifiable`, `dupNet_not_identifiable`, `DupNetZeroError`,
  `dupNet_zeroError_not_identifiable`.
-/

namespace Bridges.WhichCircuitCausal

open WhichCircuit
open Identifiability (Identifiable not_identifiable_iff circuitError circuitError_eq_zero_iff)

/-! ## Observational score and circuit error -/

section Dictionary

variable {I N : Type*} [Fintype I] [Fintype N]

/-- **The observational score is `1` minus Méloux's circuit error.** On every finite set of inputs,
the sequence's observational score of a subcircuit is `1` minus the circuit error (Definition 4 of
Méloux et al.) of the subcircuit's output bits against the full network's. The identity also holds
on the empty set: the score is `0` and the error is `1`. -/
theorem observationalScore_eq_one_sub_circuitError (net : OneHiddenNet I N) (sc : Subcircuit I N)
    (D : Finset (I → ℝ)) :
    observationalScore net sc D = 1 - circuitError (fun x ↦ outBit ((net.mask sc.edges).logit x))
      (fun x ↦ outBit (net.logit x)) D := by
  simp only [observationalScore, agreement, uniformWeight, circuitError, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  rw [sub_sub_cancel, one_div, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  -- The two indicators test the same equation in opposite orders.
  by_cases h : outBit ((net.mask sc.edges).logit x) = outBit (net.logit x)
  · simp [h]
  · simp [h, Ne.symm h]

/-- **Méloux's circuit criterion for the sequence's subcircuits**: a subcircuit with a valid edge
mask whose output bits have zero circuit error against the full network on `D`. -/
def ZeroErrorOn (net : OneHiddenNet I N) (D : Finset (I → ℝ)) (sc : Subcircuit I N) : Prop :=
  sc.edges.IsValidFor sc.nodes ∧ circuitError (fun x ↦ outBit ((net.mask sc.edges).logit x))
    (fun x ↦ outBit (net.logit x)) D = 0

/-- Zero circuit error is observational score `1`. -/
theorem zeroErrorOn_iff_observationalScore (net : OneHiddenNet I N) (D : Finset (I → ℝ))
    (sc : Subcircuit I N) :
    ZeroErrorOn net D sc ↔ sc.edges.IsValidFor sc.nodes ∧ observationalScore net sc D = 1 := by
  rw [ZeroErrorOn, observationalScore_eq_one_sub_circuitError, sub_eq_self]

/-- On a nonempty set of inputs, zero circuit error says that the subcircuit's output bit matches
the full network's on every input of the set. -/
theorem zeroErrorOn_iff (net : OneHiddenNet I N) {D : Finset (I → ℝ)} (hD : D.Nonempty)
    (sc : Subcircuit I N) :
    ZeroErrorOn net D sc ↔ sc.edges.IsValidFor sc.nodes ∧
      ∀ x ∈ D, outBit ((net.mask sc.edges).logit x) = outBit (net.logit x) := by
  rw [ZeroErrorOn, circuitError_eq_zero_iff _ _ hD]

end Dictionary

/-! ## Post 2: no finite set of observations identifies the subcircuit -/

section Domain

variable {ι : Type*} [Fintype ι]

/-- **Finding E with Méloux's criterion** (the sequence's post 2: "there's always a larger
domain"). For every finite nonempty set `D` of inputs in `ℝ^ι`,
with `ι` nonempty, there is a ReLU network with two valid subcircuits that both have zero circuit
error on `D`, and a point `p` outside `D` where their output bits differ. The two explanations are
incompatible in Méloux's sense. -/
theorem exists_incompatible_zeroError (i₀ : ι) {D : Finset (ι → ℝ)} (hD : D.Nonempty) :
    ∃ (net : OneHiddenNet ι (Fin 2)) (sc₁ sc₂ : Subcircuit ι (Fin 2)) (p : ι → ℝ),
      net.act = relu ∧ ZeroErrorOn net D sc₁ ∧ ZeroErrorOn net D sc₂ ∧ p ∉ D ∧
        outBit ((net.mask sc₁.edges).logit p) ≠ outBit ((net.mask sc₂.edges).logit p) := by
  obtain ⟨net, sc₁, sc₂, p, hact, hv₁, hv₂, hagree, hp, hdiff⟩ :=
    exists_subcircuits_agree_on_differ_off i₀ D
  refine ⟨net, sc₁, sc₂, p, hact, ?_, ?_, hp, hdiff⟩
  · exact (zeroErrorOn_iff net hD sc₁).2 ⟨hv₁, fun x hx ↦ by rw [(hagree x hx).1]⟩
  · exact (zeroErrorOn_iff net hD sc₂).2 ⟨hv₂, fun x hx ↦ by rw [(hagree x hx).2]⟩

/-- **Zero circuit error on a finite domain is not identifiable.** For every finite nonempty set
`D` of inputs, some ReLU network has two different valid subcircuits with zero circuit error on
`D`. The network depends on `D`, and every logit of it and of both subcircuits is `0` on `D`. So
this is not an answer to Méloux's question (i), "is the circuit unique?", for any given network. -/
theorem zeroErrorOn_not_identifiable (i₀ : ι) {D : Finset (ι → ℝ)} (hD : D.Nonempty) :
    ∃ net : OneHiddenNet ι (Fin 2), net.act = relu ∧ ¬ Identifiable (ZeroErrorOn net D) := by
  obtain ⟨net, sc₁, sc₂, p, hact, h₁, h₂, -, hdiff⟩ := exists_incompatible_zeroError i₀ hD
  refine ⟨net, hact, not_identifiable_iff.2 ⟨sc₁, sc₂, h₁, h₂, fun h ↦ hdiff ?_⟩⟩
  rw [h]

end Domain

/-- **Sanity check: the hypotheses hold on the canonical inputs.** The four corners of the unit
square form a nonempty finite domain, so some ReLU network has two different valid subcircuits
with zero circuit error on them. -/
theorem zeroErrorOn_not_identifiable_canonical :
    ∃ net : OneHiddenNet (Fin 2) (Fin 2), net.act = relu ∧
      ¬ Identifiable (ZeroErrorOn net canonicalInputs) :=
  -- The corner `(0, 0)` is a canonical input.
  zeroErrorOn_not_identifiable 0 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (false, false))⟩

/-! ## Post 4: counterfactual scores cannot separate edge variants -/

section EdgeVariants

variable {I N : Type*} [Fintype I] [Fintype N] [DecidableEq N]

/-- **A counterfactual criterion is not identifiable over edge variants.** Let a node mask `S` have
two different valid edge masks. A criterion that asks for a valid edge mask and a given
counterfactual matrix is met by both or by neither, since the counterfactual scores read only the
node mask. So the criterion met by the first is not identifiable. -/
theorem not_identifiable_cfScores_of_edgeVariants (net : OneHiddenNet I N) {S : Finset N}
    {e₁ e₂ : EdgeMask I N} (h₁ : e₁.IsValidFor S) (h₂ : e₂.IsValidFor S) (hne : e₁ ≠ e₂)
    (P : Finset ((I → ℝ) × (I → ℝ))) :
    ¬ Identifiable fun sc : Subcircuit I N ↦
      sc.edges.IsValidFor sc.nodes ∧
        sc.cfScores net P = (⟨S, e₁⟩ : Subcircuit I N).cfScores net P :=
  not_identifiable_iff.2 ⟨⟨S, e₁⟩, ⟨S, e₂⟩, ⟨h₁, rfl⟩,
    ⟨h₂, Subcircuit.cfScores_eq_of_nodes_eq net rfl P⟩, fun h ↦ hne (congrArg Subcircuit.edges h)⟩

end EdgeVariants

/-- The two edge masks of the XOR witness differ: only the all-edges mask keeps the edge from
`x₁` to `h₀`. -/
theorem allEdges_ne_cutEdges : allEdges ≠ cutEdges := by
  intro h
  have h01 := congrArg (fun e : EdgeMask (Fin 2) (Fin 3) ↦ e.inEdge 0 1) h
  simp [allEdges, cutEdges] at h01

/-- **Sanity check on the XOR network.** The criterion "valid edge mask and counterfactual matrix
`(1, 1, 1, 1)` on the canonical pairs" is not identifiable. Its two witnesses are the sequence's
edge variants. Méloux's circuit criterion on the canonical inputs tells them apart: the all-edges
variant has zero circuit error and the cut variant does not. -/
theorem xorNet_cfCriterion_not_identifiable :
    ¬ Identifiable (fun sc : Subcircuit (Fin 2) (Fin 3) ↦ sc.edges.IsValidFor sc.nodes ∧
        sc.cfScores xorNet (canonicalPairs xorNet.toOneHidden.toPatchModel canonicalInputs) =
          ⟨1, 1, 1, 1⟩) ∧
      ZeroErrorOn xorNet canonicalInputs allVariant ∧
      ¬ ZeroErrorOn xorNet canonicalInputs cutVariant := by
  obtain ⟨hall, -⟩ := edgeVariants_cfScores
  obtain ⟨hobsAll, hobsCut⟩ := edgeVariants_observational
  refine ⟨?_, (zeroErrorOn_iff_observationalScore _ _ _).2 ⟨allEdges_valid, hobsAll⟩, fun h ↦ ?_⟩
  · have h := not_identifiable_cfScores_of_edgeVariants xorNet allEdges_valid cutEdges_valid
      allEdges_ne_cutEdges (canonicalPairs xorNet.toOneHidden.toPatchModel canonicalInputs)
    -- Unfold `allVariant` so that `edgeVariants_cfScores` can rewrite its matrix.
    change ¬ Identifiable fun sc : Subcircuit (Fin 2) (Fin 3) ↦ sc.edges.IsValidFor sc.nodes ∧
      sc.cfScores xorNet _ = allVariant.cfScores xorNet _ at h
    rwa [hall] at h
  · have h1 := ((zeroErrorOn_iff_observationalScore _ _ _).1 h).2
    rw [hobsCut] at h1
    norm_num at h1

/-! ## The Boolean folder: node identifiability is Méloux's identifiability -/

open BooleanCircuits in
/-- **Node identifiability is identifiability of the criterion "perfect".** A Boolean network is
node identifiable for `g` exactly when some node mask is perfect for `g` and the criterion
"perfect for `g`" on node masks is identifiable in Méloux's sense. -/
theorem nodeIdentifiable_iff_identifiable {w : ℕ} (σ : ℝ → ℝ) (Nb : OneLayerNet w) (g : Gate) :
    Nb.NodeIdentifiable σ g ↔ (∃ M, Nb.Perfect σ M g) ∧ Identifiable fun M ↦ Nb.Perfect σ M g := by
  constructor
  · rintro ⟨M, hM, huniq⟩
    exact ⟨⟨M, hM⟩, fun M₁ M₂ h₁ h₂ ↦ (huniq M₁ h₁).trans (huniq M₂ h₂).symm⟩
  · rintro ⟨⟨M, hM⟩, hid⟩
    exact ⟨M, hM, fun M' hM' ↦ hid M' M hM' hM⟩

open BooleanCircuits in
/-- **The duplicated-neuron network is not identifiable in Méloux's sense.** With the ReLU, the
node masks `{0, 1}` and `{0, 2}` of `dupNet` are both perfect for XOR. -/
theorem dupNet_not_identifiable :
    ¬ Identifiable fun M ↦ dupNet.Perfect Identifiability.relu M xorGate :=
  not_identifiable_iff.2 ⟨{0, 1}, {0, 2}, dupNet_perfect_01, dupNet_perfect_02, by decide⟩

open BooleanCircuits WhichCircuitBoolean in
/-- Zero circuit error on the canonical inputs for the node mask `M` of `dupNet`, translated to a
sequence network with the ReLU and run with all the edges of `M`. -/
def DupNetZeroError (M : Finset (Fin 3)) : Prop :=
  circuitError (fun x ↦ outBit (((toNet Identifiability.relu dupNet).mask
      (toEdgeMask (EdgeMask.ofNodes M))).logit x))
    (fun x ↦ outBit ((toNet Identifiability.relu dupNet).logit x)) canonicalInputs = 0

open BooleanCircuits WhichCircuitBoolean in
/-- **The same network in the sequence's terms.** Translate `dupNet` to a sequence network with
the ReLU, and run each node mask with all its edges. The criterion "zero circuit error on the
canonical inputs" on node masks is not identifiable. -/
theorem dupNet_zeroError_not_identifiable : ¬ Identifiable DupNetZeroError := by
  have hcrit : ∀ M : Finset (Fin 3),
      dupNet.Perfect Identifiability.relu M xorGate ↔ DupNetZeroError M := by
    intro M
    rw [DupNetZeroError, perfect_iff_observationalScore_eq_one dupNet_perfect,
      observationalScore_eq_one_sub_circuitError, sub_eq_self]
  simpa only [hcrit] using dupNet_not_identifiable

end Bridges.WhichCircuitCausal
