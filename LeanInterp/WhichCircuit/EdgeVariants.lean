import LeanInterp.WhichCircuit.XorNet
import LeanInterp.WhichCircuit.Granularity

/-!
# Edge variants get identical counterfactual scores by construction (post 4)

Two subcircuits are **edge variants** when they share a node mask but keep different edges
(`Subcircuit` in `Net.lean`). Post 4 reports that "all edge variants score the same for node mask
#34". It reads this as a sign that methods working on activations, rather than on weights, may be
unable to tell such subcircuits apart. In the code, the counterfactual scores patch the
**full** model on the neurons of the node mask. The edges of the subcircuit never enter. Every edge
variant of a node mask therefore gets the same counterfactual scores, whatever it computes. The
observation follows from the definition. It says nothing about the network.

We prove the definitional fact (`Subcircuit.cfScores_eq_of_nodes_eq`) and give a witness on the
XOR network of `XorNet.lean`. Its all-edges variant computes XOR. Its cut variant, which drops the
edge from input `x₁` to hidden neuron `h₀`, is wrong on `(0, 1)`. Both get the perfect
counterfactual matrix `(1, 1, 1, 1)`.

The observational and interventional scores do run the subcircuit, so they can separate edge
variants. On the same witness both give `1` to the all-edges variant and `3/4` to the cut variant.

## Main declarations

* `Subcircuit.cfScores_eq_of_nodes_eq`: edge variants have equal counterfactual scores.
* `cfMatrix_eq_ones_of_outWeight`: a node mask that carries the whole readout scores `(1, 1, 1, 1)`.
* `OneHiddenNet.patched_of_outWeight`, `OneHiddenNet.patched_compl_of_outWeight`: patching such a
  node mask, or its complement.
* `xorNet_outBit`, `xorNet_pairs_nonempty`, `agreement_canonicalInputs`: facts about the witness.
* `allVariant_perfect`, `cutVariant_not_perfect`, `edgeVariants_cfScores`: the witness.
* `edgeVariants_observational`, `edgeVariants_inCircuit`, `edgeVariants_outCircuit`: the other
  scores separate the two variants.
-/

namespace WhichCircuit

variable {I N : Type*} [Fintype I] [Fintype N] [DecidableEq N]

/-- **Edge variants have equal counterfactual scores.** Two subcircuits with the same node mask
get the same counterfactual matrix on every set of pairs, whatever their edges. -/
theorem Subcircuit.cfScores_eq_of_nodes_eq (net : OneHiddenNet I N) {sc₁ sc₂ : Subcircuit I N}
    (h : sc₁.nodes = sc₂.nodes) (P : Finset ((I → ℝ) × (I → ℝ))) :
    sc₁.cfScores net P = sc₂.cfScores net P := by
  simp only [Subcircuit.cfScores, h]

/-- If every out-of-circuit neuron has output weight `0`, the in-circuit neurons carry the whole
readout. Patching them with `src` gives the logit of `src`. -/
theorem OneHiddenNet.patched_of_outWeight (net : OneHiddenNet I N) {S : Finset N}
    (hw : ∀ n ∉ S, net.outWeight n = 0) (src base : I → ℝ) :
    net.toOneHidden.toPatchModel.patched S src base = net.logit src := by
  simp only [OneHiddenModel.toPatchModel, OneHiddenNet.toOneHidden, OneHiddenNet.logit,
    OneHiddenNet.readout, merge]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : n ∈ S
  · simp [hn]
  · simp [hn, hw n hn]

/-- If every out-of-circuit neuron has output weight `0`, patching only out-of-circuit neurons
changes nothing. -/
theorem OneHiddenNet.patched_compl_of_outWeight (net : OneHiddenNet I N) {S : Finset N}
    (hw : ∀ n ∉ S, net.outWeight n = 0) (src base : I → ℝ) :
    net.toOneHidden.toPatchModel.patched Sᶜ src base = net.logit base := by
  -- Patching `Sᶜ` from `src` over `base` is patching `S` from `base` over `src`.
  have h := net.patched_of_outWeight hw base src
  simp only [OneHiddenModel.toPatchModel, merge_compl] at h ⊢
  exact h

/-- **A node mask that carries the whole readout scores `(1, 1, 1, 1)`.** If every out-of-circuit
neuron has output weight `0`, both sides of the mask are nonempty, and the pair set is nonempty
with different bits on every pair, all four counterfactual means are `1`. The edges of any
subcircuit with this node mask play no role. -/
theorem cfMatrix_eq_ones_of_outWeight (net : OneHiddenNet I N) {S : Finset N}
    (hw : ∀ n ∉ S, net.outWeight n = 0) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    {P : Finset ((I → ℝ) × (I → ℝ))} (hP : P.Nonempty)
    (hbits : ∀ p ∈ P, outBit (net.logit p.1) ≠ outBit (net.logit p.2)) :
    cfMatrix net.toOneHidden.toPatchModel S P = ⟨1, 1, 1, 1⟩ := by
  simp only [cfMatrix, CfMatrix.mk.injEq]
  refine ⟨meanScore_const hS hP fun p hp => ?_, meanScore_const hS hP fun p hp => ?_,
    meanScore_const hSc hP fun p hp => ?_, meanScore_const hSc hP fun p hp => ?_⟩
  · rw [sufficiency_eq_ite _ _ (hbits p hp), net.patched_of_outWeight hw]
    exact ite_eq_left rfl
  · rw [necessity_eq_ite _ _ (hbits p hp), net.patched_of_outWeight hw]
    exact ite_eq_left rfl
  · rw [completeness_eq_ite _ _ (hbits p hp), net.patched_compl_of_outWeight hw]
    exact ite_eq_left rfl
  · rw [independence_eq_ite _ _ (hbits p hp), net.patched_compl_of_outWeight hw]
    exact ite_eq_left rfl

/-! ### The witness on the XOR network -/

/-- The XOR network outputs XOR on the canonical inputs. -/
theorem xorNet_outBit (b : Bool × Bool) :
    outBit (xorNet.logit (canonicalInput b)) = xor b.1 b.2 := by
  obtain ⟨b1, b2⟩ := b
  cases b1 <;> cases b2 <;> norm_num [xorNet_logit, canonicalInput, bitVal, relu, outBit]

/-- **The all-edges variant is perfect**: it matches the full network everywhere, so it computes
XOR on the canonical inputs. -/
theorem allVariant_perfect (b : Bool × Bool) :
    outBit ((xorNet.mask allVariant.edges).logit (canonicalInput b)) = xor b.1 b.2 := by
  rw [allVariant_logit, xorNet_outBit]

/-- **The cut variant is not perfect**: on the input `(0, 1)` it outputs `0`, while XOR and the
full network output `1`. -/
theorem cutVariant_not_perfect :
    outBit ((xorNet.mask cutVariant.edges).logit (canonicalInput (false, true))) = false ∧
      outBit (xorNet.logit (canonicalInput (false, true))) = true := by
  rw [cutVariant_logit, xorNet_outBit]
  norm_num [canonicalInput, bitVal, relu, outBit]

/-- The XOR network has canonical pairs: `(0,0)` and `(0,1)` have different bits. -/
theorem xorNet_pairs_nonempty :
    (canonicalPairs xorNet.toOneHidden.toPatchModel canonicalInputs).Nonempty := by
  have hmem : ∀ b, canonicalInput b ∈ canonicalInputs :=
    fun b => Finset.mem_image_of_mem _ (Finset.mem_univ b)
  refine ⟨(canonicalInput (false, false), canonicalInput (false, true)),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem _, hmem _⟩, ?_⟩⟩
  change outBit (xorNet.logit (canonicalInput (false, false))) ≠
    outBit (xorNet.logit (canonicalInput (false, true)))
  rw [xorNet_outBit, xorNet_outBit]
  decide

/-- **Both edge variants get the perfect counterfactual matrix `(1, 1, 1, 1)`** on the canonical
pairs, although only one of them computes XOR. -/
theorem edgeVariants_cfScores :
    let P := canonicalPairs xorNet.toOneHidden.toPatchModel canonicalInputs
    allVariant.cfScores xorNet P = ⟨1, 1, 1, 1⟩ ∧ cutVariant.cfScores xorNet P = ⟨1, 1, 1, 1⟩ := by
  have hw : ∀ n ∉ xorMask, xorNet.outWeight n = 0 := by
    intro n hn
    fin_cases n <;> simp_all [xorMask, xorNet]
  -- `h₀` is in the node mask and `h₂` is outside it.
  have hones := cfMatrix_eq_ones_of_outWeight xorNet hw ⟨0, by simp [xorMask]⟩
    ⟨2, by simp [xorMask]⟩ xorNet_pairs_nonempty
    (fun p hp => outBit_ne_of_mem_canonicalPairs hp)
  exact ⟨hones, hones⟩

/-! ### The observational and interventional scores separate the variants -/

/-- Agreement on the canonical inputs equals agreement of the composed functions on bit pairs. -/
theorem agreement_canonicalInputs (f g : (Fin 2 → ℝ) → Bool) :
    agreement uniformWeight canonicalInputs f g =
      agreement uniformWeight Finset.univ (f ∘ canonicalInput) (g ∘ canonicalInput) :=
  agreement_image canonicalInput_injective _ f g

/-- **The observational score separates the edge variants**: `1` for the all-edges variant and
`3/4` for the cut variant, on the canonical inputs. -/
theorem edgeVariants_observational :
    observationalScore xorNet allVariant canonicalInputs = 1 ∧
      observationalScore xorNet cutVariant canonicalInputs = 3 / 4 := by
  simp only [observationalScore, agreement_canonicalInputs, agreement_canonical,
    Function.comp, allVariant_logit, cutVariant_logit, xorNet_logit]
  norm_num [canonicalInput, bitVal, relu, outBit]

/-- **The in-circuit interventional score separates the edge variants.** Add any value `a` with
`−1/2 < a ≤ 1/2` to the in-circuit neuron `h₀`. The all-edges variant matches the full network on
all four canonical inputs. The cut variant matches on three. The code samples `v ∈ [−1/4, 1/4]`
and adds `a = 2v` (see `OneHiddenNet.intervene`). The theorem covers every such `a` except
`a = −1/2`. -/
theorem edgeVariants_inCircuit {a : ℝ} (ha₁ : -1 / 2 < a) (ha₂ : a ≤ 1 / 2) :
    inCircuitScore xorNet allVariant 0 a canonicalInputs = 1 ∧
      inCircuitScore xorNet cutVariant 0 a canonicalInputs = 3 / 4 := by
  -- On `(0, 1)` the full logit is `a + 1/2` and the cut logit `a − 1/2`; the bounds on `a`
  -- fix both signs. On the other inputs the bounds keep the sign of the unintervened logit.
  have hfull : (fun x => outBit (xorNet.intervene 0 a x)) ∘ canonicalInput = xorGen := by
    funext ⟨b1, b2⟩
    cases b1 <;> cases b2 <;>
      simp [xorNet_intervene_zero, canonicalInput, bitVal, relu, outBit, xorGen] <;> linarith
  have hall : (fun x => outBit ((xorNet.mask allVariant.edges).intervene 0 a x)) ∘
      canonicalInput = xorGen := by
    simp only [allVariant_intervene_zero]
    exact hfull
  have hcut : (fun x => outBit ((xorNet.mask cutVariant.edges).intervene 0 a x)) ∘
      canonicalInput = fun b => b.1 && !b.2 := by
    funext ⟨b1, b2⟩
    cases b1 <;> cases b2 <;>
      simp [cutVariant_intervene_zero, canonicalInput, bitVal, relu, outBit] <;> linarith
  simp only [inCircuitScore, agreement_canonicalInputs, hfull, hall, hcut, agreement_canonical]
  norm_num [xorGen]

/-- **The out-of-circuit interventional score separates the edge variants.** Add any value `a` to
the out-of-circuit neuron `h₂`. The full network does not change, so the score is the match rate
of the unintervened subcircuit: `1` for the all-edges variant, `3/4` for the cut variant. -/
theorem edgeVariants_outCircuit (a : ℝ) :
    outCircuitScore xorNet allVariant 2 a canonicalInputs = 1 ∧
      outCircuitScore xorNet cutVariant 2 a canonicalInputs = 3 / 4 := by
  simp only [outCircuitScore, xorNet_intervene_two]
  exact edgeVariants_observational

end WhichCircuit
