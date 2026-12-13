import LeanInterp.Bridges.WhichCircuitCausalTwoHidden
import LeanInterp.Bridges.WhichCircuitCausalIIA

/-!
# Bridge: sufficiency is IIA for the input-copy abstraction, with two hidden layers

`WhichCircuitCausalIIA.lean` proves that the sequence's mean sufficiency of a node mask is an
interchange intervention accuracy (IIA) for the input-copy abstraction, on one-hidden-layer
networks. This file proves the same for networks with two hidden layers
(`WhichCircuit.TwoHiddenModel`), with the same hypotheses. As there, the identity holds term by term
because the middle variable copies the input. It restates sufficiency and is not evidence that `S`
computes an intermediate variable of an algorithm.

**The alignment.** The high-level model is again "output = `g`(input)" (`specModel g`), with an
input, a middle variable that copies the input, and an output. A node mask `S` may hold neurons of
both layers. All of them stand for the middle variable (`neuronGroup S`). The input stands for the
input, and the output logit stands for the output bit through its sign. The neurons outside `S`
stand for no high-level variable.

**Why the proof carries over.** By `TwoHidden.solve_interchange`, the network's interchange on the
neurons of `S` ends in the sequence's patched run, which patches the first layer and then the
second. So the low-level output of each aligned interchange is the bit of the patched logit
(`netOut_interchange`). The rest of the one-layer argument reads only this fact and the fact that
patching no neuron leaves the base logit (`meanSufficiency_eq_iiaOn_of_interchange`).

**The results.** Take pairs with different full-model bits, and a `g` that gives each clean input
its full-model bit.
* For every node mask, the mean sufficiency equals the IIA of this alignment on the pairs
  (`meanSufficiency_eq_iiaOn`; `sufficiency_eq_iiaOn` on the canonical pairs).
* The mean sufficiency is `1` exactly when the pair set is nonempty and the high-level model agrees
  with the network at the output on every aligned interchange of the pairs
  (`sufficiency_eq_one_iff_agreesOnInterchanges`).
* On a two-hidden-layer XOR network of the toy study's shape `2 → 3 → 3 → 1` (`xorTwoNet`), a node
  mask with neurons in both layers has IIA `1`, and its complement has IIA `0`
  (`xorTwoNet_iia_mask`, `xorTwoNet_iia_compl`). The mask of first-layer neurons `a₀` and `a₁`
  alone also has IIA `1`, because the recomputed `b₀` carries their values to the output
  (`xorTwoNet_iia_firstMask`). On the sequence's `leakNet`, whose node mask has
  sufficiency `1` and independence `0`, the IIA is `1` (`leakNet_iia`).

As in the one-layer file, `AgreesOnInterchanges` is agreement at the output on the aligned
interchanges of the pairs. It is not Geiger's constructive abstraction (Definition 33), which would
also need a cell map from the activations of `S` back to inputs.

## Main declarations

* `lowSystem`, `neuronGroup`, `lowSystem_patch`, `lowSystem_interchange`, `netOut`,
  `netOut_interchange`, `patched_empty`.
* `circuitIIA`, `meanSufficiency_eq_iiaOn`, `sufficiency_eq_iiaOn`: sufficiency is IIA for the
  input-copy abstraction.
* `AgreesOnInterchanges`, `agreesOnInterchanges_iff`,
  `sufficiency_eq_one_iff_agreesOnInterchanges`, `agreesOnInterchanges_empty_not_perfect`.
* `xorTwoNet`, `xorTwoMask`, `xorTwoNet_iia_mask`, `xorTwoNet_iia_compl`, `xorFirstMask`,
  `xorTwoNet_iia_firstMask`, `leakNet_iia`: the instances.
-/

namespace Bridges.WhichCircuitCausal.TwoHidden

open CausalAbstraction WhichCircuit Identifiability
open Bridges.IdentifiabilityGeiger (toSystem asPartial toSystem_run toSystem_read)

variable {X : Type} {N₁ N₂ : Type*}

/-! ## The network as a Méloux system -/

/-- **The network as a Méloux system**: on the input `x` with some variables forced, solve its
causal model under "input `x`, then the forced values" (`toSystem`). -/
noncomputable def lowSystem [Inhabited X] (M : TwoHiddenModel X N₁ N₂) :
    System X (NetVar N₁ N₂) (NetVal X N₁ N₂) :=
  toSystem (toCausalModel M) inputSetting

/-- The neurons of `S`, in both layers, as a set of variables. It is Méloux's group of neurons for
the middle variable, and Geiger's cell of the middle variable. -/
def neuronGroup (S : Finset (N₁ ⊕ N₂)) : Set (NetVar N₁ N₂) := {v | ∃ n ∈ S, v = neuronVar n}

/-- The input variable is in no group of neurons. -/
@[simp] theorem input_notMem_neuronGroup (S : Finset (N₁ ⊕ N₂)) :
    NetVar.input ∉ neuronGroup S := by
  rintro ⟨n, -, h⟩
  cases n <;> cases h

/-- The output variable is in no group of neurons. -/
@[simp] theorem output_notMem_neuronGroup (S : Finset (N₁ ⊕ N₂)) :
    NetVar.output ∉ neuronGroup S := by
  rintro ⟨n, -, h⟩
  cases n <;> cases h

/-- A first-layer neuron is in the group of `S` exactly when it is in `S`. -/
@[simp] theorem first_mem_neuronGroup (S : Finset (N₁ ⊕ N₂)) (n : N₁) :
    NetVar.first n ∈ neuronGroup S ↔ Sum.inl n ∈ S := by
  refine ⟨?_, fun h ↦ ⟨_, h, rfl⟩⟩
  rintro ⟨m, hm, h⟩
  cases m with
  | inl m => cases h; exact hm
  | inr m => cases h

/-- A second-layer neuron is in the group of `S` exactly when it is in `S`. -/
@[simp] theorem second_mem_neuronGroup (S : Finset (N₁ ⊕ N₂)) (n : N₂) :
    NetVar.second n ∈ neuronGroup S ↔ Sum.inr n ∈ S := by
  refine ⟨?_, fun h ↦ ⟨_, h, rfl⟩⟩
  rintro ⟨m, hm, h⟩
  cases m with
  | inl m => cases h
  | inr m => cases h; exact hm

variable [DecidableEq N₁] [DecidableEq N₂]

/-- Copying the group of `S` from the run on `src` is the patch of `S` with `src`'s values in both
layers. -/
theorem lowSystem_patch [Inhabited X] (M : TwoHiddenModel X N₁ N₂) (S : Finset (N₁ ⊕ N₂))
    (src : X) : asPartial ((lowSystem M).patch src (neuronGroup S)) =
      patchSetting S (M.first src) (M.second (M.first src)) := by
  refine PartialSetting.ext fun v ↦ ?_
  cases v with
  | input => simp [asPartial, System.patch, patchSetting]
  | first n =>
    by_cases hn : Sum.inl n ∈ S <;>
      simp [asPartial, System.patch, patchSetting, hn, lowSystem, toSystem_read, solve_input,
        runSetting]
  | second n =>
    by_cases hn : Sum.inr n ∈ S <;>
      simp [asPartial, System.patch, patchSetting, hn, lowSystem, toSystem_read, solve_input,
        runSetting]
  | output => simp [asPartial, System.patch, patchSetting]

/-- **The low-level interchange of Méloux's Definition 5**: on the base input with the group of
`S` copied from the source, the network's run is the sequence's patched run. -/
theorem lowSystem_interchange [Inhabited X] (M : TwoHiddenModel X N₁ N₂) (S : Finset (N₁ ⊕ N₂))
    (src base : X) : (lowSystem M).interchange base src (neuronGroup S) =
      runSetting M base (M.patchedFirst S src base) (M.patchedSecond S src base) := by
  have h := lowSystem_patch M S src
  unfold lowSystem at h ⊢
  rw [System.interchange, toSystem_run, h, solve_patch]
  rfl

omit [DecidableEq N₁] [DecidableEq N₂] in
/-- The read-out of the network's output: the bit of the output logit. -/
noncomputable def netOut (v : ∀ w, NetVal X N₁ N₂ w) : Bool := outBit (v .output)

/-- The network's interchange on the group of `S` has the output bit of the sequence's patched
logit. -/
theorem netOut_interchange [Inhabited X] (M : TwoHiddenModel X N₁ N₂) (S : Finset (N₁ ⊕ N₂))
    (src base : X) : netOut ((lowSystem M).interchange base src (neuronGroup S)) =
      outBit (M.toPatchModel.patched S src base) := by
  rw [lowSystem_interchange]
  rfl

/-- Patching no neuron leaves the base run's logit. -/
theorem patched_empty (M : TwoHiddenModel X N₁ N₂) (src base : X) :
    M.toPatchModel.patched ∅ src base = M.toPatchModel.logit base := by
  have hsecond : M.patchedSecond ∅ src base = M.second (M.first base) := by
    unfold TwoHiddenModel.patchedSecond TwoHiddenModel.patchedFirst
    simp
  simp only [TwoHiddenModel.toPatchModel, hsecond]

/-! ## Sufficiency as IIA for the input-copy abstraction -/

/-- The IIA of the alignment of the neurons of `S` (both layers) with the middle variable, on the
pairs `P`. -/
noncomputable def circuitIIA [Inhabited X] (M : TwoHiddenModel X N₁ N₂) (S : Finset (N₁ ⊕ N₂))
    (g : X → Bool) (P : Finset (X × X)) : ℝ :=
  iiaOn (lowSystem M) (specSystem g) id (neuronGroup S) SpecVar.mid specOut netOut P

/-- **Sufficiency is IIA for the input-copy abstraction, with two hidden layers.** Let every pair
`(clean, corrupted)` in `P` have different full-model bits, and let `g` give each clean input its
full-model bit. Then for every node mask `S` over both layers, the sequence's mean sufficiency of
`S` on `P` equals the IIA on `P` of the alignment of the neurons of `S` with the middle variable of
"output = `g`(input)". The empty node mask is no exception. -/
theorem meanSufficiency_eq_iiaOn [Inhabited X] (M : TwoHiddenModel X N₁ N₂)
    (S : Finset (N₁ ⊕ N₂)) (P : Finset (X × X)) (g : X → Bool)
    (hbits : ∀ p ∈ P, outBit (M.toPatchModel.logit p.1) ≠ outBit (M.toPatchModel.logit p.2))
    (hg : ∀ p ∈ P, g p.1 = outBit (M.toPatchModel.logit p.1)) :
    meanScore S P (sufficiency M.toPatchModel S) = circuitIIA M S g P :=
  meanSufficiency_eq_iiaOn_of_interchange M.toPatchModel (lowSystem M) (neuronGroup S) netOut S P
    g (netOut_interchange M S) (patched_empty M) hbits hg

/-- **Sufficiency is IIA for the input-copy abstraction on the canonical pairs, with two hidden
layers.** For every node mask `S` and every `g` that matches the full network's bits on the
canonical inputs `C`, the sufficiency entry of the sequence's counterfactual matrix equals the IIA
of the alignment of `S` with the middle variable, over the canonical pairs. -/
theorem sufficiency_eq_iiaOn [Fintype N₁] [Fintype N₂] [Inhabited X] [DecidableEq X]
    (M : TwoHiddenModel X N₁ N₂) (S : Finset (N₁ ⊕ N₂)) (C : Finset X) (g : X → Bool)
    (hg : ∀ x ∈ C, g x = outBit (M.toPatchModel.logit x)) :
    (cfMatrix M.toPatchModel S (canonicalPairs M.toPatchModel C)).suff =
      circuitIIA M S g (canonicalPairs M.toPatchModel C) :=
  meanSufficiency_eq_iiaOn M S _ g (fun _ hp ↦ outBit_ne_of_mem_canonicalPairs hp)
    fun p hp ↦ hg p.1 (fst_mem_of_mem_canonicalPairs hp)

/-! ## Perfect sufficiency is agreement on every aligned interchange -/

/-- **The high-level model agrees with the network on the aligned interchanges of `P`.** For each
pair `(src, base)` of `P`, run Geiger's interchange intervention from `src` on the neurons of `S`
in both layers on top of `base` (Definition 44) in the network's causal model, and the interchange
from `src` on the middle variable on top of `base` in "output = `g`(input)". The bit of the
network's output equals the high-level output. -/
def AgreesOnInterchanges [Inhabited X] (M : TwoHiddenModel X N₁ N₂) (S : Finset (N₁ ⊕ N₂))
    (g : X → Bool) (P : Finset (X × X)) : Prop :=
  ∀ p ∈ P, outBit (((toCausalModel M).intervene (hard (inputSetting p.2 *
      interchangeIntervention (toCausalModel M) (fun _ ↦ inputSetting p.1)
        (circuitTargets S)))).solve .output) =
    ((specModel g).intervene (hard (specInput p.2 *
      interchangeIntervention (specModel g) (fun _ ↦ specInput p.1) midTarget))).solve .output

/-- The agreement in plain terms: on every pair `(src, base)`, the patched logit has the bit
`g src`. -/
theorem agreesOnInterchanges_iff [Inhabited X] (M : TwoHiddenModel X N₁ N₂)
    (S : Finset (N₁ ⊕ N₂)) (g : X → Bool) (P : Finset (X × X)) :
    AgreesOnInterchanges M S g P ↔ ∀ p ∈ P, outBit (M.toPatchModel.patched S p.1 p.2) = g p.1 := by
  simp only [AgreesOnInterchanges, solve_interchange, solve_spec_interchange]
  rfl

/-- **Perfect sufficiency is agreement on every aligned interchange, with two hidden layers.**
Under the hypotheses of `meanSufficiency_eq_iiaOn`, the mean sufficiency of `S` on `P` is `1`
exactly when `P` is nonempty and the high-level model "output = `g`(input)" agrees with the network
at the output on every aligned interchange of `P`. -/
theorem sufficiency_eq_one_iff_agreesOnInterchanges [Inhabited X] (M : TwoHiddenModel X N₁ N₂)
    (S : Finset (N₁ ⊕ N₂)) (P : Finset (X × X)) (g : X → Bool)
    (hbits : ∀ p ∈ P, outBit (M.toPatchModel.logit p.1) ≠ outBit (M.toPatchModel.logit p.2))
    (hg : ∀ p ∈ P, g p.1 = outBit (M.toPatchModel.logit p.1)) :
    meanScore S P (sufficiency M.toPatchModel S) = 1 ↔
      P.Nonempty ∧ AgreesOnInterchanges M S g P := by
  rw [meanSufficiency_eq_iiaOn M S P g hbits hg, circuitIIA,
    iiaOn_spec_eq_one_iff _ _ _ _ S P g (netOut_interchange M S), agreesOnInterchanges_iff]

/-- **The only gap: no pairs.** On the empty set of pairs the agreement holds vacuously, while the
code reports mean sufficiency `0`. -/
theorem agreesOnInterchanges_empty_not_perfect [Inhabited X] (M : TwoHiddenModel X N₁ N₂)
    (S : Finset (N₁ ⊕ N₂)) (g : X → Bool) :
    AgreesOnInterchanges M S g ∅ ∧
      meanScore S (∅ : Finset (X × X)) (sufficiency M.toPatchModel S) = 0 :=
  ⟨fun _ hp ↦ absurd hp (Finset.notMem_empty _), by simp [meanScore]⟩

/-! ## Instances -/

/-- **A two-hidden-layer XOR network** of the toy study's shape `2 → 3 → 3 → 1`. The first layer
has `a₀ = relu(x₀ + x₁)`, `a₁ = relu(x₀ + x₁ − 1)` and `a₂ = relu(x₀)`. The second layer has
`b₀ = relu(a₀ − 2 a₁)`, which is XOR on the corners, and `b₁ = b₂ = relu(a₂)`. The logit is
`b₀ − 1/2`, so `b₁` and `b₂` never reach the output. -/
noncomputable def xorTwoNet : TwoHiddenModel (Fin 2 → ℝ) (Fin 3) (Fin 3) where
  first x := ![relu (x 0 + x 1), relu (x 0 + x 1 - 1), relu (x 0)]
  second h := ![relu (h 0 - 2 * h 1), relu (h 2), relu (h 2)]
  readout h := h 0 - 1 / 2

/-- The node mask `{a₀, a₁, b₀}`: two first-layer neurons and one second-layer neuron. -/
def xorTwoMask : Finset (Fin 3 ⊕ Fin 3) := {Sum.inl 0, Sum.inl 1, Sum.inr 0}

/-- The network computes XOR on the canonical inputs. -/
theorem xorTwoNet_outBit (b : Bool × Bool) :
    outBit (xorTwoNet.toPatchModel.logit (canonicalInput b)) = xor b.1 b.2 := by
  obtain ⟨b1, b2⟩ := b
  cases b1 <;> cases b2 <;>
    norm_num [xorTwoNet, TwoHiddenModel.toPatchModel, canonicalInput, bitVal, relu, outBit]

/-- The full network's bit, as the function `g` of the high-level model. -/
noncomputable def xorTwoBit (x : Fin 2 → ℝ) : Bool := outBit (xorTwoNet.toPatchModel.logit x)

/-- The canonical pairs of the network. -/
noncomputable abbrev xorTwoPairs : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  canonicalPairs xorTwoNet.toPatchModel canonicalInputs

/-- The network has canonical pairs: `(0, 0)` and `(0, 1)` have different bits. -/
theorem xorTwoPairs_nonempty : xorTwoPairs.Nonempty := by
  have hmem : ∀ b, canonicalInput b ∈ canonicalInputs :=
    fun b ↦ Finset.mem_image_of_mem _ (Finset.mem_univ b)
  refine ⟨(canonicalInput (false, false), canonicalInput (false, true)),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem _, hmem _⟩, ?_⟩⟩
  rw [xorTwoNet_outBit, xorTwoNet_outBit]
  decide

/-- A patch that holds `b₀` copies the source's logit: the readout reads only `b₀`. -/
theorem xorTwoNet_patched_of_mem {S : Finset (Fin 3 ⊕ Fin 3)} (h : Sum.inr 0 ∈ S)
    (src base : Fin 2 → ℝ) :
    xorTwoNet.toPatchModel.patched S src base = xorTwoNet.toPatchModel.logit src := by
  simp [TwoHiddenModel.toPatchModel, TwoHiddenModel.patchedSecond, h, xorTwoNet]

/-- A patch that leaves out `a₀`, `a₁` and `b₀` keeps the base's logit: `b₀` is recomputed from
the base's `a₀` and `a₁`. -/
theorem xorTwoNet_patched_of_notMem {S : Finset (Fin 3 ⊕ Fin 3)} (h₀ : Sum.inl 0 ∉ S)
    (h₁ : Sum.inl 1 ∉ S) (h₂ : Sum.inr 0 ∉ S) (src base : Fin 2 → ℝ) :
    xorTwoNet.toPatchModel.patched S src base = xorTwoNet.toPatchModel.logit base := by
  simp [TwoHiddenModel.toPatchModel, TwoHiddenModel.patchedSecond, TwoHiddenModel.patchedFirst,
    h₀, h₁, h₂, xorTwoNet]

/-- A node mask whose patch always copies the source's logit has IIA `1` on `xorTwoNet`. Its
sufficiency is `1`, and the high-level model agrees with the network on every aligned interchange.
The pair set is nonempty, so the hypotheses of `sufficiency_eq_one_iff_agreesOnInterchanges` hold
non-vacuously. -/
theorem xorTwoNet_iia_of_patched_eq_logit {S : Finset (Fin 3 ⊕ Fin 3)}
    (hS : ∀ src base,
      xorTwoNet.toPatchModel.patched S src base = xorTwoNet.toPatchModel.logit src) :
    circuitIIA xorTwoNet S xorTwoBit xorTwoPairs = 1 ∧
      (cfMatrix xorTwoNet.toPatchModel S xorTwoPairs).suff = 1 ∧
      AgreesOnInterchanges xorTwoNet S xorTwoBit xorTwoPairs := by
  have hagree : AgreesOnInterchanges xorTwoNet S xorTwoBit xorTwoPairs :=
    (agreesOnInterchanges_iff _ _ _ _).2 fun p _ ↦ by rw [hS]; rfl
  have hsuff := (sufficiency_eq_one_iff_agreesOnInterchanges xorTwoNet S xorTwoPairs
    xorTwoBit (fun _ hp ↦ outBit_ne_of_mem_canonicalPairs hp) fun _ _ ↦ rfl).2
    ⟨xorTwoPairs_nonempty, hagree⟩
  have hiia := sufficiency_eq_iiaOn xorTwoNet S canonicalInputs xorTwoBit fun _ _ ↦ rfl
  exact ⟨hiia ▸ hsuff, hsuff, hagree⟩

/-- **Sanity check: a node mask over both layers with IIA `1`.** On `xorTwoNet`, the alignment of
`{a₀, a₁, b₀}` with the middle variable has IIA `1` over the canonical pairs, its sufficiency is
`1`, and the high-level model agrees with the network on every aligned interchange. The patch sets
`b₀` directly, so `a₀` and `a₁` play no part here. -/
theorem xorTwoNet_iia_mask :
    circuitIIA xorTwoNet xorTwoMask xorTwoBit xorTwoPairs = 1 ∧
      (cfMatrix xorTwoNet.toPatchModel xorTwoMask xorTwoPairs).suff = 1 ∧
      AgreesOnInterchanges xorTwoNet xorTwoMask xorTwoBit xorTwoPairs :=
  xorTwoNet_iia_of_patched_eq_logit (xorTwoNet_patched_of_mem (by simp [xorTwoMask]))

/-- The node mask `{a₀, a₁}`: two first-layer neurons and no second-layer neuron. -/
def xorFirstMask : Finset (Fin 3 ⊕ Fin 3) := {Sum.inl 0, Sum.inl 1}

/-- Patching `a₀` and `a₁` alone copies the source's logit. Neuron `b₀` lies outside the mask, so
the patched run recomputes it. It reads only `a₀` and `a₁`, which now hold the source's values. -/
theorem xorTwoNet_patched_firstMask (src base : Fin 2 → ℝ) :
    xorTwoNet.toPatchModel.patched xorFirstMask src base = xorTwoNet.toPatchModel.logit src := by
  simp [TwoHiddenModel.toPatchModel, TwoHiddenModel.patchedSecond, TwoHiddenModel.patchedFirst,
    xorFirstMask, xorTwoNet]

/-- **Sanity check: a first-layer patch reaches the output through a recomputed neuron.** On
`xorTwoNet`, the alignment of `{a₀, a₁}` with the middle variable has IIA `1` over the canonical
pairs, its sufficiency is `1`, and the high-level model agrees with the network on every aligned
interchange. No second-layer neuron is patched. The effect passes through `b₀`, which the patched
run recomputes from the patched first layer. -/
theorem xorTwoNet_iia_firstMask :
    circuitIIA xorTwoNet xorFirstMask xorTwoBit xorTwoPairs = 1 ∧
      (cfMatrix xorTwoNet.toPatchModel xorFirstMask xorTwoPairs).suff = 1 ∧
      AgreesOnInterchanges xorTwoNet xorFirstMask xorTwoBit xorTwoPairs :=
  xorTwoNet_iia_of_patched_eq_logit xorTwoNet_patched_firstMask

/-- **Sanity check: the complement `{a₂, b₁, b₂}` has IIA `0`.** Patching it leaves `b₀` at the
base's value, so every aligned interchange fails. The IIA and the sufficiency are `0`, and the
high-level model does not agree with the network on the canonical pairs. -/
theorem xorTwoNet_iia_compl :
    circuitIIA xorTwoNet xorTwoMaskᶜ xorTwoBit xorTwoPairs = 0 ∧
      (cfMatrix xorTwoNet.toPatchModel xorTwoMaskᶜ xorTwoPairs).suff = 0 ∧
      ¬ AgreesOnInterchanges xorTwoNet xorTwoMaskᶜ xorTwoBit xorTwoPairs := by
  have hbits : ∀ p ∈ xorTwoPairs, outBit (xorTwoNet.toPatchModel.logit p.1) ≠
      outBit (xorTwoNet.toPatchModel.logit p.2) := fun _ hp ↦ outBit_ne_of_mem_canonicalPairs hp
  have hsuff : (cfMatrix xorTwoNet.toPatchModel xorTwoMaskᶜ xorTwoPairs).suff = 0 := by
    -- Neuron `a₂` shows that the complement is nonempty.
    refine meanScore_const ⟨Sum.inl 2, by simp [xorTwoMask]⟩ xorTwoPairs_nonempty fun p hp ↦ ?_
    rw [sufficiency_eq_ite _ _ (hbits p hp),
      xorTwoNet_patched_of_notMem (by simp [xorTwoMask]) (by simp [xorTwoMask])
        (by simp [xorTwoMask])]
    exact ite_eq_right (hbits p hp).symm
  have hiia := sufficiency_eq_iiaOn xorTwoNet xorTwoMaskᶜ canonicalInputs xorTwoBit
    fun _ _ ↦ rfl
  refine ⟨hiia ▸ hsuff, hsuff, fun habs ↦ ?_⟩
  have hone := (sufficiency_eq_one_iff_agreesOnInterchanges _ _ _ _ hbits fun _ _ ↦ rfl).2
    ⟨xorTwoPairs_nonempty, habs⟩
  have : (0 : ℝ) = 1 := hsuff.symm.trans hone
  norm_num at this

/-- **The leaking circuit has IIA `1`.** On the sequence's `leakNet`, the node mask `{a₀, b}` has
sufficiency `1` and independence `0` (`leakNet_cfMatrix`). Its alignment with the middle variable
of "output = input" has IIA `1` over the canonical pairs. So IIA, like sufficiency, does not see
the leak that independence detects. -/
theorem leakNet_iia :
    circuitIIA leakNet leakMask id (canonicalPairs leakNet.toPatchModel Finset.univ) = 1 := by
  have hiia := sufficiency_eq_iiaOn leakNet leakMask Finset.univ id
    fun x _ ↦ (leakNet_outBit x).symm
  rw [← hiia, leakNet_cfMatrix]

end Bridges.WhichCircuitCausal.TwoHidden
