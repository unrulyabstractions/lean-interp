import LeanInterp.WhichCircuit.OneHidden
import LeanInterp.WhichCircuit.Granularity

/-!
# Two hidden layers: sufficiency and independence can differ (post 4, finding B)

With one hidden layer, sufficiency equals independence on every pair
(`sufficiency_eq_independence_compl` in `OneHidden.lean`). With two hidden layers this breaks.
An out-of-circuit patch in the first layer changes the input of the second layer, and the code
recomputes the in-circuit neurons of the second layer from it. An in-circuit patch sets those
neurons directly. The two experiments no longer end in the same state.

We give a concrete witness: a ReLU network with two hidden layers whose node mask keeps one
neuron in each layer and leaves one neuron out. We call it `leakNet` because the in-circuit
neuron of the second layer reads only the out-of-circuit neuron of the first layer, so the
circuit leaks. Its counterfactual matrix is
`(sufficiency, necessity, completeness, independence) = (1, 1, 0, 0)`. `Symmetry.lean` shows that
necessity equals sufficiency and completeness equals independence on the canonical pairs. So the
matrix holds at most two numbers, and this witness separates them fully.

## Main declarations

* `TwoHiddenModel`, `TwoHiddenModel.toPatchModel`: two-hidden-layer patching as in the code.
* `leakNet`, `leakMask`: the witness network and its node mask.
* `leakNet_cfMatrix`: its matrix is `(1, 1, 0, 0)`.
* `twoHidden_suff_ne_indep`: sufficiency and independence differ.
-/

namespace WhichCircuit

variable {X N₁ N₂ : Type*}

/-- A network with **two hidden layers**. `first x` is the first hidden layer on input `x`,
`second h` the second hidden layer computed from a first-layer vector `h`, and `readout` the output
logit computed from the second layer. -/
structure TwoHiddenModel (X N₁ N₂ : Type*) where
  /-- The first hidden layer on an input. -/
  first : X → N₁ → ℝ
  /-- The second hidden layer computed from the first. -/
  second : (N₁ → ℝ) → N₂ → ℝ
  /-- The output logit computed from the second hidden layer. -/
  readout : (N₂ → ℝ) → ℝ

namespace TwoHiddenModel

variable [DecidableEq N₁] [DecidableEq N₂] (M : TwoHiddenModel X N₁ N₂)

/-- The first hidden layer of a patched run on `base`: the neurons of `S` take their values on
`src`. -/
def patchedFirst (S : Finset (N₁ ⊕ N₂)) (src base : X) : N₁ → ℝ :=
  fun n => if Sum.inl n ∈ S then M.first src n else M.first base n

/-- The second hidden layer of a patched run. The neurons of `S` take the full model's values on
`src`. Every other neuron is recomputed from the patched first layer. This is the order in which
`MLP.forward` applies neuron patches. -/
def patchedSecond (S : Finset (N₁ ⊕ N₂)) (src base : X) : N₂ → ℝ :=
  fun n => if Sum.inr n ∈ S then M.second (M.first src) n
    else M.second (M.patchedFirst S src base) n

/-- A two-hidden-layer network as a patchable model. Its hidden neurons are those of both layers,
`N₁ ⊕ N₂`. -/
def toPatchModel : PatchModel X (N₁ ⊕ N₂) where
  logit x := M.readout (M.second (M.first x))
  patched S src base := M.readout (M.patchedSecond S src base)

end TwoHiddenModel

/-- The witness network, with one input bit, first-layer neurons `a₀, a₁` and one second-layer
neuron `b`. Both first-layer neurons copy the input: `relu x`. The second-layer neuron reads only
`a₁`: `b = relu a₁`. The logit is `b − 1/2`. Both hidden layers are ReLU layers with weights `0`
or `1`, and the network outputs its input bit. -/
noncomputable def leakNet : TwoHiddenModel Bool (Fin 2) (Fin 1) where
  first x _ := relu (bitVal x)
  second h _ := relu (h 1)
  readout h := h 0 - 1 / 2

/-- The witness node mask: `a₀` and `b` are in the circuit, and `a₁` is out of it. Each hidden
layer has an in-circuit neuron, as every node mask enumerated by the study does, and the
out-of-circuit side is nonempty. -/
def leakMask : Finset (Fin 2 ⊕ Fin 1) := {Sum.inl 0, Sum.inr 0}

/-- The witness network outputs its input bit. -/
theorem leakNet_outBit (x : Bool) : outBit (leakNet.toPatchModel.logit x) = x := by
  cases x <;> norm_num [outBit, leakNet, TwoHiddenModel.toPatchModel, relu, bitVal]

/-- The witness has a canonical pair, `(true, false)`. -/
theorem leakNet_pairs_nonempty :
    (canonicalPairs leakNet.toPatchModel Finset.univ).Nonempty :=
  ⟨(true, false), by simp [canonicalPairs, leakNet_outBit]⟩

/-- A canonical pair of the witness has two different inputs. -/
theorem leakNet_pair_ne {p : Bool × Bool}
    (hp : p ∈ canonicalPairs leakNet.toPatchModel Finset.univ) : p.1 ≠ p.2 := by
  have h := outBit_ne_of_mem_canonicalPairs hp
  rwa [leakNet_outBit, leakNet_outBit] at h

/-- The patched logit of the witness, in closed form. The in-circuit second-layer neuron decides
the output. An in-circuit patch copies it from `src`. Otherwise it reads first-layer neuron `1`,
which comes from `src` exactly when that neuron is patched. -/
theorem leakNet_patched (S : Finset (Fin 2 ⊕ Fin 1)) (src base : Bool) :
    leakNet.toPatchModel.patched S src base =
      (if Sum.inr 0 ∈ S ∨ Sum.inl 1 ∈ S then bitVal src else bitVal base) - 1 / 2 := by
  have hb : ∀ b : Bool, relu (relu (bitVal b)) = bitVal b := by
    intro b; cases b <;> norm_num [relu, bitVal]
  simp only [TwoHiddenModel.toPatchModel, TwoHiddenModel.patchedSecond,
    TwoHiddenModel.patchedFirst, leakNet]
  by_cases h2 : Sum.inr 0 ∈ S <;> by_cases h1 : Sum.inl 1 ∈ S <;> simp [h1, h2, hb]

/-- **The witness matrix is `(1, 1, 0, 0)`.** On the canonical pairs, the node mask `leakMask`
of `leakNet` has sufficiency and necessity `1`, and completeness and independence `0`. -/
theorem leakNet_cfMatrix :
    cfMatrix leakNet.toPatchModel leakMask (canonicalPairs leakNet.toPatchModel Finset.univ) =
      ⟨1, 1, 0, 0⟩ := by
  have hS : leakMask.Nonempty := ⟨Sum.inr 0, by simp [leakMask]⟩
  have hSc : leakMaskᶜ.Nonempty := ⟨Sum.inl 1, by simp [leakMask]⟩
  have hin : Sum.inr 0 ∈ leakMask := by simp [leakMask]
  have hout : Sum.inl 1 ∈ leakMaskᶜ := by simp [leakMask]
  have hbit : ∀ b : Bool, outBit (bitVal b - 1 / 2) = b := by
    intro b; cases b <;> norm_num [outBit, bitVal]
  have hP := leakNet_pairs_nonempty
  have hne := fun {p} (hp : p ∈ canonicalPairs leakNet.toPatchModel Finset.univ) =>
    outBit_ne_of_mem_canonicalPairs hp
  simp only [cfMatrix, CfMatrix.mk.injEq]
  refine ⟨meanScore_const hS hP fun p hp => ?_, meanScore_const hS hP fun p hp => ?_,
    meanScore_const hSc hP fun p hp => ?_, meanScore_const hSc hP fun p hp => ?_⟩
  -- Sufficiency: the patch sets `b` from the clean input, so the output is the clean bit.
  · rw [sufficiency_eq_ite _ _ (hne hp), leakNet_patched, ite_eq_left (Or.inl hin), hbit,
      leakNet_outBit, ite_eq_left rfl]
  -- Necessity: the patch sets `b` from the corrupted input, so the output is the corrupted bit.
  · rw [necessity_eq_ite _ _ (hne hp), leakNet_patched, ite_eq_left (Or.inl hin), hbit,
      leakNet_outBit, ite_eq_left rfl]
  -- Completeness: patching `a₁` from the clean input makes `b` clean, so the corrupted bit is lost.
  · rw [completeness_eq_ite _ _ (hne hp), leakNet_patched, ite_eq_left (Or.inr hout), hbit,
      leakNet_outBit, ite_eq_right (leakNet_pair_ne hp)]
  -- Independence: patching `a₁` from the corrupted input makes `b` corrupted.
  · rw [independence_eq_ite _ _ (hne hp), leakNet_patched, ite_eq_left (Or.inr hout), hbit,
      leakNet_outBit, ite_eq_right (leakNet_pair_ne hp).symm]

/-- **With two hidden layers, sufficiency and independence can differ.** In contrast with
`cfMatrix_oneHidden_all_eq`, the witness has a node mask with an in-circuit neuron in each layer
and a nonempty out-of-circuit side, yet its mean sufficiency is `1` and its mean independence
is `0`. -/
theorem twoHidden_suff_ne_indep :
    (cfMatrix leakNet.toPatchModel leakMask
        (canonicalPairs leakNet.toPatchModel Finset.univ)).suff ≠
      (cfMatrix leakNet.toPatchModel leakMask
        (canonicalPairs leakNet.toPatchModel Finset.univ)).indep := by
  rw [leakNet_cfMatrix]
  norm_num

end WhichCircuit
