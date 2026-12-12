import LeanInterp.WhichCircuit.Symmetry

/-!
# One hidden layer: all four counterfactual means coincide (post 4, finding B)

In a network with a single hidden layer, the hidden layer determines the output. Patching the
in-circuit neurons of the corrupted run with clean values gives the hidden vector
`(clean on the circuit, corrupted off it)`. Patching the out-of-circuit neurons of the clean run
with corrupted values gives the same vector. So sufficiency and independence are the same
experiment on every pair, and so are necessity and completeness. With finding A, all four means
agree on the canonical pairs.

The code reports the mean `0` for an empty patch. For the full node mask the out-of-circuit
patch is empty, so completeness and independence are `0` while sufficiency is `1`. The study's
enumeration skips the full node mask, so every mask it scores has both sides nonempty.

## Main declarations

* `merge`, `OneHiddenModel`, `OneHiddenModel.toPatchModel`: one-hidden-layer patching.
* `sufficiency_eq_independence_compl`, `necessity_eq_completeness_compl`: the per-pair identities.
* `cfMatrix_oneHidden_all_eq`: the four means agree.
* `cfMatrix_oneHidden_univ`: the full node mask scores `1` on the left and `0` on the right.
-/

namespace WhichCircuit

variable {X N : Type*}

/-- Overwrite the coordinates of `b` that lie in `S` with those of `a`. This is how a neuron patch
acts on one layer of activations. -/
def merge [DecidableEq N] (S : Finset N) (a b : N → ℝ) : N → ℝ :=
  fun n => if n ∈ S then a n else b n

/-- Patching the complement of `S` with `a` over `b` is patching `S` with `b` over `a`. -/
theorem merge_compl [Fintype N] [DecidableEq N] (S : Finset N) (a b : N → ℝ) :
    merge Sᶜ a b = merge S b a := by
  funext n
  by_cases h : n ∈ S <;> simp [merge, h]

/-- Patching every neuron returns the source activations. -/
theorem merge_univ [Fintype N] [DecidableEq N] (a b : N → ℝ) : merge Finset.univ a b = a := by
  funext n
  simp [merge]

/-- A network with **one hidden layer**. `hidden x` is the hidden activation vector on input `x`,
and `readout` turns a hidden vector into the output logit. The hidden layer may have any
activation function. -/
structure OneHiddenModel (X N : Type*) where
  /-- The hidden activations on an input. -/
  hidden : X → N → ℝ
  /-- The output logit computed from the hidden activations. -/
  readout : (N → ℝ) → ℝ

/-- A one-hidden-layer network as a patchable model. A patch overwrites part of the hidden
vector, and the readout sees the result. -/
def OneHiddenModel.toPatchModel [DecidableEq N] (M : OneHiddenModel X N) : PatchModel X N where
  logit x := M.readout (M.hidden x)
  patched S src base := M.readout (merge S (M.hidden src) (M.hidden base))

variable [Fintype N] [DecidableEq N]

/-- With one hidden layer, **sufficiency equals independence** on every pair: both runs end with
the hidden vector that is clean on the circuit and corrupted off it. -/
theorem sufficiency_eq_independence_compl (M : OneHiddenModel X N) (S : Finset N) (p : X × X) :
    sufficiency M.toPatchModel S p = independence M.toPatchModel Sᶜ p := by
  simp only [sufficiency, independence, PatchModel.patchedBit, OneHiddenModel.toPatchModel,
    merge_compl]

/-- With one hidden layer, **necessity equals completeness** on every pair: both runs end with
the hidden vector that is corrupted on the circuit and clean off it. -/
theorem necessity_eq_completeness_compl (M : OneHiddenModel X N) (S : Finset N) (p : X × X) :
    necessity M.toPatchModel S p = completeness M.toPatchModel Sᶜ p := by
  simp only [necessity, completeness, PatchModel.patchedBit, OneHiddenModel.toPatchModel,
    merge_compl]

/-- **With one hidden layer, the four counterfactual means coincide** on every swap-closed set of
pairs, provided the node mask `S` and its complement are both nonempty. -/
theorem cfMatrix_oneHidden_all_eq (M : OneHiddenModel X N) {S : Finset N} (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) {P : Finset (X × X)} (hP : SwapClosed P) :
    let m := cfMatrix M.toPatchModel S P
    m.nec = m.suff ∧ m.indep = m.suff ∧ m.compl = m.suff := by
  have h_indep : (cfMatrix M.toPatchModel S P).indep = (cfMatrix M.toPatchModel S P).suff := by
    have hfun : independence M.toPatchModel Sᶜ = sufficiency M.toPatchModel S :=
      funext fun p => (sufficiency_eq_independence_compl M S p).symm
    simp only [cfMatrix, hfun]
    exact meanScore_congr_patch hSc hS P _
  refine ⟨cfMatrix_nec_eq_suff _ S hP, h_indep, ?_⟩
  rw [← cfMatrix_indep_eq_compl _ S hP, h_indep]

/-- **The full node mask under the code's convention.** If every hidden neuron is in the circuit,
the out-of-circuit patch is empty and the code reports completeness and independence `0`. Patching
every neuron reproduces the clean output, so sufficiency is `1` on any nonempty set of pairs with
different bits. -/
theorem cfMatrix_oneHidden_univ [Nonempty N] (M : OneHiddenModel X N) {P : Finset (X × X)}
    (hP : P.Nonempty)
    (hbits : ∀ p ∈ P, outBit (M.toPatchModel.logit p.1) ≠ outBit (M.toPatchModel.logit p.2)) :
    let m := cfMatrix M.toPatchModel Finset.univ P
    m.suff = 1 ∧ m.compl = 0 ∧ m.indep = 0 := by
  have hempty : (Finset.univ : Finset N)ᶜ = ∅ := Finset.compl_univ
  refine ⟨meanScore_const Finset.univ_nonempty hP fun p hp => ?_, ?_, ?_⟩
  · rw [sufficiency, recovery_eq_disruption_swap]
    simp only [PatchModel.patchedBit, PatchModel.bit, OneHiddenModel.toPatchModel, merge_univ]
    exact (disruption_bitVal (hbits p hp).symm).trans (ite_eq_left rfl)
  · simp only [cfMatrix, hempty, meanScore_empty]
  · simp only [cfMatrix, hempty, meanScore_empty]

end WhichCircuit
