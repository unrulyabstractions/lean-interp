import Mathlib

/-!
# Counterfactual faithfulness scores ("Which Circuit is it?", post 4)

A subcircuit keeps some hidden neurons of a network: its **node mask**. The other hidden neurons
are **out of the circuit**. Post 4 of the sequence scores a subcircuit by **activation patching**.
We fix a **clean** input and a **corrupted** input on which the full model outputs different bits.
We run one of them through the full model and overwrite some hidden neurons with the values they
take on the other. The four scores form a `2 × 2` matrix.

|           | in-circuit patch | out-of-circuit patch |
|-----------|------------------|----------------------|
| denoising (run corrupted, patch clean) | sufficiency | completeness |
| noising (run clean, patch corrupted)   | necessity   | independence |

"The code" means the Python repository of the study (`src/analysis/faithfulness.py`,
`scoring.py`, `counterfactual.py`); we follow it exactly. Every patch is applied to the
**full model**, with the full model's own activations on the other input. The subcircuit enters
only through its node mask.

## Main declarations

* `outBit`, `bitVal`: the read-out of a logit as a bit, and the bit as the number `0` or `1`.
* `relu`: the rectified linear unit.
* `recovery`, `disruption`: the two raw scores of `scoring.py`.
* `PatchModel`: a model whose hidden neurons can be overwritten with values from another input.
* `sufficiency`, `necessity`, `completeness`, `independence`: the four per-pair scores.
* `meanScore`, `CfMatrix`, `cfMatrix`: the reported means, with the code's convention for an empty
  patch.
* `canonicalPairs`, `SwapClosed`, `canonicalPairs_swapClosed`: all ordered pairs of canonical
  inputs with different full-model bits; this set contains every pair together with its swap.
* `recovery_eq_disruption_swap`: the identity behind `Symmetry.lean`.
-/

namespace WhichCircuit

/-! ### Bits and raw scores -/

/-- The bit a logit encodes: `true` when the logit is positive (`logits_to_binary`, decision
boundary at `0`). -/
noncomputable def outBit (y : ℝ) : Bool := decide (0 < y)

/-- A bit as the real number `1` or `0`. The code computes its scores on these numbers. -/
def bitVal (b : Bool) : ℝ := if b then 1 else 0

/-- The rectified linear unit `max t 0`, the activation of the example networks below. -/
noncomputable def relu (t : ℝ) : ℝ := max t 0

/-- The **recovery** of `scoring.py`: how far an intervened output `yi` moved from the corrupted
output `yk` toward the clean output `yc`, as a fraction of the gap. The code returns `0` when the
gap is below `1e-10`. -/
noncomputable def recovery (yi yc yk : ℝ) : ℝ :=
  if |yc - yk| < 1e-10 then 0 else (yi - yk) / (yc - yk)

/-- The **disruption** of `scoring.py`: how far an intervened output `yi` moved from the clean
output `yc` toward the corrupted output `yk`, as a fraction of the gap. The code returns `0` when
the gap is below `1e-10`. -/
noncomputable def disruption (yi yc yk : ℝ) : ℝ :=
  if |yc - yk| < 1e-10 then 0 else (yc - yi) / (yc - yk)

/-- Recovery with clean output `a` and corrupted output `b` equals disruption with the two swapped.
Both measure how far `y` moved from `b` toward `a`. The identity holds for all real numbers. It is
the reason two cells of the `2 × 2` matrix coincide (`necessity_eq_sufficiency_swap` in
`Symmetry.lean`). -/
theorem recovery_eq_disruption_swap (y a b : ℝ) : recovery y a b = disruption y b a := by
  unfold recovery disruption
  rw [abs_sub_comm]
  split_ifs
  · rfl
  · rw [← neg_sub b a, ← neg_sub y b, div_neg, neg_div]

/-- On two different bits, recovery is `1` when the output bit equals the clean bit and `0`
otherwise. -/
theorem recovery_bitVal {i c k : Bool} (h : c ≠ k) :
    recovery (bitVal i) (bitVal c) (bitVal k) = if i = c then 1 else 0 := by
  cases i <;> cases c <;> cases k <;> simp_all [recovery, bitVal] <;> norm_num

/-- On two different bits, disruption is `1` when the output bit equals the corrupted bit and `0`
otherwise. -/
theorem disruption_bitVal {i c k : Bool} (h : c ≠ k) :
    disruption (bitVal i) (bitVal c) (bitVal k) = if i = k then 1 else 0 := by
  cases i <;> cases c <;> cases k <;> simp_all [disruption, bitVal] <;> norm_num

/-! ### Patchable models and the four per-pair scores -/

/-- A model with hidden neurons of type `N` that can be **patched**. `logit x` is the full
model's output logit on input `x`. `patched S src base` runs the full model on `base` while every
hidden neuron in `S` is set to the value it takes when the full model runs on `src`. This is
`model(base, intervention = create_batched_patch_intervention(S, activations(src)))`. Note the
argument order: the source of the values comes before the input that is run. No laws are assumed;
`OneHidden.lean` and `TwoHidden.lean` build the concrete instances. -/
structure PatchModel (X N : Type*) where
  /-- The full model's logit on an input. -/
  logit : X → ℝ
  /-- The logit on `base` with the neurons of `S` set to their values on `src`. -/
  patched : Finset N → X → X → ℝ

variable {X N : Type*}

namespace PatchModel

variable (M : PatchModel X N)

/-- The full model's output bit on an input, as a number. -/
noncomputable def bit (x : X) : ℝ := bitVal (outBit (M.logit x))

/-- The output bit of a patched run, as a number. -/
noncomputable def patchedBit (S : Finset N) (src base : X) : ℝ :=
  bitVal (outBit (M.patched S src base))

end PatchModel

/-- **Sufficiency** of the in-circuit neurons `S` on a pair `(clean, corrupted)`: run the corrupted
input, patch `S` with clean activations, and score the recovery toward the clean bit. -/
noncomputable def sufficiency (M : PatchModel X N) (S : Finset N) (p : X × X) : ℝ :=
  recovery (M.patchedBit S p.1 p.2) (M.bit p.1) (M.bit p.2)

/-- **Necessity** of the in-circuit neurons `S` on a pair `(clean, corrupted)`: run the clean input,
patch `S` with corrupted activations, and score the disruption toward the corrupted bit. -/
noncomputable def necessity (M : PatchModel X N) (S : Finset N) (p : X × X) : ℝ :=
  disruption (M.patchedBit S p.2 p.1) (M.bit p.1) (M.bit p.2)

/-- **Completeness** for the out-of-circuit neurons `T` on a pair `(clean, corrupted)`: run the
corrupted input, patch `T` with clean activations, and score the disruption. A high score says the
out-of-circuit neurons alone cannot restore the clean bit. -/
noncomputable def completeness (M : PatchModel X N) (T : Finset N) (p : X × X) : ℝ :=
  disruption (M.patchedBit T p.1 p.2) (M.bit p.1) (M.bit p.2)

/-- **Independence** for the out-of-circuit neurons `T` on a pair `(clean, corrupted)`: run the
clean input, patch `T` with corrupted activations, and score the recovery. A high score says that
corrupting the out-of-circuit neurons does not break the clean bit. -/
noncomputable def independence (M : PatchModel X N) (T : Finset N) (p : X × X) : ℝ :=
  recovery (M.patchedBit T p.2 p.1) (M.bit p.1) (M.bit p.2)

/-! ### Means and the `2 × 2` matrix -/

/-- The reported mean of a per-pair score over the pairs `P`, for a patch on the neurons `S`.
The set `S` matters only through whether it is empty. The code reports `0` when there is nothing
to patch or there are no pairs. -/
noncomputable def meanScore (S : Finset N) (P : Finset (X × X)) (score : X × X → ℝ) : ℝ :=
  if S.Nonempty ∧ P.Nonempty then (∑ p ∈ P, score p) / P.card else 0

/-- A score that takes the same value `r` on every pair has mean `r`, when the patch and the pair
set are both nonempty. -/
theorem meanScore_const {S : Finset N} {P : Finset (X × X)} {score : X × X → ℝ} {r : ℝ}
    (hS : S.Nonempty) (hP : P.Nonempty) (h : ∀ p ∈ P, score p = r) :
    meanScore S P score = r := by
  have hcard : (P.card : ℝ) ≠ 0 := by exact_mod_cast hP.card_pos.ne'
  rw [meanScore, ite_eq_left ⟨hS, hP⟩, Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hcard]

/-- The mean does not depend on which nonempty patch it is reported for. -/
theorem meanScore_congr_patch {S T : Finset N} (hS : S.Nonempty) (hT : T.Nonempty)
    (P : Finset (X × X)) (score : X × X → ℝ) : meanScore S P score = meanScore T P score := by
  simp only [meanScore, hS, hT, true_and]

/-- The reported mean is `0` when the patch is empty. -/
theorem meanScore_empty (P : Finset (X × X)) (score : X × X → ℝ) :
    meanScore (∅ : Finset N) P score = 0 := by
  simp [meanScore]

/-- The four means of the counterfactual `2 × 2` matrix, in the field order
`⟨sufficiency, necessity, completeness, independence⟩`: first the in-circuit column, then the
out-of-circuit column. -/
structure CfMatrix where
  /-- Mean sufficiency (denoising, in-circuit patch). -/
  suff : ℝ
  /-- Mean necessity (noising, in-circuit patch). -/
  nec : ℝ
  /-- Mean completeness (denoising, out-of-circuit patch). -/
  compl : ℝ
  /-- Mean independence (noising, out-of-circuit patch). -/
  indep : ℝ

/-- The counterfactual matrix of the node mask `S` on the pairs `P`. The out-of-circuit neurons
are the complement `Sᶜ`. Only the node mask enters: no edge of the subcircuit appears here. -/
noncomputable def cfMatrix [Fintype N] [DecidableEq N] (M : PatchModel X N) (S : Finset N)
    (P : Finset (X × X)) : CfMatrix where
  suff := meanScore S P (sufficiency M S)
  nec := meanScore S P (necessity M S)
  compl := meanScore Sᶜ P (completeness M Sᶜ)
  indep := meanScore Sᶜ P (independence M Sᶜ)

/-! ### Canonical pairs -/

/-- The **canonical pairs** of `create_canonical_counterfactual_pairs`: all ordered pairs of
canonical inputs on which the full model outputs different bits. The first entry is the clean
input and the second the corrupted one. -/
noncomputable def canonicalPairs [DecidableEq X] (M : PatchModel X N) (C : Finset X) :
    Finset (X × X) :=
  (C ×ˢ C).filter fun p => outBit (M.logit p.1) ≠ outBit (M.logit p.2)

/-- A set of pairs is **swap-closed** when it contains `(k, c)` whenever it contains `(c, k)`. -/
def SwapClosed (P : Finset (X × X)) : Prop := ∀ p ∈ P, p.swap ∈ P

/-- The canonical pairs are swap-closed. -/
theorem canonicalPairs_swapClosed [DecidableEq X] (M : PatchModel X N) (C : Finset X) :
    SwapClosed (canonicalPairs M C) := by
  intro p hp
  simp only [canonicalPairs, Finset.mem_filter, Finset.mem_product, Prod.fst_swap,
    Prod.snd_swap] at hp ⊢
  exact ⟨hp.1.symm, Ne.symm hp.2⟩

end WhichCircuit
