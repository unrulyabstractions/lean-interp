import LeanInterp.Bridges.WhichCircuitCausal
import LeanInterp.Bridges.IdentifiabilityGeiger

/-!
# Bridge: sufficiency is interchange intervention accuracy for the input-copy abstraction

The sequence "Which Circuit is it?" scores the **sufficiency** of a node mask `S` (a set of hidden
neurons) on a pair `(clean, corrupted)` of inputs with different output bits. It runs the
corrupted input, patches the neurons of `S` with their clean activations, and scores `1` when the
output bit becomes the clean bit (`WhichCircuit.sufficiency`). The output bit of a logit is `true`
when the logit is positive (`outBit`).

**Interchange intervention accuracy (IIA)** compares a network with a simpler high-level model. An
**alignment** says which neurons stand for which high-level variable. IIA performs the same swap in
both models: it copies a variable (and its neurons) from a source run into a base run. It then
counts how often the two outputs agree. This file proves that sufficiency is such an accuracy for
one high-level model, the **input-copy abstraction** below, and one alignment.

**The high-level model.** `specModel g` has an input, a middle variable that copies the input, and
an output `g(mid)`. It says "the output is `g` of the input".

**The alignment.** The hidden neurons of `S` stand for the middle variable (`hiddenGroup S`). The
input stands for the input, and the output logit stands for the output bit through its sign. The
hidden neurons outside `S` stand for no high-level variable. An interchange on the middle variable
from a source then predicts the output `g(source)`.

**Why the identity holds.** The middle variable copies the input, so the high-level model has no
intermediate step. Its prediction `g(source)` is the clean bit, and the sufficiency test asks for
the clean bit. The two agree term by term by the choice of abstraction. So the identity restates
sufficiency in the vocabulary of IIA. It is not evidence that `S` computes an intermediate variable
of an algorithm. That would need a high-level model whose middle variable is not the input.

**Orientation of pairs.** In a pair `p`, `p.1` is the clean input and the source of the
interchange, and `p.2` is the corrupted input and its base. Méloux's `iia` sums over
(base, source); on all pairs the two orders give the same sum.

**The results.** Take pairs with different full-model bits, and a `g` that gives each clean input
its full-model bit.
* For every node mask, the mean sufficiency equals the IIA of this alignment on the pairs
  (`meanSufficiency_eq_iiaOn`; `sufficiency_eq_iiaOn` on the **canonical pairs**, the ordered
  pairs of corners of the unit square whose full-network bits differ).
* The mean sufficiency is `1` exactly when the pair set is nonempty and the high-level model
  agrees with the network at the output on every aligned interchange of the pairs
  (`sufficiency_eq_one_iff_agreesOnInterchanges`).
* For the empty pair set the agreement holds and the score is `0`
  (`agreesOnInterchanges_empty_not_perfect`).
* On the sequence's XOR network (`WhichCircuit.xorNet`, hidden neurons `h₀, h₁, h₂`), the node mask
  `{h₀, h₁}` has IIA `1` and its complement has IIA `0` (`xorNet_iia_xorMask`, `xorNet_iia_compl`).

**Relation to Méloux and Geiger.** We use Méloux et al.'s IIA (`Identifiability.iia`,
Definition 6), restricted to a finite set of pairs (`iiaOn`; on all pairs it is `iia`,
`iia_eq_iiaOn_univ`). It runs on **systems** (`Identifiability.System`): maps from an input and
some forced values to a full run. Both models become systems through Geiger causal models
(`Bridges.IdentifiabilityGeiger.toSystem`), so every run is the solution of a Geiger model under a
hard intervention. Geiger's Definition 48 would also need a **cell map** for the middle variable: a
function that reads an input back from the activations of `S`. A network need not have one. IIA
never reads such a map (`Identifiability.iiaOf_eq_of_group_eq`). So `AgreesOnInterchanges` is
agreement at the output on the aligned interchanges of the pairs, the condition that IIA tests. It
is not Geiger's constructive abstraction (Definition 33).

## Main declarations

* `SpecVar`, `SpecVal`, `specModel`, `specInput`, `midSetting`, `midTarget`,
  `solve_spec_interchange`: the high-level model and its interchange.
* `lowSystem`, `specSystem`, `hiddenGroup`, `lowSystem_interchange`, `specSystem_interchange`.
* `iiaOn`, `iia_eq_iiaOn_univ`, `iiaOn_eq_one_iff`.
* `meanSufficiency_eq_iiaOn_of_interchange`, `iiaOn_spec_eq_one_iff`: the core argument, for any
  network whose interchanges are patches. The two-layer file reuses it.
* `netOut_interchange`, `meanSufficiency_eq_iiaOn`, `sufficiency_eq_iiaOn`: sufficiency is IIA for
  the input-copy abstraction.
* `AgreesOnInterchanges`, `agreesOnInterchanges_iff`,
  `sufficiency_eq_one_iff_agreesOnInterchanges`, `agreesOnInterchanges_empty_not_perfect`:
  perfect sufficiency is agreement on every aligned interchange.
* `xorNet_iia_xorMask`, `xorNet_iia_compl`: the XOR instances.
-/

namespace Bridges.WhichCircuitCausal

open CausalAbstraction WhichCircuit Identifiability
open Bridges.IdentifiabilityGeiger (toSystem asPartial toSystem_run toSystem_read)

variable {X : Type}

/-! ## The high-level model "output = g(input)" -/

/-- The variables of the high-level model: an input, a middle variable, and an output. -/
inductive SpecVar where
  /-- The input. -/
  | input
  /-- The middle variable, a copy of the input. The circuit's neurons are aligned with it. -/
  | mid
  /-- The output bit. -/
  | output

/-- The values of the high-level variables: inputs for the input and the middle variable, a bit
for the output. -/
-- Reducible, like `NetVal`.
@[reducible] def SpecVal (X : Type) : SpecVar → Type
  | .input => X
  | .mid => X
  | .output => Bool

/-- Every high-level variable has a value, once the input type has one. -/
instance instNonemptySpecVal {X : Type} [Nonempty X] : ∀ v : SpecVar, Nonempty (SpecVal X v)
  | .input => ‹Nonempty X›
  | .mid => ‹Nonempty X›
  | .output => ⟨false⟩

/-- **The high-level model "output = g(input)".** The input has a constant mechanism, the default
input. The middle variable copies the input. The output is `g` of the middle variable. -/
def specModel [Inhabited X] (g : X → Bool) : CausalModel (SpecVal X) where
  mech
    | .input => fun _ ↦ (default : X)
    | .mid => fun v ↦ v .input
    | .output => fun v ↦ g (v .mid)

/-- The hard intervention that sets the high-level input to `x`. -/
def specInput (x : X) : PartialSetting (SpecVal X)
  | .input => some x
  | _ => none

/-- The hard intervention that sets the middle variable to `m`. -/
def midSetting (m : X) : PartialSetting (SpecVal X)
  | .mid => some m
  | _ => none

/-- The target set of a high-level interchange intervention: the middle variable. -/
def midTarget : SpecVar → Option (Fin 1)
  | .mid => some 0
  | _ => none

/-- The high-level setting with input `x`, middle value `m` and output `g m`. -/
def specSetting (g : X → Bool) (x m : X) : TotalSetting (SpecVal X)
  | .input => x
  | .mid => m
  | .output => g m

/-- The order of evaluation of the high-level model. -/
def specRank : SpecVar → ℕ
  | .input => 0
  | .mid => 1
  | .output => 2

/-- The high-level model is recursive, so every hard intervention has one solution. -/
theorem specModel_isRecursive [Inhabited X] (g : X → Bool) : (specModel g).IsRecursive := by
  refine ⟨InvImage (· < ·) specRank, InvImage.wf specRank Nat.lt_wfRel.wf, fun Y v w hvw ↦ ?_⟩
  cases Y with
  | input => rfl
  | mid => exact hvw .input (by simp [InvImage, specRank])
  | output =>
    change g (v .mid) = g (w .mid)
    rw [hvw .mid (by simp [InvImage, specRank])]

/-- Under "input `x`, then middle variable `m`", the high-level solution is `(x, m, g m)`. -/
theorem solve_spec_mid [Inhabited X] (g : X → Bool) (x m : X) :
    ((specModel g).intervene (hard (specInput x * midSetting m))).solve = specSetting g x m := by
  refine CausalModel.solve_eq _ ((specModel_isRecursive g).hard _).existsUnique_solution ?_
  rw [mem_solutions_hard]
  -- Fixed variables take their fixed values; free variables satisfy their mechanisms.
  refine ⟨fun Y y hY ↦ ?_, fun Y hY ↦ ?_⟩
  · cases Y <;> simp_all [PartialSetting.mul_apply, specInput, midSetting, specSetting]
  · cases Y <;> simp_all [PartialSetting.mul_apply, specInput, midSetting]
    rfl

/-- Under the input intervention `x` alone, the high-level solution is `(x, x, g x)`. -/
theorem solve_spec_input [Inhabited X] (g : X → Bool) (x : X) :
    ((specModel g).intervene (hard (specInput x))).solve = specSetting g x x := by
  refine CausalModel.solve_eq _ ((specModel_isRecursive g).hard _).existsUnique_solution ?_
  rw [mem_solutions_hard]
  -- Fixed variables take their fixed values; free variables satisfy their mechanisms.
  refine ⟨fun Y y hY ↦ ?_, fun Y hY ↦ ?_⟩
  · cases Y <;> simp_all [specInput, specSetting]
  · cases Y <;> simp_all [specInput] <;> rfl

/-- **The high-level interchange.** The interchange intervention from the source input `src` on
the middle variable, on top of the input `base`, gives the solution `(base, src, g src)`. The
output is `g` of the source. -/
theorem solve_spec_interchange [Inhabited X] (g : X → Bool) (src base : X) :
    ((specModel g).intervene (hard (specInput base *
      interchangeIntervention (specModel g) (fun _ ↦ specInput src) midTarget))).solve =
      specSetting g base src := by
  have h : interchangeIntervention (specModel g) (fun _ ↦ specInput src) midTarget =
      midSetting src := by
    ext v
    cases v <;> simp [interchangeIntervention, midTarget, midSetting, solve_spec_input, specSetting]
  rw [h, solve_spec_mid]

/-! ## Both models as Méloux systems -/

/-- **The network as a Méloux system**: on the input `x` with some variables forced, solve its
causal model under "input `x`, then the forced values" (`toSystem`). -/
noncomputable def lowSystem {N : Type*} [Inhabited X] (M : OneHiddenModel X N) :
    System X (NetVar N) (NetVal X N) :=
  toSystem (toCausalModel M) inputSetting

/-- **The high-level model as a Méloux system**, in the same way. -/
noncomputable def specSystem [Inhabited X] (g : X → Bool) : System X SpecVar (SpecVal X) :=
  toSystem (specModel g) specInput

/-- The hidden neurons of `S` as a set of variables. It is Méloux's group of neurons for the
middle variable, and Geiger's cell of the middle variable. -/
def hiddenGroup {N : Type*} (S : Finset N) : Set (NetVar N) := {v | ∃ n ∈ S, v = .hidden n}

variable {N : Type*} [DecidableEq N]

/-- Copying the group of `S` from the run on `src` is the patch of `S` with `src`'s
activations. -/
theorem lowSystem_patch [Inhabited X] (M : OneHiddenModel X N) (S : Finset N) (src : X) :
    asPartial ((lowSystem M).patch src (hiddenGroup S)) = patchSetting S (M.hidden src) := by
  refine PartialSetting.ext fun v ↦ ?_
  cases v with
  | input => simp [asPartial, System.patch, hiddenGroup, patchSetting]
  | hidden n =>
    by_cases hn : n ∈ S <;>
      simp [asPartial, System.patch, hiddenGroup, patchSetting, hn, lowSystem, toSystem_read,
        solve_input, runSetting]
  | output => simp [asPartial, System.patch, hiddenGroup, patchSetting]

/-- **The low-level interchange of Méloux's Definition 5**: on the base input with the group of
`S` copied from the source, the network's run has `src`'s activations on `S` and `base`'s
elsewhere. -/
theorem lowSystem_interchange [Inhabited X] (M : OneHiddenModel X N) (S : Finset N)
    (src base : X) : (lowSystem M).interchange base src (hiddenGroup S) =
      runSetting M base (merge S (M.hidden src) (M.hidden base)) := by
  have h := lowSystem_patch M S src
  unfold lowSystem at h ⊢
  rw [System.interchange, toSystem_run, h, solve_patch]

/-- **The high-level interchange of Méloux's Definition 5**: on the base input with the middle
variable copied from the source, the high-level run is `(base, src, g src)`. -/
theorem specSystem_interchange [Inhabited X] (g : X → Bool) (src base : X) :
    (specSystem g).interchange base src {SpecVar.mid} = specSetting g base src := by
  have h : asPartial ((specSystem g).patch src {SpecVar.mid}) = midSetting src := by
    refine PartialSetting.ext fun v ↦ ?_
    cases v <;>
      simp [asPartial, System.patch, midSetting, specSystem, toSystem_read, solve_spec_input,
        specSetting]
  unfold specSystem at h ⊢
  rw [System.interchange, toSystem_run, h, solve_spec_mid]

/-! ## Interchange intervention accuracy on a set of pairs -/

section IIAOn

variable {In InL VL ι O : Type*} {ValL : VL → Type*} {Val : ι → Type*} [DecidableEq O]

/-- **IIA on a finite set of pairs.** Méloux's Definition 6 averages over all (base, source) pairs
of inputs. Here we average over a finite set `P` of pairs `(src, base)`. The arguments follow
`Identifiability.iia`: `Nw` is the network and `A` the high-level algorithm, both as systems;
`embed` turns a high-level input into a network input; `k` is the high-level variable and `group`
its neurons; `highOut` and `lowOut` read the two outputs as values of one type `O`. On each pair,
intervene on `k` in `A` and on `group` in `Nw`, both from the source `src` on top of the base
`base`, and score `1` when the two outputs agree. On the empty set the value is `0`. -/
noncomputable def iiaOn (Nw : System InL VL ValL) (A : System In ι Val) (embed : In → InL)
    (group : Set VL) (k : ι) (highOut : (∀ j, Val j) → O) (lowOut : (∀ v, ValL v) → O)
    (P : Finset (In × In)) : ℝ :=
  (∑ p ∈ P, if highOut (A.interchange p.2 p.1 {k}) =
      lowOut (Nw.interchange (embed p.2) (embed p.1) group) then (1 : ℝ) else 0) / P.card

/-- **On all pairs, `iiaOn` is Méloux's IIA.** -/
theorem iia_eq_iiaOn_univ [Fintype In] (Nw : System InL VL ValL) (A : System In ι Val)
    (embed : In → InL) (group : Set VL) (k : ι) (highOut : (∀ j, Val j) → O)
    (lowOut : (∀ v, ValL v) → O) :
    iia Nw A embed group k highOut lowOut =
      iiaOn Nw A embed group k highOut lowOut Finset.univ := by
  -- Swap the order of the double sum, and write `1 / n²` as a division by `n · n`.
  rw [iia, iiaOn, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm,
    Finset.card_product, Finset.card_univ, Nat.cast_mul, ← sq, one_div, inv_mul_eq_div]
  congr! 4

/-- **Perfect IIA on a set of pairs.** IIA on `P` is `1` exactly when `P` is nonempty and the two
outputs agree on every pair of `P`. -/
theorem iiaOn_eq_one_iff (Nw : System InL VL ValL) (A : System In ι Val) (embed : In → InL)
    (group : Set VL) (k : ι) (highOut : (∀ j, Val j) → O) (lowOut : (∀ v, ValL v) → O)
    (P : Finset (In × In)) :
    iiaOn Nw A embed group k highOut lowOut P = 1 ↔ P.Nonempty ∧ ∀ p ∈ P,
      highOut (A.interchange p.2 p.1 {k}) =
        lowOut (Nw.interchange (embed p.2) (embed p.1) group) := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp [iiaOn]
  have hcard : (P.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hP.card_pos.ne'
  rw [iiaOn, div_eq_one_iff_eq hcard, Finset.sum_boole, Nat.cast_inj, Finset.card_filter_eq_iff]
  exact ⟨fun h ↦ ⟨hP, h⟩, And.right⟩

end IIAOn

/-! ## Sufficiency as IIA for the input-copy abstraction -/

/-- The read-out of the high-level output bit. -/
def specOut (a : ∀ v, SpecVal X v) : Bool := a .output

/-- The read-out of the network's output: the bit of the output logit. -/
noncomputable def netOut (v : ∀ w, NetVal X N w) : Bool := outBit (v .output)

/-- The IIA of the alignment of `S` with the middle variable, on the pairs `P`. -/
noncomputable def circuitIIA [Inhabited X] (M : OneHiddenModel X N) (S : Finset N) (g : X → Bool)
    (P : Finset (X × X)) : ℝ :=
  iiaOn (lowSystem M) (specSystem g) id (hiddenGroup S) SpecVar.mid specOut netOut P

/-- The outcome of one aligned interchange: the high-level output is `g src`, and the network's
output bit is the bit of the sequence's patched logit. -/
theorem interchange_outputs [Inhabited X] (M : OneHiddenModel X N) (S : Finset N) (g : X → Bool)
    (src base : X) :
    specOut ((specSystem g).interchange base src {SpecVar.mid}) = g src ∧
      netOut ((lowSystem M).interchange base src (hiddenGroup S)) =
        outBit (M.toPatchModel.patched S src base) := by
  rw [specSystem_interchange, lowSystem_interchange]
  exact ⟨rfl, rfl⟩

/-- Patching no neuron leaves the base run's logit. -/
theorem patched_empty (M : OneHiddenModel X N) (src base : X) :
    M.toPatchModel.patched ∅ src base = M.toPatchModel.logit base := by
  have hmerge : merge ∅ (M.hidden src) (M.hidden base) = M.hidden base := by
    funext n
    simp [merge]
  simp only [OneHiddenModel.toPatchModel, hmerge]

section AnyNetwork

/-! ### The core argument, for any network whose interchanges are patches

The two results below need only two facts about the network. Its interchange on the group `G`
from `src` over `base` has the output bit of the patched logit on the node mask `S`. Patching no
neuron leaves the base logit. The one-layer theorems below and the two-layer theorems of
`WhichCircuitCausalTwoHiddenIIA.lean` are instances. -/

omit [DecidableEq N]
variable {VL : Type*} {ValL : VL → Type*}

/-- **Sufficiency is IIA for the input-copy abstraction, for any network whose interchanges are
patches.** Let `PM` be the network's patchable model and `Nw` the same network as a Méloux system.
Suppose the interchange of `Nw` on the group `G` has the output bit of the patched logit on `S`
(`hlow`), and patching no neuron leaves the base logit (`hempty`). Let the pairs of `P` have
different full-model bits, and let `g` give each clean input its full-model bit. Then the mean
sufficiency of `S` on `P` equals the IIA on `P` of the alignment of `G` with the middle variable of
"output = `g`(input)". -/
theorem meanSufficiency_eq_iiaOn_of_interchange [Inhabited X] (PM : PatchModel X N)
    (Nw : System X VL ValL) (G : Set VL) (lowOut : (∀ v, ValL v) → Bool) (S : Finset N)
    (P : Finset (X × X)) (g : X → Bool)
    (hlow : ∀ src base, lowOut (Nw.interchange base src G) = outBit (PM.patched S src base))
    (hempty : ∀ src base, PM.patched ∅ src base = PM.logit base)
    (hbits : ∀ p ∈ P, outBit (PM.logit p.1) ≠ outBit (PM.logit p.2))
    (hg : ∀ p ∈ P, g p.1 = outBit (PM.logit p.1)) :
    meanScore S P (sufficiency PM S) =
      iiaOn Nw (specSystem g) id G SpecVar.mid specOut lowOut P := by
  -- On each pair, the IIA term is the sufficiency.
  have hterm : ∀ p ∈ P, (if specOut ((specSystem g).interchange p.2 p.1 {SpecVar.mid}) =
      lowOut (Nw.interchange (id p.2) (id p.1) G) then (1 : ℝ) else 0) = sufficiency PM S p := by
    intro p hp
    rw [id, id, specSystem_interchange, hlow, sufficiency_eq_ite _ _ (hbits p hp)]
    exact if_congr (by rw [specOut, specSetting, hg p hp, eq_comm]) rfl rfl
  have hsum := Finset.sum_congr rfl hterm
  rw [iiaOn, hsum, meanScore]
  -- Split on the guard `S.Nonempty ∧ P.Nonempty` of `meanScore`.
  split_ifs with h
  · rfl
  -- Either the pair set or the node mask is empty; both sides are `0`.
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp
  have hS : S = ∅ := by
    by_contra hS
    exact h ⟨Finset.nonempty_of_ne_empty hS, hP⟩
  subst hS
  have hzero : ∀ p ∈ P, sufficiency PM ∅ p = 0 := by
    intro p hp
    rw [sufficiency_eq_ite _ _ (hbits p hp), hempty]
    exact ite_eq_right (hbits p hp).symm
  rw [Finset.sum_eq_zero hzero, zero_div]

/-- **Perfect IIA, for any network whose interchanges are patches.** Under the hypothesis `hlow`
of `meanSufficiency_eq_iiaOn_of_interchange`, the IIA is `1` exactly when `P` is nonempty and the
patched logit on every pair `(src, base)` of `P` has the bit `g src`. -/
theorem iiaOn_spec_eq_one_iff [Inhabited X] (PM : PatchModel X N) (Nw : System X VL ValL)
    (G : Set VL) (lowOut : (∀ v, ValL v) → Bool) (S : Finset N) (P : Finset (X × X))
    (g : X → Bool)
    (hlow : ∀ src base, lowOut (Nw.interchange base src G) = outBit (PM.patched S src base)) :
    iiaOn Nw (specSystem g) id G SpecVar.mid specOut lowOut P = 1 ↔
      P.Nonempty ∧ ∀ p ∈ P, outBit (PM.patched S p.1 p.2) = g p.1 := by
  rw [iiaOn_eq_one_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun p _ ↦ ?_
  rw [id, id, specSystem_interchange, hlow, eq_comm]
  rfl

end AnyNetwork

/-! ### One hidden layer -/

/-- The network's interchange on the group of `S` has the output bit of the sequence's patched
logit. -/
theorem netOut_interchange [Inhabited X] (M : OneHiddenModel X N) (S : Finset N) (src base : X) :
    netOut ((lowSystem M).interchange base src (hiddenGroup S)) =
      outBit (M.toPatchModel.patched S src base) := by
  rw [lowSystem_interchange]
  rfl

/-- **Sufficiency is interchange intervention accuracy for the input-copy abstraction.** Let every
pair `(clean, corrupted)` in `P` have different full-model bits, and let `g` give each clean input
its full-model bit. Then for every node mask `S`, the sequence's mean sufficiency of `S` on `P`
equals the IIA on `P` of the alignment of `S` with the middle variable of "output = `g`(input)". The
empty node mask is no exception: `meanScore` is `0` when `S` is empty, and
every interchange fails. -/
theorem meanSufficiency_eq_iiaOn [Inhabited X] (M : OneHiddenModel X N) (S : Finset N)
    (P : Finset (X × X)) (g : X → Bool)
    (hbits : ∀ p ∈ P, outBit (M.toPatchModel.logit p.1) ≠ outBit (M.toPatchModel.logit p.2))
    (hg : ∀ p ∈ P, g p.1 = outBit (M.toPatchModel.logit p.1)) :
    meanScore S P (sufficiency M.toPatchModel S) = circuitIIA M S g P :=
  meanSufficiency_eq_iiaOn_of_interchange M.toPatchModel (lowSystem M) (hiddenGroup S) netOut S P
    g (netOut_interchange M S) (patched_empty M) hbits hg

omit [DecidableEq N] in
/-- The clean input of a canonical pair is a canonical input. -/
theorem fst_mem_of_mem_canonicalPairs [DecidableEq X] {M : PatchModel X N} {C : Finset X}
    {p : X × X} (hp : p ∈ canonicalPairs M C) : p.1 ∈ C :=
  (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1

/-- **Sufficiency is IIA for the input-copy abstraction, on the canonical pairs.** For every node
mask `S` and every `g` that matches the full network's bits on the canonical inputs `C`, the
sufficiency entry of the sequence's counterfactual matrix equals the IIA of the alignment of `S`
with the middle variable, over the canonical pairs. -/
theorem sufficiency_eq_iiaOn [Fintype N] [Inhabited X] [DecidableEq X] (M : OneHiddenModel X N)
    (S : Finset N) (C : Finset X) (g : X → Bool)
    (hg : ∀ x ∈ C, g x = outBit (M.toPatchModel.logit x)) :
    (cfMatrix M.toPatchModel S (canonicalPairs M.toPatchModel C)).suff =
      circuitIIA M S g (canonicalPairs M.toPatchModel C) :=
  meanSufficiency_eq_iiaOn M S _ g (fun _ hp ↦ outBit_ne_of_mem_canonicalPairs hp)
    fun p hp ↦ hg p.1 (fst_mem_of_mem_canonicalPairs hp)

/-! ## Perfect sufficiency is agreement on every aligned interchange -/

/-- **The high-level model agrees with the network on the aligned interchanges of `P`.** For each
pair `(src, base)` of `P`, run Geiger's interchange intervention from `src` on the hidden neurons
of `S` on top of `base` (Definition 44) in the network's causal model, and the interchange from
`src` on the middle variable on top of `base` in "output = `g`(input)". The bit of the network's
output equals the high-level output. This is the condition that IIA tests. It is not Geiger's
constructive abstraction (Definition 33), which also needs a cell map for the middle variable. -/
def AgreesOnInterchanges [Inhabited X] (M : OneHiddenModel X N) (S : Finset N) (g : X → Bool)
    (P : Finset (X × X)) : Prop :=
  ∀ p ∈ P, outBit (((toCausalModel M).intervene (hard (inputSetting p.2 *
      interchangeIntervention (toCausalModel M) (fun _ ↦ inputSetting p.1)
        (circuitTargets S)))).solve .output) =
    ((specModel g).intervene (hard (specInput p.2 *
      interchangeIntervention (specModel g) (fun _ ↦ specInput p.1) midTarget))).solve .output

/-- The agreement in plain terms: on every pair `(src, base)`, the patched logit has the bit
`g src`. -/
theorem agreesOnInterchanges_iff [Inhabited X] (M : OneHiddenModel X N) (S : Finset N)
    (g : X → Bool)
    (P : Finset (X × X)) :
    AgreesOnInterchanges M S g P ↔ ∀ p ∈ P, outBit (M.toPatchModel.patched S p.1 p.2) = g p.1 := by
  simp only [AgreesOnInterchanges, solve_interchange, solve_spec_interchange]
  rfl

/-- **Perfect sufficiency is agreement on every aligned interchange.** Under the hypotheses of
`meanSufficiency_eq_iiaOn`, the mean sufficiency of `S` on `P` is `1` exactly when `P` is nonempty
and the high-level model "output = `g`(input)" agrees with the network at the output on every
aligned interchange of `P`. -/
theorem sufficiency_eq_one_iff_agreesOnInterchanges [Inhabited X] (M : OneHiddenModel X N)
    (S : Finset N)
    (P : Finset (X × X)) (g : X → Bool)
    (hbits : ∀ p ∈ P, outBit (M.toPatchModel.logit p.1) ≠ outBit (M.toPatchModel.logit p.2))
    (hg : ∀ p ∈ P, g p.1 = outBit (M.toPatchModel.logit p.1)) :
    meanScore S P (sufficiency M.toPatchModel S) = 1 ↔
      P.Nonempty ∧ AgreesOnInterchanges M S g P := by
  rw [meanSufficiency_eq_iiaOn M S P g hbits hg, circuitIIA,
    iiaOn_spec_eq_one_iff _ _ _ _ S P g (netOut_interchange M S), agreesOnInterchanges_iff]

/-- **The only gap: no pairs.** On the empty set of pairs the agreement holds vacuously, while the
code reports mean sufficiency `0`. So "agreement implies perfect sufficiency" needs a nonempty
pair set, as `sufficiency_eq_one_iff_agreesOnInterchanges` states. -/
theorem agreesOnInterchanges_empty_not_perfect [Inhabited X] (M : OneHiddenModel X N) (S : Finset N)
    (g : X → Bool) :
    AgreesOnInterchanges M S g ∅ ∧
      meanScore S (∅ : Finset (X × X)) (sufficiency M.toPatchModel S) = 0 :=
  ⟨fun _ hp ↦ absurd hp (Finset.notMem_empty _), by simp [meanScore]⟩

/-! ## The XOR network -/

/-- The full XOR network's output bit, as the function `g` of the high-level model. -/
noncomputable def xorBit (x : Fin 2 → ℝ) : Bool := outBit (xorNet.logit x)

/-- The canonical pairs of the XOR network. -/
noncomputable abbrev xorPairs : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  canonicalPairs xorNet.toOneHidden.toPatchModel canonicalInputs

/-- **Sanity check: the node mask `{h₀, h₁}` has IIA `1`.** On the XOR network, the alignment of
`{h₀, h₁}` with the middle variable has IIA `1` over the eight canonical pairs, and the high-level
model agrees with the network on every aligned interchange. The pair set is nonempty, so this is
the non-vacuous side of `sufficiency_eq_one_iff_agreesOnInterchanges`. -/
theorem xorNet_iia_xorMask :
    circuitIIA xorNet.toOneHidden xorMask xorBit xorPairs = 1 ∧
      AgreesOnInterchanges xorNet.toOneHidden xorMask xorBit xorPairs := by
  -- The sequence's `edgeVariants_cfScores` gives sufficiency `1` for this node mask.
  have hsuff : (cfMatrix xorNet.toOneHidden.toPatchModel xorMask xorPairs).suff = 1 := by
    have h := edgeVariants_cfScores.1
    simp only [Subcircuit.cfScores, allVariant] at h
    rw [h]
  have hiia := sufficiency_eq_iiaOn xorNet.toOneHidden xorMask canonicalInputs xorBit
    fun _ _ ↦ rfl
  refine ⟨hiia ▸ hsuff, ?_⟩
  exact ((sufficiency_eq_one_iff_agreesOnInterchanges _ _ _ _
    (fun _ hp ↦ outBit_ne_of_mem_canonicalPairs hp) fun _ _ ↦ rfl).1 hsuff).2

/-- **Sanity check: the complement `{h₂}` has IIA `0`.** Neuron `h₂` has output weight `0`, so
patching it leaves the corrupted output. Every aligned interchange fails, the IIA is `0`, and the
high-level model does not agree with the network on the canonical pairs. -/
theorem xorNet_iia_compl :
    circuitIIA xorNet.toOneHidden xorMaskᶜ xorBit xorPairs = 0 ∧
      ¬ AgreesOnInterchanges xorNet.toOneHidden xorMaskᶜ xorBit xorPairs := by
  have hw : ∀ n ∉ xorMask, xorNet.outWeight n = 0 := by
    intro n hn
    fin_cases n <;> simp_all [xorMask, xorNet]
  have hbits : ∀ p ∈ xorPairs, outBit (xorNet.logit p.1) ≠ outBit (xorNet.logit p.2) :=
    fun _ hp ↦ outBit_ne_of_mem_canonicalPairs hp
  have hsuff : (cfMatrix xorNet.toOneHidden.toPatchModel xorMaskᶜ xorPairs).suff = 0 := by
    -- Neuron `h₂` shows that the complement is nonempty.
    refine meanScore_const ⟨2, by simp [xorMask]⟩ xorNet_pairs_nonempty fun p hp ↦ ?_
    rw [sufficiency_eq_ite _ _ (hbits p hp), xorNet.patched_compl_of_outWeight hw]
    exact ite_eq_right (hbits p hp).symm
  have hiia := sufficiency_eq_iiaOn xorNet.toOneHidden xorMaskᶜ canonicalInputs xorBit
    fun _ _ ↦ rfl
  refine ⟨hiia ▸ hsuff, fun habs ↦ ?_⟩
  have hone := (sufficiency_eq_one_iff_agreesOnInterchanges _ _ _ _ hbits fun _ _ ↦ rfl).2
    ⟨xorNet_pairs_nonempty, habs⟩
  have : (0 : ℝ) = 1 := hsuff.symm.trans hone
  norm_num at this

end Bridges.WhichCircuitCausal
