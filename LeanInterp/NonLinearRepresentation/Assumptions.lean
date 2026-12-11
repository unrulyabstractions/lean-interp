import LeanInterp.NonLinearRepresentation.Abstraction

/-!
# The assumptions of Theorem 1 (Sutter et al., Appendix F)

Theorem 1 says that, under five assumptions, every algorithm is an input-restricted distributed
abstraction of every network. This file states the assumptions as printed, Definition 10, and the
hypotheses we add.

* **Assumption 1** (countable inputs): `Countable X`, used as an instance.
* **Assumption 2** (input-injectivity in all layers): the map from inputs to each hidden layer is
  injective (`InputInjective`).
* **Assumption 3** (strict output-surjectivity in all layers): from each hidden layer, every class
  is the strict `argmax` of the rest of the network at some activation (`StrictOutputSurjective`,
  built on **Definition 10**, `StrictlySurjective`).
* **Assumption 4** (matchable partial orderings): each inner node gets its own neuron, nodes that
  come earlier in the algorithm sit in earlier layers, and every hidden layer keeps one neuron
  unused (`MatchableOrdering`).
* **Assumption 5** (the network solves the task): `argmax p_N(· | x) = T(x)` (`SolvesTask`). The
  algorithm represents the task when `f_A(x) = T(x)` (Section 2.1, `Algorithm.Computes`).

`argmax` is a fixed function from scores to classes. Definition 10 asks for outputs that are read
the same way "no matter how ties are broken", so we only assume that `argmax` returns the strict
maximiser when there is one (`IsArgmax`). Every result holds for every tie-breaking rule.

Theorem 1 uses four hypotheses beyond Assumptions 1 to 5. Each is implicit in the paper.

* `IsArgmax`: `argmax` returns the strict maximiser when there is one.
* `ValueBound`: every node value set is nonempty and has at most continuum cardinality.
* `LayersContinuous`: every layer map and the head are continuous. Appendix F uses this inside the
  proof of Lemma 6 ("given continuity of neural networks").
* `Finite Y`: there are finitely many classes, which the paper needs to write the output as a
  point of a simplex.

Our proof of Theorem 1 uses continuity, finite `Y` and Assumption 3 only through `FreshRoom`: from
every hidden layer, each class is predicted at uncountably many activations of the last hidden
layer.

Notation: `f^{:ℓ}(x)` is the activation of layer `ℓ` on input `x`, `f^{ℓ:}` runs the network from
layer `ℓ` to the output scores, and `f^{ℓ:L}` runs it from layer `ℓ` to the last hidden layer `L`.

## Main declarations

* `Network.hidden`: `f^{:ℓ}(x)` of Equation (17), the activations without interventions.
* `Network.fwd`: the layers from `ℓ` to the last hidden layer `L`.
* `InputInjective`, `StrictlySurjective`, `StrictOutputSurjective`, `MatchableOrdering`,
  `SolvesTask`, `Algorithm.Computes`: Assumptions 2 to 5 and Definition 10.
* `Network.strictSet`: the activations that a layer classifies as `y` (Lemma 6).
* `IsArgmax`, `ValueBound`, `LayersContinuous`, `FreshRoom`: the reading of `argmax`, the added
  hypothesis, continuity, and what the proof uses of continuity.
-/

namespace NonLinearRepresentation

open Cardinal

variable {X Y Node : Type} {Val : Node → Type}

namespace Network

variable (N : Network X Y)

/-- **`f^{:ℓ}(x)` (Equation 17)**: the activations of hidden layer `ℓ` on input `x`, without
interventions. -/
def hidden (x : X) : (ℓ : ℕ) → N.Hid ℓ
  | 0 => 0
  | 1 => N.embed x
  | ℓ + 2 => N.step (ℓ + 1) (hidden x (ℓ + 1))

/-- Each later hidden layer applies the layer map to the previous one. -/
theorem hidden_succ (x : X) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    N.hidden x (ℓ + 1) = N.step ℓ (N.hidden x ℓ) := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  rfl

/-- Running the rest of the network from any hidden layer gives the output scores `p_N(· | x)`. -/
theorem rest_hidden (x : X) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hL : ℓ ≤ N.L) :
    N.rest ℓ (N.hidden x ℓ) = N.outputScores x := by
  induction ℓ, h1 using Nat.le_induction with
  | base => rfl
  | succ ℓ h1 ih =>
    rw [← ih (by omega), N.rest_step (ℓ := ℓ) (by omega), N.hidden_succ x h1]

/-- The auxiliary recursion behind `fwd`: apply `k` layer maps starting at layer `ℓ`, and read the
result as an activation of the last hidden layer `L`. -/
def fwdAux : (k : ℕ) → (ℓ : ℕ) → N.Hid ℓ → N.Hid N.L
  | 0, ℓ => fun h ↦ if hℓ : ℓ = N.L then hℓ ▸ h else 0
  | k + 1, ℓ => fun h ↦ fwdAux k (ℓ + 1) (N.step ℓ h)

/-- **`f^{ℓ:L}`**: run an activation of hidden layer `ℓ` through the layer maps up to the last
hidden layer `L`. -/
def fwd (ℓ : ℕ) : N.Hid ℓ → N.Hid N.L := N.fwdAux (N.L - ℓ) ℓ

/-- From the last hidden layer, `fwd` does nothing. -/
theorem fwd_L (h : N.Hid N.L) : N.fwd N.L h = h := by
  simp [fwd, fwdAux]

/-- Running forward from layer `ℓ < L` is applying `f^ℓ` and running forward from `ℓ + 1`. -/
theorem fwd_step {ℓ : ℕ} (hℓ : ℓ < N.L) (h : N.Hid ℓ) :
    N.fwd ℓ h = N.fwd (ℓ + 1) (N.step ℓ h) := by
  obtain ⟨k, hk⟩ : ∃ k, N.L - ℓ = k + 1 := ⟨N.L - ℓ - 1, by omega⟩
  have hk' : N.L - (ℓ + 1) = k := by omega
  rw [fwd, hk, fwdAux, fwd, hk']

/-- The rest of the network from layer `ℓ` is the head applied after running forward to `L`. -/
theorem rest_eq_rest_fwd {ℓ : ℕ} (hL : ℓ ≤ N.L) :
    ∀ h : N.Hid ℓ, N.rest ℓ h = N.rest N.L (N.fwd ℓ h) := by
  induction hL using Nat.decreasingInduction with
  | self => exact fun h ↦ by rw [fwd_L]
  | of_succ ℓ hℓ ih => exact fun h ↦ by rw [N.rest_step hℓ, N.fwd_step hℓ, ih]

/-- Running the activations of an input forward from layer `ℓ` gives its last hidden layer. -/
theorem fwd_hidden (x : X) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hL : ℓ ≤ N.L) :
    N.fwd ℓ (N.hidden x ℓ) = N.hidden x N.L := by
  induction hL using Nat.decreasingInduction with
  | self => exact N.fwd_L _
  | of_succ ℓ hℓ ih => rw [N.fwd_step hℓ, ← N.hidden_succ x h1, ih (by omega)]

end Network

/-- **Assumption 2 (input-injectivity in all layers).** For every hidden layer `ℓ`, distinct inputs
give distinct activations `f^{:ℓ}(x)`. -/
def InputInjective (N : Network X Y) : Prop :=
  ∀ ℓ, 1 ≤ ℓ → ℓ ≤ N.L → Function.Injective fun x ↦ N.hidden x ℓ

/-- **Definition 10 (strict surjectivity).** Every class `y` is the strict maximiser of the scores
`f h` at some point `h`. The paper calls `argmax ∘ f` strictly surjective in this case, since `y` is
then predicted at `h` however ties are broken. -/
def StrictlySurjective {H : Type} (f : H → Y → ℝ) : Prop :=
  ∀ y, ∃ h, ∀ y', y' ≠ y → f h y' < f h y

/-- The activations of hidden layer `ℓ` that the rest of the network classifies as `y` however ties
are broken: `y` is the strict maximiser of `f^{ℓ:}(h)`. Lemma 6 calls this set `H^{(y⋆)}_{ψ_ℓ}`. -/
def Network.strictSet (N : Network X Y) (ℓ : ℕ) (y : Y) : Set (N.Hid ℓ) :=
  {h | ∀ y', y' ≠ y → N.rest ℓ h y' < N.rest ℓ h y}

/-- **Assumption 3 (strict output-surjectivity in all layers).** From every hidden layer, the rest
of the network `f^{ℓ:}` composed with `argmax` is strictly surjective. -/
def StrictOutputSurjective (N : Network X Y) : Prop :=
  ∀ ℓ, 1 ≤ ℓ → ℓ ≤ N.L → StrictlySurjective (N.rest ℓ)

/-- The reading of `argmax`: it returns the strict maximiser of the scores whenever there is one.
How it breaks ties is left open. -/
def IsArgmax (argmax : (Y → ℝ) → Y) : Prop :=
  ∀ p y, (∀ y', y' ≠ y → p y' < p y) → argmax p = y

/-- **Assumption 4 (matchable partial orderings).** Each inner node `η` gets a single neuron
`slot η` in a hidden layer. Distinct nodes get distinct neurons. A node that comes earlier in the
algorithm sits in an earlier layer. Every hidden layer keeps at least one neuron that no node uses
(`ψ_⊥ ∩ ψ_ℓ ≠ ∅`). -/
structure MatchableOrdering (A : Algorithm X Y Node Val) (N : Network X Y) where
  /-- The neuron `ψ_η` assigned to inner node `η`. -/
  slot : Node → N.Latent
  /-- Distinct nodes get distinct neurons. -/
  slot_injective : Function.Injective slot
  /-- Every node sits in a hidden layer `1, …, L`. -/
  slot_layer : ∀ η, 1 ≤ (slot η).1 ∧ (slot η).1 ≤ N.L
  /-- The assignment respects the order of the algorithm: `η ≺ η'` implies `ψ_η ≺ ψ_η'`. -/
  respects : ∀ η η', A.prec η η' → (slot η).1 < (slot η').1
  /-- Every hidden layer has a neuron that no node uses. -/
  unused : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ N.L → ∃ i : Fin (N.width ℓ), ∀ η, slot η ≠ ⟨ℓ, i⟩

/-- **Assumption 5 (the network solves the task).** On every input, the network predicts `T(x)`. -/
def SolvesTask (N : Network X Y) (argmax : (Y → ℝ) → Y) (T : X → Y) : Prop :=
  ∀ x, argmax (N.outputScores x) = T x

/-- The algorithm represents the task `T` (Section 2.1): without interventions it outputs `T(x)`. -/
def Algorithm.Computes (A : Algorithm X Y Node Val) (T : X → Y) : Prop := ∀ x, A.compute x = T x

/-- **Added hypothesis: bounded node values.** Every inner node has at least one value and at most
continuum many. Definition 1 asks `τ` to be surjective onto the algorithm states, and `τ` reads
each node off finitely many real numbers, so a node with more values than `ℝ` has no surjective
`τ_η` (`valueBound_of_isTauAbstractionOn` in `Necessity.lean`). -/
def ValueBound (Val : Node → Type) : Prop := ∀ η, Nonempty (Val η) ∧ #(Val η) ≤ 𝔠

/-- **Continuity of the network** (used in the proof of Lemma 6): every hidden layer map `f^ℓ`
(`1 ≤ ℓ < L`) and the head `f^L` are continuous. -/
def LayersContinuous (N : Network X Y) : Prop :=
  (∀ ℓ, 1 ≤ ℓ → ℓ < N.L → Continuous (N.step ℓ)) ∧ Continuous N.head

/-- **Room for fresh activations.** For every hidden layer `ℓ` and class `y`, the image under
`f^{ℓ:L}` of the activations of layer `ℓ` classified as `y` is uncountable. The proof of Theorem 1
needs it to give every intervened run its own activation, one whose image in the last hidden layer
no reachable run uses. This is what the proof uses of Lemma 6. `freshRoom_of_continuous` derives it
from continuity, finitely many classes and Assumptions 2 and 3. -/
def FreshRoom (N : Network X Y) : Prop :=
  ∀ ℓ, 1 ≤ ℓ → ℓ ≤ N.L → ∀ y, ¬ (N.fwd ℓ '' N.strictSet ℓ y).Countable

/-- An activation classified as `y` at layer `ℓ` is still classified as `y` at the last hidden
layer. -/
theorem Network.fwd_mem_strictSet {N : Network X Y} {ℓ : ℕ} (hL : ℓ ≤ N.L) {y : Y}
    {h : N.Hid ℓ} : N.fwd ℓ h ∈ N.strictSet N.L y ↔ h ∈ N.strictSet ℓ y := by
  simp only [Network.strictSet, Set.mem_ofPred_eq, N.rest_eq_rest_fwd hL h]

/-- An `argmax` that returns strict maximisers is onto: class `y` is the `argmax` of the indicator
scores of `y`. -/
theorem IsArgmax.surjective {argmax : (Y → ℝ) → Y} (h : IsArgmax argmax) :
    Function.Surjective argmax := by
  classical
  intro y
  refine ⟨fun y' ↦ if y' = y then 1 else 0, h _ y fun y' hy' ↦ ?_⟩
  simp [hy']

end NonLinearRepresentation
