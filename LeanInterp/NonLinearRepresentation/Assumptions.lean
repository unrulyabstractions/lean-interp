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

The hypotheses we add are `LayerInjective` (every layer map is injective, which implies
Assumption 2) and `ValueBound` (every node value set is nonempty and has at most continuum
cardinality). The proof of Lemma 6 also uses that the network is continuous; Appendix F states this
in the proof ("given continuity of neural networks").

## Main declarations

* `Network.hidden`: `f^{:ℓ}(x)` of Equation (17), the activations without interventions.
* `InputInjective`, `StrictlySurjective`, `StrictOutputSurjective`, `MatchableOrdering`,
  `SolvesTask`, `Algorithm.Computes`: Assumptions 2 to 5 and Definition 10.
* `Network.strictSet`: the activations that a layer classifies as `y` (Lemma 6).
* `IsArgmax`, `LayerInjective`, `ValueBound`, `IsContinuous`: the reading of `argmax` and the
  added hypotheses.
* `LayerInjective.inputInjective`: the added injectivity implies Assumption 2.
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

end Network

/-- **Assumption 2 (input-injectivity in all layers).** For every hidden layer `ℓ`, distinct inputs
give distinct activations `f^{:ℓ}(x)`. -/
def InputInjective (N : Network X Y) : Prop :=
  ∀ ℓ, 1 ≤ ℓ → ℓ ≤ N.L → Function.Injective fun x ↦ N.hidden x ℓ

/-- **Definition 10 (strict surjectivity).** Composing `f` with `argmax` is strictly surjective when
every class is the strict maximiser of `f` at some point, so that it is predicted however ties are
broken. -/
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

/-- **Added hypothesis: every layer map is injective.** The embedding `f^0` and every hidden layer
map `f^ℓ` (`1 ≤ ℓ < L`) are injective. The proof of Theorem 1 (steps 23 and 32) needs `f^ℓ` to be
injective on activations produced by interventions, which Assumption 2 does not cover. -/
def LayerInjective (N : Network X Y) : Prop :=
  Function.Injective N.embed ∧ ∀ ℓ, 1 ≤ ℓ → ℓ < N.L → Function.Injective (N.step ℓ)

/-- **Added hypothesis: bounded node values.** Every inner node has at least one value and at most
continuum many. Definition 1 asks `τ` to be surjective onto the algorithm states, and `τ` reads
each node off finitely many real numbers, so a node with more values than `ℝ` has no surjective
`τ_η` (see `Counterexamples.lean`). -/
def ValueBound (Val : Node → Type) : Prop := ∀ η, Nonempty (Val η) ∧ #(Val η) ≤ 𝔠

/-- **Continuity of the network** (used in the proof of Lemma 6): from every hidden layer, the rest
of the network is continuous. -/
def IsContinuous (N : Network X Y) : Prop := ∀ ℓ, 1 ≤ ℓ → ℓ ≤ N.L → Continuous (N.rest ℓ)

/-- The added injectivity implies Assumption 2: compositions of injective maps are injective. -/
theorem LayerInjective.inputInjective {N : Network X Y} (h : LayerInjective N) :
    InputInjective N := by
  intro ℓ h1 hL
  induction ℓ, h1 using Nat.le_induction with
  | base => exact h.1
  | succ ℓ h1 ih =>
    intro x x' hx
    simp only [N.hidden_succ _ h1] at hx
    exact ih (by omega) (h.2 ℓ h1 (by omega) hx)

/-- An `argmax` that returns strict maximisers is onto: class `y` is the `argmax` of the indicator
scores of `y`. -/
theorem IsArgmax.surjective {argmax : (Y → ℝ) → Y} (h : IsArgmax argmax) :
    Function.Surjective argmax := by
  classical
  intro y
  refine ⟨fun y' ↦ if y' = y then 1 else 0, h _ y fun y' hy' ↦ ?_⟩
  simp [hy']

end NonLinearRepresentation
