import LeanInterp.Identifiability.MLP
import LeanInterp.Identifiability.Interchange

/-!
# Identifiability and the two strategies (Méloux et al., Sections 1, 2.3 and 2.4)

**Identifiability** comes from statistics: a model is identifiable when the data determine its
parameters uniquely. The paper carries the word over to explanations (Section 2.4). An
interpretability criterion is **identifiable** when at most one explanation meets it. Two
explanations that both meet the criterion but posit different computational abstractions are
**incompatible**, and their existence makes the criterion non-identifiable.

The paper studies two strategies, each in two steps, and asks four questions (Section 1).

* **Where-then-what.** First find a circuit with zero circuit error. (i) Is the circuit unique?
  Then interpret its neurons by a consistent mapping. (ii) Is the interpretation of a given
  circuit unique?
* **What-then-where.** First pick a candidate algorithm. (iii) Is the algorithm that some mapping
  aligns perfectly unique? Then search the mappings. (iv) For a given algorithm, is the group of
  neurons for each variable unique?

This file states the criteria for multi-layer perceptrons. `XorCircuits.lean`,
`XorInterpretations.lean` and `XorAlignments.lean` answer all four questions with "no" on one small
network.

## Main declarations

* `Identifiable`, `not_identifiable_iff`: Section 2.4.
* `Identifiable.of_pairs_left`, `Identifiable.of_pairs_right`: a strategy whose explanations are
  pairs is identifiable only if each step is.
* `MLP.system`: an MLP as a system with interventions (Appendix A).
* `MLP.IsPerfectCircuit`: zero circuit error on the data (Definition 4, Section 3).
* `MLP.IsInterpretation`: a consistent mapping of a circuit's neurons (Definition 3, Section 3).
* `WhereThenWhat`, `WhatThenWhere`: the two strategies' criteria.
-/

namespace Identifiability

/-- A criterion `valid` on explanations is **identifiable** (Section 2.4) when at most one
explanation meets it. -/
def Identifiable {E : Type*} (valid : E → Prop) : Prop :=
  ∀ e₁ e₂, valid e₁ → valid e₂ → e₁ = e₂

/-- A criterion is **not identifiable** exactly when two different explanations meet it. The
paper calls such explanations incompatible. -/
theorem not_identifiable_iff {E : Type*} {valid : E → Prop} :
    ¬ Identifiable valid ↔ ∃ e₁ e₂, valid e₁ ∧ valid e₂ ∧ e₁ ≠ e₂ := by
  simp [Identifiable]

/-- **The "where" step.** If a two-step criterion on pairs `(w, h)` is identifiable, then so is
its first step, restricted to the `w` that have some valid second component. So a non-unique
circuit (question (i)) or a non-unique algorithm (question (iii)) makes the whole strategy
non-identifiable. -/
theorem Identifiable.of_pairs_left {W H : Type*} {P : W → Prop} {Q : W → H → Prop}
    (h : Identifiable fun e : W × H ↦ P e.1 ∧ Q e.1 e.2) :
    Identifiable fun w ↦ P w ∧ ∃ x, Q w x := by
  rintro w₁ w₂ ⟨hP₁, x₁, hQ₁⟩ ⟨hP₂, x₂, hQ₂⟩
  exact congrArg Prod.fst (h (w₁, x₁) (w₂, x₂) ⟨hP₁, hQ₁⟩ ⟨hP₂, hQ₂⟩)

/-- **The "what" step.** If a two-step criterion on pairs is identifiable, then for each valid
first component the second component is unique. So a non-unique interpretation of a perfect
circuit (question (ii)) or a non-unique mapping of an aligned algorithm (question (iv)) makes the
whole strategy non-identifiable. -/
theorem Identifiable.of_pairs_right {W H : Type*} {P : W → Prop} {Q : W → H → Prop}
    (h : Identifiable fun e : W × H ↦ P e.1 ∧ Q e.1 e.2) {w : W} (hw : P w) :
    Identifiable (Q w) := by
  intro x₁ x₂ h₁ h₂
  exact congrArg Prod.snd (h (w, x₁) (w, x₂) ⟨hw, h₁⟩ ⟨hw, h₂⟩)

/-- **Sanity check: the hypotheses of both pair lemmas hold.** On pairs of natural numbers, the
criterion "the first entry is `0` and the second equals the first" is identifiable. Its first step
is identifiable, and so is its second step at `0`. -/
theorem Identifiable.of_pairs_example :
    (Identifiable fun e : ℕ × ℕ ↦ e.1 = 0 ∧ e.2 = e.1) ∧
      (Identifiable fun w : ℕ ↦ w = 0 ∧ ∃ x : ℕ, x = w) ∧ Identifiable fun x : ℕ ↦ x = 0 := by
  have h : Identifiable fun e : ℕ × ℕ ↦ e.1 = 0 ∧ e.2 = e.1 := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨ha, hb⟩ ⟨hc, hd⟩
    simp only at ha hb hc hd
    simp [ha, hb, hc, hd]
  exact ⟨h, h.of_pairs_left, h.of_pairs_right (P := fun w ↦ w = 0) (Q := fun w x ↦ x = w) rfl⟩

namespace MLP

variable (N : MLP)

/-- An MLP as a **system** (Appendix A): it runs on an input vector with some neurons forced and
returns every neuron's activation. -/
noncomputable def system : System (ℕ → ℝ) Neuron fun _ ↦ ℝ :=
  ⟨fun x forced ↦ N.state forced x⟩

/-- **Perfect circuit** (Section 3): on the data, a set of pairs of bits, the circuit's predicted
bit at the output neuron `out` equals the full network's. Its circuit error (Definition 4) is
zero. -/
def IsPerfectCircuit (data : Finset (Bool × Bool)) (out : Neuron) (C : Circuit N.graph) : Prop :=
  circuitError (fun d ↦ predict (N.circuitState C (bitInput d) out))
    (fun d ↦ predict (N.state (fun _ ↦ none) (bitInput d) out)) data = 0

/-- The network states that a circuit produces on the data. -/
def circuitStates (C : Circuit N.graph) (data : Finset (Bool × Bool)) : Set (Neuron → ℝ) :=
  {h | ∃ d ∈ data, h = N.circuitState C (bitInput d)}

/-- **Interpretation of a circuit** (Section 3). The high-level variables `ι` sit on circuit
neurons, one each (`unit`). Each variable's group is its single neuron, and its parents are the
variables whose neurons feed it inside the circuit. The mapping is consistent (Definition 3) on
the states the circuit produces on the data. -/
def IsInterpretation {ι : Type*} {Val : ι → Type*} (C : Circuit N.graph)
    (data : Finset (Bool × Bool)) (unit : ι → Neuron) (A : GateAlgorithm ι Val)
    (τ : Mapping Neuron ι Val) : Prop :=
  (∀ j, unit j ∈ C.nodes ∧ τ.group j = {unit j}) ∧
    (∀ j p, p ∈ A.parents j ↔ (unit p, unit j) ∈ C.edges) ∧
    ConsistentOn A τ (N.circuitStates C data)

end MLP

/-- **The where-then-what criterion** on an MLP: a perfect circuit together with an
interpretation of it. An explanation is a circuit and a pair (algorithm, mapping). -/
def WhereThenWhat (N : MLP) (data : Finset (Bool × Bool)) (out : Neuron) {ι : Type*}
    {Val : ι → Type*} (unit : ι → Neuron) :
    Circuit N.graph × (GateAlgorithm ι Val × Mapping Neuron ι Val) → Prop :=
  fun e ↦ N.IsPerfectCircuit data out e.1 ∧ N.IsInterpretation e.1 data unit e.2.1 e.2.2

/-- **The what-then-where criterion** on an MLP: a candidate algorithm, drawn from a family
`alg : α → System`, together with a perfect mapping (IIA `1` on every intermediate variable). -/
def WhatThenWhere (N : MLP) {α : Type*} {ι : Type*} {Val : ι → Type*}
    (alg : α → System (Bool × Bool) ι Val) (out : ι) (inner : Set ι) :
    α × Mapping Neuron ι Val → Prop :=
  fun e ↦ IsPerfectMapping N.system (alg e.1) bitInput e.2 out inner

end Identifiability
