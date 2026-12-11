import LeanInterp.CategoricalCybernetics.Optic
import Mathlib.Algebra.Module.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Parametrised lenses and gradient descent as a controller
(Capucci, Gavranović, Hedges and Rischel, Section 4 and Construction 11)

A **parametrised lens** is a 1-cell of `Para(Lens)`. Its parameter is a pair `(P, Q)`: values
flow forward in `P` and changes flow backward in `Q`. Concretely it has a forward map
`P × X → Y` and a backward map `P × X × Y' → Q × X'`. The backward map returns a change `Q` of the
parameter and a change `X'` of the input.

A **controller** is a lens on the parameter port. **Reparametrising** along it (the 2-cells of
`Para`) makes the parameter port speak to the controller. Reparametrising by **gradient descent**
`gd_α` (Construction 11) turns the change of the parameter into a step `p ↦ p - α • Δp`. This is
how an open learner of Fong, Spivak and Tuyéras sits inside `Para(Lens)`.

* `ParaLens P Q X X' Y Y'`, `ParaLens.id`, `ParaLens.comp`: parametrised lenses on sets, with
  composition.
* `ParaLens.reparam`: reparametrisation along a lens of parameters.
* `gradientDescent`: the lens `gd_α` of Construction 11.
* `ParaLens.reparam_gradientDescent_get`, `ParaLens.reparam_gradientDescent_put`: the forward
  map is unchanged and the parameter moves by the step.
* `scalarNeuron`: the neuron `y = p x`, with a worked step.
-/

universe u

namespace LeanInterp.CategoricalCybernetics

/-- **A parametrised lens** `(X, X') ⇄ (Y, Y')` with parameter port `(P, Q)` (Section 4, concrete
form of a 1-cell of `Para(Lens(Set))`). -/
structure ParaLens (P Q X X' Y Y' : Type u) where
  /-- The forward map `P × X → Y`, written curried. -/
  get : P → X → Y
  /-- The backward map `P × X × Y' → Q × X'`, written curried. It returns a change of the
  parameter and a change of the input. -/
  put : P → X → Y' → Q × X'

namespace ParaLens

variable {P Q P' Q' X X' Y Y' Z Z' : Type u}

/-- **The identity**: the unit parameter port. -/
def id : ParaLens PUnit PUnit X X' X X' := ⟨fun _ x ↦ x, fun _ _ x' ↦ (PUnit.unit, x')⟩

/-- **Composition** (Definition 2, item 3, in `Para(Lens)`). The parameter port of the composite
is the product of the two ports, with the second lens first, as in the paper (`N ⊙ M`). The
backward pass of the second lens runs first and hands its input change to the first. -/
def comp (φ : ParaLens P Q X X' Y Y') (ψ : ParaLens P' Q' Y Y' Z Z') :
    ParaLens (P' × P) (Q' × Q) X X' Z Z' where
  get nm x := ψ.get nm.1 (φ.get nm.2 x)
  put nm x z' :=
    ((( ψ.put nm.1 (φ.get nm.2 x) z').1, (φ.put nm.2 x (ψ.put nm.1 (φ.get nm.2 x) z').2).1),
      (φ.put nm.2 x (ψ.put nm.1 (φ.get nm.2 x) z').2).2)

/-- **Reparametrisation along a lens of parameters** (Remark 3, in `Para(Lens)`): a lens
`r : (R, R') ⇄ (P, Q)` turns a cell with parameter port `(P, Q)` into one with port `(R, R')`.
The 2-cell of the paper is this lens, read as a map of parameter ports. -/
def reparam (φ : ParaLens P Q X X' Y Y') {R R' : Type u} (r : Lens R R' P Q) :
    ParaLens R R' X X' Y Y' where
  get ρ x := φ.get (r.get ρ) x
  put ρ x y' := (r.put ρ (φ.put (r.get ρ) x y').1, (φ.put (r.get ρ) x y').2)

/-- Reparametrising along the identity lens changes nothing. -/
theorem reparam_id (φ : ParaLens P Q X X' Y Y') : φ.reparam Lens.id = φ := rfl

/-- **Reparametrising twice is reparametrising along the composite lens.** -/
theorem reparam_reparam (φ : ParaLens P Q X X' Y Y') {R R' S S' : Type u} (r : Lens R R' P Q)
    (s : Lens S S' R R') : (φ.reparam r).reparam s = φ.reparam (s.comp r) := rfl

end ParaLens

section GradientDescent

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- **Gradient descent** `gd_α` (Construction 11): the lens whose forward map is the identity
and whose backward map is `(p, Δp) ↦ p - α Δp`. A negative `α` gives gradient ascent. -/
def gradientDescent (α : ℝ) : Lens V V V V := ⟨fun p ↦ p, fun p Δp ↦ p - α • Δp⟩

namespace ParaLens

variable {X X' Y Y' : Type u}

/-- **The learner of a model** (Construction 11): reparametrise a parametrised lens with
parameter port `(V, V)` along gradient descent. -/
def learner (φ : ParaLens V V X X' Y Y') (α : ℝ) : ParaLens V V X X' Y Y' :=
  φ.reparam (gradientDescent α)

/-- The forward map of the learner is the forward map of the model. -/
theorem learner_get (φ : ParaLens V V X X' Y Y') (α : ℝ) (p : V) (x : X) :
    (φ.learner α).get p x = φ.get p x := rfl

/-- **The update of the learner**: the new parameter is `p - α Δp`, where `Δp` is the parameter
change that the model's backward pass reports. -/
theorem learner_put_fst (φ : ParaLens V V X X' Y Y') (α : ℝ) (p : V) (x : X) (y' : Y') :
    ((φ.learner α).put p x y').1 = p - α • (φ.put p x y').1 := rfl

/-- The change handed to the previous layer is the model's input change, untouched by the
controller. -/
theorem learner_put_snd (φ : ParaLens V V X X' Y Y') (α : ℝ) (p : V) (x : X) (y' : Y') :
    ((φ.learner α).put p x y').2 = (φ.put p x y').2 := rfl

/-- **Gradient ascent is gradient descent with a negative rate**: the two updates differ in the
sign of the step. -/
theorem learner_neg_put_fst (φ : ParaLens V V X X' Y Y') (α : ℝ) (p : V) (x : X) (y' : Y') :
    ((φ.learner (-α)).put p x y').1 = p + α • (φ.put p x y').1 := by
  simp [learner_put_fst]

end ParaLens

end GradientDescent

/-- **The scalar neuron** `y = p x` as a parametrised lens with real parameter port. The
backward map is the reverse derivative: for a change `y'` of the output, the parameter change is
`x y'` and the input change is `p y'`. -/
def scalarNeuron : ParaLens ℝ ℝ ℝ ℝ ℝ ℝ :=
  ⟨fun p x ↦ p * x, fun p x y' ↦ (x * y', p * y')⟩

/-- **A worked gradient step** (sanity check of Construction 11). The neuron has weight `1`,
input `2`, and its output must change by `3`. With rate `1/2` the learner moves the weight to
`1 - (1/2) * (2 * 3) = -2`, and hands the change `1 * 3 = 3` to the previous layer. The
forward value is `1 * 2 = 2`. -/
theorem scalarNeuron_step :
    (scalarNeuron.learner (1 / 2)).get 1 2 = 2 ∧
      (scalarNeuron.learner (1 / 2)).put 1 2 3 = (-2, 3) := by
  constructor
  · norm_num [ParaLens.learner, ParaLens.reparam, gradientDescent, scalarNeuron]
  · ext
    · simp only [ParaLens.learner, ParaLens.reparam, gradientDescent, scalarNeuron, smul_eq_mul]
      norm_num
    · norm_num [ParaLens.learner, ParaLens.reparam, gradientDescent, scalarNeuron]

end LeanInterp.CategoricalCybernetics
