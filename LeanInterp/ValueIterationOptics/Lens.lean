import Mathlib

/-!
# Concrete lenses and the costate functor

Hedges and Rodríguez Sakamoto, *Value Iteration is Optic Composition* (arXiv 2206.04547),
Section 3.1. When the forward category is cartesian, the optics of Set are **lenses**: a pair of
functions `get : X → Y` (the forward pass) and `put : X × Y' → X'` (the backward pass). Example 1
of the paper writes them as `X → Y` together with `X × Y' → X'`.

**Plain intuition.** A lens is a two-way street. The forward pass moves from `x` to a summary
`get x`. The backward pass takes the original `x` together with some feedback `y'` about the
summary, and produces feedback `put x y'` about `x`. Lenses compose: the feedback travels back
through the second lens, then through the first.

A **costate** of a lens is the closing-off of the backward pass by a function `k : Y → Y'` that
turns each summary into its feedback. The paper (Section 3.1, after Example 4) writes the
action as `x ↦ f'(x, k(f x))`. It is the **continuation functor** `K`. A value function is a
costate, and the Bellman backup is the action of `K` on a lens.

Main declarations:

* `Lens`, `Lens.comp`, `Lens.id`: lenses and their composition.
* `Lens.costate`: the continuation functor `K` on one lens.
* `Lens.costate_comp`, `Lens.costate_id`: `K` is functorial, `K(ℓ ; m)(k) = K(ℓ)(K(m)(k))`.
-/

namespace LeanInterp.ValueIterationOptics

/-- **A concrete lens** (Section 3.1, Example 1). The forward pass `get` summarizes the
input. The backward pass `put` takes the input and feedback on the summary, and returns
feedback on the input. -/
structure Lens (X X' Y Y' : Type*) where
  /-- The forward pass `X → Y`. -/
  get : X → Y
  /-- The backward pass `X × Y' → X'`, written with its arguments curried. -/
  put : X → Y' → X'

namespace Lens

variable {X X' Y Y' Z Z' : Type*}

/-- **The identity lens**: pass the input forward and the feedback back unchanged. -/
def id : Lens X X' X X' where
  get := fun x => x
  put := fun _ x' => x'

/-- **Lens composition** (sequential composition of optics, Section 3.1). The forward passes
compose. On the way back, the feedback goes through `m`'s backward pass first, then through
`ℓ`'s, with `ℓ` still remembering its own input. -/
def comp (ℓ : Lens X X' Y Y') (m : Lens Y Y' Z Z') : Lens X X' Z Z' where
  get := fun x => m.get (ℓ.get x)
  put := fun x z' => ℓ.put x (m.put (ℓ.get x) z')

/-- **The continuation functor `K` on a lens** (Section 3.1). Close the backward pass by a
function `k : Y → Y'` from summaries to feedback. The result sends `x` to `put x (k (get x))`. -/
def costate (ℓ : Lens X X' Y Y') (k : Y → Y') : X → X' :=
  fun x => ℓ.put x (k (ℓ.get x))

/-- **`K` preserves identities**: closing the identity lens by `k` gives `k`. -/
theorem costate_id (k : X → X') : (Lens.id : Lens X X' X X').costate k = k := rfl

/-- **`K` is functorial** (Section 3.1): closing a composite is the same as closing the second
lens, then the first. In symbols, `K(ℓ ; m)(k) = K(ℓ)(K(m)(k))`. -/
theorem costate_comp (ℓ : Lens X X' Y Y') (m : Lens Y Y' Z Z') (k : Z → Z') :
    (ℓ.comp m).costate k = ℓ.costate (m.costate k) := rfl

/-- The `n`-fold composite of an endolens with itself. -/
def pow (ℓ : Lens X X' X X') : ℕ → Lens X X' X X'
  | 0 => Lens.id
  | n + 1 => ℓ.comp (pow ℓ n)

/-- **Iterated lens composition is iteration of the costate.** Closing the `n`-fold composite
of `ℓ` by `k` applies the one-step costate map `n` times. -/
theorem costate_pow (ℓ : Lens X X X X) (n : ℕ) (k : X → X) :
    (ℓ.pow n).costate k = (fun v => ℓ.costate v)^[n] k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

end Lens

end LeanInterp.ValueIterationOptics
