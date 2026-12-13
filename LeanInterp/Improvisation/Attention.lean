import Mathlib
import LeanInterp.CategoricalCybernetics.Optic

/-!
# A gap that attention cannot close

This file formalizes result M6 of the improvisation design. Pressing (1987, p. 21) notes that the
gap between intention and result "never dwindles completely to zero". We give one structural
cause, in a toy form.

An improviser updates its state from feedback, but it reads the feedback only through an
attention map `q : Y → Q` that forgets some features. Two worlds that agree on every attended
feature then drive every such learner along the same path. If the two worlds call for targets a
distance `δ` apart, then at every time the learner misses one of them by at least `δ / 2`.

The proof is elementary: induction, then the triangle inequality. What it adds is the reading:
the forgotten features are the driving remainder of the translation file, applied to learning.

**Where the reading stops.** Pressing blames training and motor limits. A feature with zero
strength is unattended in his sense (pp. 9, 24). It is not repressed.

## Main declarations

* `Improvisation.costate_eq_of_attention`, `Improvisation.iterate_costate_eq_of_attention`.
* `Improvisation.half_dist_le_max_dist`: the worse of two misses is at least half the gap.
* `Improvisation.attention_gap`: the floor `δ / 2` at every time (M6).
* `Improvisation.attention_gap_sanity`: a non-degenerate instance.
-/

universe u

namespace LeanInterp.Improvisation

open CategoricalCybernetics

variable {X Y Q : Type u}

/-- **Attention hides the difference between two worlds.** If the lens updates from feedback only
through `q`, and the two worlds agree after `q`, then one beat is the same in both worlds. -/
theorem costate_eq_of_attention (ℓ : Lens X X Y Y) (q : Y → Q) (u : X → Q → X)
    (hput : ∀ x y, ℓ.put x y = u x (q y)) {w w' : Y → Y} (hw : q ∘ w = q ∘ w') :
    ℓ.costate w = ℓ.costate w' := by
  funext x
  simp only [Lens.costate, hput]
  exact congrArg (u x) (congrFun hw (ℓ.get x))

/-- So every learner of this kind follows the same path in both worlds, at every time. -/
theorem iterate_costate_eq_of_attention (ℓ : Lens X X Y Y) (q : Y → Q) (u : X → Q → X)
    (hput : ∀ x y, ℓ.put x y = u x (q y)) {w w' : Y → Y} (hw : q ∘ w = q ∘ w') (t : ℕ) (x : X) :
    (ℓ.costate w)^[t] x = (ℓ.costate w')^[t] x := by
  rw [costate_eq_of_attention ℓ q u hput hw]

/-- **The worse of two misses is at least half the gap.** One point cannot be closer than `δ / 2`
to both of two targets that lie `δ` apart. -/
theorem half_dist_le_max_dist {E : Type*} [PseudoMetricSpace E] (p a b : E) :
    dist a b / 2 ≤ max (dist p a) (dist p b) := by
  have htri := dist_triangle_left a b p
  have h1 := le_max_left (dist p a) (dist p b)
  have h2 := le_max_right (dist p a) (dist p b)
  linarith

/-- **A gap that attention cannot close** (M6). The learner reads feedback only through `q`. Two
worlds agree after `q` but call for targets `a` and `b`. Then at every time `t`, the learner's
estimate misses one of the targets by at least `dist a b / 2`, whichever world it is in. -/
theorem attention_gap {E : Type*} [PseudoMetricSpace E] (ℓ : Lens X X Y Y) (q : Y → Q)
    (u : X → Q → X) (hput : ∀ x y, ℓ.put x y = u x (q y)) {w w' : Y → Y} (hw : q ∘ w = q ∘ w')
    (estimate : X → E) (a b : E) (t : ℕ) (x : X) :
    dist a b / 2 ≤
      max (dist (estimate ((ℓ.costate w)^[t] x)) a) (dist (estimate ((ℓ.costate w')^[t] x)) b) := by
  rw [iterate_costate_eq_of_attention ℓ q u hput hw]
  exact half_dist_le_max_dist _ a b

/-- **Sanity check for M6.** Clusters are pairs of bits, and attention keeps only the first bit.
The learner holds a pair and overwrites its first bit with what it hears. Two worlds echo the
first bit and set the second bit to `true` or to `false`, so they differ, yet agree after
attention. The hypotheses of `attention_gap` hold with two genuinely different worlds. -/
theorem attention_gap_sanity :
    let ℓ : Lens (Bool × Bool) (Bool × Bool) (Bool × Bool) (Bool × Bool) :=
      ⟨id, fun x y ↦ (y.1, x.2)⟩
    let w : Bool × Bool → Bool × Bool := fun y ↦ (y.1, true)
    let w' : Bool × Bool → Bool × Bool := fun y ↦ (y.1, false)
    (∀ x y, ℓ.put x y = (fun x (b : Bool) ↦ (b, x.2)) x (Prod.fst y)) ∧
      Prod.fst ∘ w = Prod.fst ∘ w' ∧ w ≠ w' :=
  ⟨fun _ _ ↦ rfl, rfl, fun h ↦ absurd (congrFun h (true, true)) (by decide)⟩

end LeanInterp.Improvisation
