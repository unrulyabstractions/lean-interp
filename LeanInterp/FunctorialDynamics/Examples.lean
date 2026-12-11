import Mathlib

/-!
# Shapes of dynamical systems: autonomous, non-autonomous, switched

Wang, *Dynamical Systems as Functorial Realisations of Abstract Evolution Shapes*
(arXiv 2607.17455), Sections 2.2 to 2.4.

Changing the shape category `S` changes the kind of system.

* `S = BM`, one object with a monoid `M` of evolutions (Section 2.2). With `M = ℕ` this is an
  autonomous discrete-time system (Example 2.4). With `M = ℝ≥0` it is a semiflow (Example 2.5).
  With `M` a free monoid it is a system with several elementary updates (Example 2.6).
* `S = (ℕ, ≤)`, the poset of times (Section 2.3). This is a non-autonomous system
  (Example 2.7). Every autonomous system is a special one (Equation 2.51).
* `S = P(G)`, the path category of a graph of modes (Section 2.4). This is a switched system
  (Example 2.9).

The hybrid systems of Example 2.10 need partial maps and a quotient shape category. We leave them
out of the formalization.

## Main declarations

* `iter`, `autonomous`, `autonomous_map`: the system of an endomorphism, and `X(n) = fⁿ`.
* `map_eq_iter`: the autonomous system sends the evolution `n` to the `n`-th iterate.
* `semiflow`: a system on `B ℝ≥0` from a family `φ t` with `φ 0 = id` and `φ (s + t) = φ s ≫ φ t`.
* `wordSystem`, `wordSystem_map`: a system on `B V*` from one update per letter.
* `nonAutonomous`, `nonAutonomous_map_add`: the system on `(ℕ, ≤)` from a sequence of steps.
* `autonomousAsNonAutonomous`, `autonomousAsNonAutonomous_map`: Equation (2.51).
* `switched`, `switched_map_cons`: the system on the path category of a graph.
-/

namespace LeanInterp.FunctorialDynamics

open CategoryTheory

universe v u v' u'

variable {C : Type u'} [Category.{v'} C]

/-! ## Monoid-type systems -/

/-- The evolution of the one-object category `BM` given by the monoid element `m`. -/
def ev {M : Type u} [Monoid M] (m : M) : SingleObj.star M ⟶ SingleObj.star M := m

/-- The evolution `n` of the one-object category `B ℕ`: run `n` time steps. -/
def evN (n : ℕ) : SingleObj.star (Multiplicative ℕ) ⟶ SingleObj.star (Multiplicative ℕ) :=
  ev (Multiplicative.ofAdd n)

/-- **Iterate of an endomorphism**: `f ≫ f ≫ ⋯ ≫ f`, `n` times. -/
def iter {Y : C} (f : Y ⟶ Y) : ℕ → (Y ⟶ Y)
  | 0 => 𝟙 Y
  | n + 1 => f ≫ iter f n

/-- Iterating `m + n` times is iterating `m` times and then `n` times. -/
theorem iter_add {Y : C} (f : Y ⟶ Y) (m n : ℕ) : iter f (m + n) = iter f m ≫ iter f n := by
  induction m with
  | zero => simp [iter]
  | succ m ih => rw [Nat.succ_add, iter, ih, iter, Category.assoc]

/-- **The autonomous system of an endomorphism** (Example 2.4 of Wang). The one-object category
`B ℕ` has the natural numbers as morphisms, written here as `Multiplicative ℕ`. The system sends
the single object to `Y` and the step `1` to `f`. -/
def autonomous {Y : C} (f : Y ⟶ Y) : SingleObj (Multiplicative ℕ) ⥤ C where
  obj _ := Y
  map n := iter f (Multiplicative.toAdd n)
  map_id _ := rfl
  map_comp m n := by
    change iter f (Multiplicative.toAdd n + Multiplicative.toAdd m) = _
    rw [Nat.add_comm, iter_add]

/-- **Equation (2.27).** The system of `f` sends the evolution `n` to the `n`-th iterate `fⁿ`. -/
@[simp] theorem autonomous_map {Y : C} (f : Y ⟶ Y) (n : ℕ) :
    (autonomous f).map (evN n) = iter f n := rfl

/-- **Equation (2.27) for any system.** Every system `X : B ℕ ⥤ C` sends the evolution `n` to the
`n`-th iterate of its one-step map `X 1`. Hence an autonomous system is determined by one
endomorphism (Example 2.4 of Wang). -/
theorem map_eq_iter (X : SingleObj (Multiplicative ℕ) ⥤ C) (n : ℕ) :
    X.map (evN n) = iter (X.map (evN 1)) n := by
  induction n with
  | zero => exact X.map_id _
  | succ n ih =>
    have h : evN (n + 1) = evN 1 ≫ evN n := rfl
    rw [h, X.map_comp, ih, iter]

/-- **Every autonomous system is the system of its step.** The system `X : B ℕ ⥤ C` acts on
every evolution `n` as the system of the endomorphism `X 1` does. -/
theorem eq_autonomous (X : SingleObj (Multiplicative ℕ) ⥤ C) (n : ℕ) :
    X.map (evN n) =
      (autonomous (X.map (evN 1))).map (evN n) :=
  map_eq_iter X n

/-- **Continuous-time autonomous systems** (Example 2.5 of Wang). A family of endomorphisms
`φ t`, `t ≥ 0`, with `φ 0 = id` and `φ (s + t) = φ s ≫ φ t` is a system on the one-object
category of the monoid `(ℝ≥0, +)`. This is a semiflow. -/
def semiflow {Y : C} (φ : NNReal → (Y ⟶ Y)) (h0 : φ 0 = 𝟙 Y)
    (hadd : ∀ s t, φ (s + t) = φ s ≫ φ t) : SingleObj (Multiplicative NNReal) ⥤ C where
  obj _ := Y
  map t := φ (Multiplicative.toAdd t)
  map_id _ := h0
  map_comp s t := by
    change φ (Multiplicative.toAdd t + Multiplicative.toAdd s) = _
    rw [add_comm, hadd]

/-- The semiflow system sends the evolution `t` to the map `φ t`. -/
@[simp] theorem semiflow_map {Y : C} (φ : NNReal → (Y ⟶ Y)) (h0 : φ 0 = 𝟙 Y)
    (hadd : ∀ s t, φ (s + t) = φ s ≫ φ t) (t : NNReal) :
    (semiflow φ h0 hadd).map (ev (Multiplicative.ofAdd t)) = φ t := rfl

/-- **Several elementary updates** (Example 2.6 of Wang). The chronological run of a list of
letters: the first letter acts first. -/
def runWord {V : Type u} {Y : C} (U : V → (Y ⟶ Y)) : List V → (Y ⟶ Y)
  | [] => 𝟙 Y
  | v :: w => U v ≫ runWord U w

/-- Running a concatenation runs the first word and then the second. -/
theorem runWord_append {V : Type u} {Y : C} (U : V → (Y ⟶ Y)) (w₁ w₂ : List V) :
    runWord U (w₁ ++ w₂) = runWord U w₁ ≫ runWord U w₂ := by
  induction w₁ with
  | nil => simp [runWord]
  | cons v w ih => simp [runWord, ih]

/-- **The system of a family of updates** (Example 2.6 of Wang), on the free monoid `V*`. In the
one-object category the composite `f ≫ g` is the product `g * f`, so the word that records the
updates `v₁, v₂, …` in chronological order is the free-monoid element with the reversed list. -/
def wordSystem {V : Type u} {Y : C} (U : V → (Y ⟶ Y)) : SingleObj (FreeMonoid V) ⥤ C where
  obj _ := Y
  map w := runWord U (FreeMonoid.toList w).reverse
  map_id _ := rfl
  map_comp f g := by
    change runWord U
      (FreeMonoid.toList ((show FreeMonoid V from g) * (show FreeMonoid V from f))).reverse = _
    simp [runWord_append]

/-- **Equation (2.39).** A chronological word `v₁ … v_k` acts as `U v₁ ≫ ⋯ ≫ U v_k`. -/
theorem wordSystem_map {V : Type u} {Y : C} (U : V → (Y ⟶ Y)) (w : List V) :
    (wordSystem U).map (ev (FreeMonoid.ofList w.reverse)) = runWord U w := by
  simp [wordSystem, ev]

/-! ## Poset-type systems -/

/-- **A non-autonomous discrete-time system** (Example 2.7 of Wang): a functor out of the poset
category `(ℕ, ≤)`, built from a state object `Y n` for each time and one-step maps. -/
def nonAutonomous (Y : ℕ → C) (step : ∀ n, Y n ⟶ Y (n + 1)) : ℕ ⥤ C :=
  Functor.ofSequence step

/-- **Equation (2.46).** The system sends the step `n ≤ n + 1` to the chosen one-step map. -/
theorem nonAutonomous_map_succ (Y : ℕ → C) (step : ∀ n, Y n ⟶ Y (n + 1)) (n : ℕ) :
    (nonAutonomous Y step).map (homOfLE (Nat.le_add_right n 1)) = step n :=
  Functor.ofSequence_map_homOfLE_succ step n

/-- **Equation (2.47).** The transition from time `i` to time `i + k + 1` is the transition to
`i + k` followed by the last one-step map. -/
theorem nonAutonomous_map_add (Y : ℕ → C) (step : ∀ n, Y n ⟶ Y (n + 1)) (i k : ℕ) :
    (nonAutonomous Y step).map (homOfLE (Nat.le_add_right i (k + 1))) =
      (nonAutonomous Y step).map (homOfLE (Nat.le_add_right i k)) ≫ step (i + k) := by
  have := (nonAutonomous Y step).map_comp (homOfLE (Nat.le_add_right i k))
    (homOfLE (Nat.le_add_right (i + k) 1))
  rw [nonAutonomous_map_succ] at this
  exact (congrArg _ (Subsingleton.elim _ _)).trans this

/-- **Equation (2.49).** The autonomous system of `f` as a system on `(ℕ, ≤)`: every state
object is `Y` and every one-step map is `f`. -/
def autonomousAsNonAutonomous {Y : C} (f : Y ⟶ Y) : ℕ ⥤ C :=
  nonAutonomous (fun _ => Y) (fun _ => f)

/-- **Equation (2.51).** The transition from time `i` to time `j` of the autonomous system is
`f^(j - i)`. Only the elapsed time matters, which is Remark 2.8 of Wang. -/
theorem autonomousAsNonAutonomous_map {Y : C} (f : Y ⟶ Y) (i k : ℕ) :
    (autonomousAsNonAutonomous f).map (homOfLE (Nat.le_add_right i k)) = iter f k := by
  induction k with
  | zero => exact (autonomousAsNonAutonomous f).map_id _
  | succ k ih =>
    have step : (autonomousAsNonAutonomous f).map (homOfLE (Nat.le_add_right i (k + 1))) =
        (autonomousAsNonAutonomous f).map (homOfLE (Nat.le_add_right i k)) ≫ f :=
      nonAutonomous_map_add (fun _ => Y) (fun _ => f) i k
    rw [ih] at step
    have h1 : iter f (k + 1) = iter f k ≫ f := (iter_add f k 1).trans (by simp [iter])
    exact step.trans h1.symm

/-! ## Switched systems -/

/-- **A switched system** (Example 2.9 of Wang). A graph `G` of modes and allowed switches, a
state space `Xq q` for each mode and a transition map `F e` for each edge `e`. It is a functor on
the path category of `G`. -/
def switched {G : Type u} [Quiver G] (Xq : G → Type u')
    (F : ∀ {q q' : G}, (q ⟶ q') → Xq q → Xq q') : Paths G ⥤ Type u' :=
  Paths.lift { obj := Xq, map := fun {_ _} e => TypeCat.ofHom (F e) }

/-- **Equation (2.65).** Following one more edge `e` applies its transition map to the state
reached so far. -/
theorem switched_map_cons {G : Type u} [Quiver G] (Xq : G → Type u')
    (F : ∀ {q q' : G}, (q ⟶ q') → Xq q → Xq q') {a b c : G} (p : Quiver.Path a b) (e : b ⟶ c)
    (x : Xq a) :
    (switched Xq F).map (p.cons e) x = F e ((switched Xq F).map p x) := rfl

/-! ## Concrete instances -/

/-- A concrete autonomous system in `Type`: the doubling map on the natural numbers. -/
def doubling : SingleObj (Multiplicative ℕ) ⥤ Type :=
  autonomous (Y := ℕ) (TypeCat.ofHom (· * 2))

/-- Five steps of the doubling system send `1` to `32`. The system is not trivial: the step
and its iterates differ. -/
theorem doubling_five : @Eq ℕ (doubling.map (evN 5) (1 : ℕ)) 32 := rfl

/-- The graph of two modes, with one edge between each ordered pair of modes. -/
instance modeGraph : Quiver Bool := ⟨fun _ _ => Unit⟩

/-- **A concrete switched system.** Both modes have state space `ℕ`. Switching into mode `true`
adds one and switching into mode `false` doubles. -/
def switchedExample : Paths Bool ⥤ Type :=
  switched (fun _ => ℕ) (fun {_ q'} _ n => if q' then n + 1 else n * 2)

/-- Along the switching signal `false → true → false` the state `3` evolves to `4` and then to
`8`. The two modes act differently, so the order of switching matters. -/
theorem switchedExample_trajectory :
    @Eq ℕ (switchedExample.map ((Quiver.Path.nil.cons (show false ⟶ true from ())).cons
      (show true ⟶ false from ())) (3 : ℕ)) 8 := rfl

end LeanInterp.FunctorialDynamics
