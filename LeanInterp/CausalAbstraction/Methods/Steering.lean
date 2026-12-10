import LeanInterp.CausalAbstraction.Interchange

/-!
# Activation steering (Geiger et al., Section 3.7)

**Activation steering** adds a fixed vector to some hidden activations. In the language of the
paper it is an interventional: it takes the old mechanism of each steered variable and adds a
constant to its output (`steer`). It is neither a hard nor a soft intervention, because the new
mechanism depends on the old one.

We prove two algebraic facts about steering, which the paper does not state.
* Steering composes additively, `steer δ * steer δ' = steer (δ + δ')` (`steer_mul`). So steering
  twice is not steering once, and the left-annihilation law of hard interventions fails
  (`steer_mul_self_ne`).
We also prove a fact that the paper states in words.
* An interchange intervention on a variable that takes the same value on every input never
  changes the model (`solve_interchange_of_inputInvariant`). Steering the same variable can still
  change the output. A three-variable example shows both (`knob`, `knob_interchange_no_effect`,
  `knob_steer_changes_output`).

So an analysis whose map `ω` is defined only on interchange interventions cannot see such a knob,
while an analysis defined on steering interventions can.
-/

namespace CausalAbstraction

universe u v

section General

variable {V : Type u} {Val : V → Type v}

/-- **Steering** by the vector `δ` (Section 3.7): add `δ X` to the output of the mechanism of every
variable `X`. Variables with `δ X = 0` are not steered. -/
def steer [∀ X, Add (Val X)] (δ : TotalSetting Val) : Interventional Val :=
  ⟨fun F X v ↦ F X v + δ X⟩

/-- **Steering composes additively.** Steering by `δ` and then by `δ'` is steering by `δ + δ'`. -/
theorem steer_mul [∀ X, AddSemigroup (Val X)] (δ δ' : TotalSetting Val) :
    steer δ * steer δ' = steer (δ + δ') := by
  ext F X v
  simp [steer, add_assoc]

/-- Steering by zero changes nothing. -/
theorem steer_zero [∀ X, AddZeroClass (Val X)] : steer (0 : TotalSetting Val) = 1 := by
  ext F X v
  simp [steer]

/-- **Steering is not left-annihilative.** Steering twice by a nonzero vector gives a different
model from steering once. Hard interventions on the same variable satisfy the opposite law
(`hard_single_annihilate`). -/
theorem steer_mul_self_ne [∀ X, AddCancelMonoid (Val X)] [∀ X, Nonempty (Val X)]
    (M : CausalModel Val) (δ : TotalSetting Val) {X : V} (hX : δ X ≠ 0) :
    M.intervene (steer δ * steer δ) ≠ M.intervene (steer δ) := by
  intro h
  obtain ⟨v⟩ : Nonempty (TotalSetting Val) := ⟨fun _ ↦ Classical.arbitrary _⟩
  have := congrFun (congrFun (congrArg CausalModel.mech h) X) v
  simp only [CausalModel.intervene_mech, Interventional.mul_apply, steer] at this
  exact hX (add_eq_left.1 this)

/-- A variable `Y` is **input invariant** on a set of inputs when it takes the same value on all of
them. -/
def IsInputInvariant [∀ X, Nonempty (Val X)] (M : CausalModel Val)
    (inputs : Set (PartialSetting Val)) (Y : V) : Prop :=
  ∀ x ∈ inputs, ∀ x' ∈ inputs,
    (M.intervene (hard x)).solve Y = (M.intervene (hard x')).solve Y

/-- **Interchange interventions cannot move an input-invariant variable** (Section 3.7). If every
target of an interchange intervention is input invariant, and the base and the sources are inputs,
the interchange intervention leaves the solution unchanged. -/
theorem solve_interchange_of_inputInvariant [∀ X, Nonempty (Val X)] {M : CausalModel Val}
    {inputs : Set (PartialSetting Val)} {k : ℕ} {sources : Fin k → PartialSetting Val}
    {targets : V → Option (Fin k)} {b : PartialSetting Val} (hb : b ∈ inputs)
    (hs : ∀ j, sources j ∈ inputs)
    (hinv : ∀ X, (targets X).isSome → IsInputInvariant M inputs X)
    (hub : ∃! v, v ∈ (M.intervene (hard b)).solutions)
    (hubj : ∃! v,
      v ∈ (M.intervene (hard (b * interchangeIntervention M sources targets))).solutions) :
    (M.intervene (hard (b * interchangeIntervention M sources targets))).solve =
      (M.intervene (hard b)).solve := by
  refine solve_hard_mul_of_agreesWith hub hubj fun X x hX ↦ ?_
  simp only [interchangeIntervention] at hX
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hX
  exact hinv X (by simp [hj]) b hb (sources j) (hs j)

end General

/-! ## A knob that only steering can turn -/

namespace Knob

/-- The three variables of the example: an input, a hidden dial and an output. -/
inductive Var
  | input
  | dial
  | output
  deriving DecidableEq

open Var

/-- Every variable holds an integer. -/
abbrev KVal : Var → Type := fun _ ↦ ℤ

/-- **The knob model.** The dial is always `0`, whatever the input, and the output is the input
plus the dial. -/
def knob : CausalModel KVal :=
  ⟨fun
    | input => fun _ ↦ 0
    | dial => fun _ ↦ 0
    | output => fun v ↦ v input + v dial⟩

/-- The input intervention `input := x`. -/
def setInput (x : ℤ) : PartialSetting KVal := .single input x

/-- The steering vector that adds `1` to the dial. -/
def turn : TotalSetting KVal := fun X ↦ if X = dial then (1 : ℤ) else 0

/-- The setting `(x, k, x + k)`. -/
def setting (x k : ℤ) : TotalSetting KVal := fun
  | input => x
  | dial => k
  | output => x + k

/-- If an intervened model fixes the input to `x`, the dial to `k` and keeps the output
mechanism, its only solution is `(x, k, x + k)`. -/
theorem mem_solutions_iff (I : Interventional KVal) (x k : ℤ)
    (hI : ∀ w, (knob.intervene I).mech input w = x ∧ (knob.intervene I).mech dial w = k ∧
      (knob.intervene I).mech output w = w input + w dial)
    (w : TotalSetting KVal) :
    w ∈ (knob.intervene I).solutions ↔ w = setting x k := by
  constructor
  · intro h
    have h1 : w input = x := (h input).trans (hI w).1
    have h2 : w dial = k := (h dial).trans (hI w).2.1
    have h3 : w output = w input + w dial := (h output).trans (hI w).2.2
    funext X
    cases X
    · exact h1
    · exact h2
    · change w output = x + k
      rw [h3, h1, h2]
  · rintro rfl X
    cases X
    · exact ((hI _).1).symm
    · exact ((hI _).2.1).symm
    · rw [(hI _).2.2]
      rfl

/-- On the input `x` the model has the single solution `(x, 0, x)`. -/
theorem solutions_input (x : ℤ) (w : TotalSetting KVal) :
    w ∈ (knob.intervene (hard (setInput x))).solutions ↔ w = setting x 0 :=
  mem_solutions_iff _ x 0 (fun _ ↦ ⟨by simp [hard, setInput, knob],
    by simp [hard, setInput, knob], by simp [hard, setInput, knob]⟩) w

/-- On the input `x`, `Solve` of the knob model is `(x, 0, x)`. -/
theorem solve_input (x : ℤ) : (knob.intervene (hard (setInput x))).solve = setting x 0 :=
  CausalModel.solve_eq _ ⟨_, (solutions_input x _).2 rfl, fun w hw ↦ (solutions_input x w).1 hw⟩
    ((solutions_input x _).2 rfl)

/-- **The dial is input invariant**, so an interchange intervention on it, with any base and any
source input, leaves the only solution at `(b, 0, b)`. -/
theorem knob_interchange_no_effect (b s : ℤ) :
    (knob.intervene (hard (setInput b * interchangeIntervention knob (fun _ : Fin 1 ↦ setInput s)
      (fun X ↦ if X = dial then some 0 else none)))).solutions = {setting b 0} := by
  have patch : interchangeIntervention knob (fun _ : Fin 1 ↦ setInput s)
      (fun X ↦ if X = dial then some 0 else none) = fun X ↦ if X = dial then some 0 else none := by
    funext X
    unfold interchangeIntervention
    simp only [solve_input]
    cases X <;> rfl
  rw [patch]
  ext w
  rw [Set.mem_singleton_iff]
  exact mem_solutions_iff _ b 0 (fun _ ↦ ⟨rfl, rfl, rfl⟩) w

/-- **Steering the dial changes the output.** On the input `x`, adding `1` to the dial gives the
single solution `(x, 1, x + 1)`. -/
theorem knob_steer_changes_output (x : ℤ) (w : TotalSetting KVal) :
    w ∈ (knob.intervene (hard (setInput x) * steer turn)).solutions ↔ w = setting x 1 :=
  mem_solutions_iff _ x 1 (fun _ ↦ ⟨by simp [hard, setInput, knob, steer, turn],
    by simp [hard, setInput, knob, steer, turn], by simp [hard, setInput, knob, steer, turn]⟩) w

end Knob

end CausalAbstraction
