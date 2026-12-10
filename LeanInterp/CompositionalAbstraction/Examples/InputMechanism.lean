import LeanInterp.CompositionalAbstraction.Causal.Bridge

/-!
# Geiger's constructive abstraction is strictly stronger than Lorenz and Tull's

The bridge theorem `VariableAlignment.isConstructive_iff_geiger` matches the two notions of
constructive abstraction on interventions that fix every input. This file shows that the
restriction to such interventions matters.

Both models have one Boolean variable, which is the input and also the output. In Geiger's
formalism every variable has a mechanism, so the input has one too: the low-level model sets it
to `false` and the high-level model to `true`. The identity alignment is a constructive abstraction
in the sense of Lorenz and Tull, because every query fixes the input. It is not a constructive
abstraction in the sense of Geiger et al.: under the empty intervention, which is aligned, the
low-level model solves to `false` and the high-level model to `true`.

## Main declarations

* `constModel`: the one-variable model whose input mechanism is constant.
* `idAlignment`: the identity alignment.
* `idAlignment_isConstructive`: L-T constructive abstraction holds.
* `not_geiger`: Geiger's constructive abstraction fails.
-/

namespace CompositionalAbstraction.Causal.Examples.InputMechanism

open CausalAbstraction OpenModel

/-- One variable with Boolean values. -/
abbrev Val : Unit → Type := fun _ ↦ Bool

/-- The model with one variable, which is both input and output, and whose mechanism is the
constant `c`. It is recursive for the empty relation, since the mechanism reads nothing. -/
def constModel (c : Bool) : OpenModel Val where
  model := ⟨fun _ _ ↦ c⟩
  inputs := Set.univ
  outputs := Set.univ
  recursive := ⟨fun _ _ ↦ False, ⟨fun a ↦ ⟨a, fun _ h ↦ h.elim⟩⟩, fun _ _ _ _ ↦ rfl⟩

/-- The low-level model: its input mechanism outputs `false`. -/
abbrev low : OpenModel Val := constModel false

/-- The high-level model: its input mechanism outputs `true`. -/
abbrev high : OpenModel Val := constModel true

/-- The identity alignment: the variable is its own cell and `τ` is the identity. -/
def idAlignment : VariableAlignment low high where
  cell y := some y
  inputs_eq y := ⟨fun _ ↦ ⟨y, Set.mem_univ _, rfl⟩, fun _ ↦ Set.mem_univ _⟩
  outputs_sub _ _ _ _ := Set.mem_univ _
  tau X c := c ⟨X, rfl⟩
  tau_surjective _ b := ⟨fun _ ↦ b, rfl⟩

/-- Every cell is non-empty. -/
theorem cells_nonempty : ∀ X, (idAlignment.cellOf X).Nonempty := fun X ↦ ⟨X, rfl⟩

/-- **L-T constructive abstraction holds.** Every query fixes the input, and both models then
return the fixed value. -/
theorem idAlignment_isConstructive : idAlignment.IsConstructive := by
  refine ⟨fun _ _ ↦ Set.mem_univ _, fun S hS i s ↦ ?_⟩
  funext ⟨X, hX⟩
  have hnot : X ∉ idAlignment.cellSet S := by
    rintro ⟨Z, hZ, -⟩
    exact hS hZ (Set.mem_univ Z)
  have hy : X ∈ idAlignment.cellSet high.inputs := ⟨X, Set.mem_univ _, rfl⟩
  change low.run (fix (idAlignment.cellSet high.inputs) i * fix (idAlignment.cellSet S) s) X =
    high.run (fix high.inputs (idAlignment.tauSet high.inputs i) *
      fix S (idAlignment.tauSet S s)) X
  rw [low.run_eq_of_fix (fix_mul_fix_of_mem_left _ _ hy hnot),
    high.run_eq_of_fix (fix_mul_fix_of_mem_left _ _ (show X ∈ high.inputs from Set.mem_univ X)
      fun h ↦ hS h (Set.mem_univ X))]
  rfl

/-- **Geiger's constructive abstraction fails** (their Definition 33). The empty intervention is
aligned and maps to the empty intervention, but the two models then solve to different values. -/
theorem not_geiger :
    ¬ IsConstructiveAbstraction low.model high.model (idAlignment.toAlignment cells_nonempty) := by
  intro h
  have hfix : ∀ X, ¬ (idAlignment.toAlignment cells_nonempty).FixesCell 1 X :=
    fun X hfix ↦ hfix X rfl rfl
  have hal : (idAlignment.toAlignment cells_nonempty).IsAligned 1 :=
    ⟨Set.toFinite _, fun _ _ ↦ rfl, fun X ↦ ⟨Or.inr fun _ _ ↦ rfl, fun h ↦ (hfix X h).elim⟩⟩
  have hmap : (idAlignment.toAlignment cells_nonempty).interventionMap 1 = some 1 := by
    rw [Alignment.interventionMap, ite_eq_left_of_eq_true _ _ (eq_true hal)]
    congr 1
    funext X
    rw [ite_eq_right_of_eq_false _ _ (eq_false (hfix X))]
    rfl
  have hsol := (h 1 1 hmap).tau_solve (low.existsUnique_solution 1)
    (high.existsUnique_solution 1)
  rw [VariableAlignment.toAlignment_tau] at hsol
  have hval := congrFun (Option.some_injective _ hsol) ()
  change low.run 1 () = high.run 1 () at hval
  rw [low.run_eq_mech rfl, high.run_eq_mech rfl] at hval
  exact Bool.false_ne_true hval

end CompositionalAbstraction.Causal.Examples.InputMechanism
