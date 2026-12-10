import LeanInterp.CompositionalAbstraction.Causal.InterchangeParallel
import LeanInterp.CompositionalAbstraction.Causal.InterventionMonoid
import LeanInterp.CompositionalAbstraction.Causal.VariableSignature
import LeanInterp.CompositionalAbstraction.Examples.IsoConstructiveSanity

/-!
# Hypotheses of Section 5.5, Corollary 26 and Proposition 70 met in small models (sanity checks)

Several results carry hypotheses: an intervention must leave the inputs alone, an alignment must
be constructive, and for the map `ω` on all concrete Do-interventions the cells must be non-empty.
This file shows that they hold in two-variable models where the conclusions say something.

* In `copyModel` (input `false`, output `true` copying it), composing Do-interventions is not
  commutative, so the monoid of Example 69 (2) is not trivial.
* Fixing the output and interchanging the output both leave the input alone, so Equation (39)
  applies.
* The Do-interventions on cells of the iso-constructive example with the bijection `flip` leave
  the inputs alone, so Equations (45) and (46) apply, the intervened model has one solution, and
  Proposition 70 (b) applies.
* The negation alignment of `Example.copyModel` (`Causal/VariableSignature.lean`, the same
  two-variable shape as `copyModel` above, defined separately) is constructive and not the
  identity. Corollary 26 as a strong causal abstraction and Proposition 70 (a) apply to it.

## Main declarations

* `doOut`, `doOut_mul`, `doOut_mul_ne`: the left factor wins, so the monoid is not commutative.
* `refl_cellOf_nonempty`, `copy_concreteOmega_isPartialHom`, `not_concreteOmega_isPartialHom`:
  Proposition 70 (a), with the identity and with the negation alignment.
* `isoExample_omega_isPartialHom`, `isoExample_distributedAct_mul`: Proposition 70 (b).
* `copy_parallel_doIntervened`, `copy_parallel_interchange`: Equation (39).
* `isoExample_distributed_parallel`, `isoExample_existsUnique_solution`: Equations (45), (46).
* `not_strong`: Corollary 26 as a strong causal abstraction with a non-identity alignment.
-/

namespace CompositionalAbstraction.Causal.Examples.InterventionMonoidSanity

open CausalAbstraction OpenModel InductionSanity IsoConstructiveSanity

/-- The Do-intervention `Do(true = b)` that sets the output of `copyModel` to `b`. -/
def doOut (b : Bool) : copyModel.ConcreteDo where
  vars := {true}
  vars_nonInput X hX := by
    rw [Set.mem_singleton_iff] at hX
    subst hX
    simp [copyModel]
  values _ := b

/-- **Example 69 (2) in `copyModel`.** Where both factors intervene, the left factor wins. -/
theorem doOut_mul (a b : Bool) : doOut a * doOut b = doOut a :=
  ConcreteDo.ext' (Set.union_self _) fun _ h₁ h₂ ↦ ConcreteDo.mul_values_left _ _ h₂ h₁

/-- Setting the output to different values gives different Do-interventions. -/
theorem doOut_injective : Function.Injective doOut := by
  intro a b h
  have hfix := congrArg (fun d : copyModel.ConcreteDo ↦ fix d.vars d.values true) h
  simpa [doOut, fix] using hfix

/-- **The monoid of Example 69 (2) is not commutative.** -/
theorem doOut_mul_ne : doOut true * doOut false ≠ doOut false * doOut true := by
  rw [doOut_mul, doOut_mul]
  exact fun h ↦ Bool.noConfusion (doOut_injective h)

/-- Every cell of the identity alignment is non-empty: it contains the variable itself. -/
theorem refl_cellOf_nonempty (X : Bool) :
    ((VariableAlignment.refl copyModel).cellOf X).Nonempty :=
  ⟨X, rfl⟩

/-- **Proposition 70 (a) applies** to the identity alignment of `copyModel`: the partial map `ω` on
all concrete Do-interventions is a partial homomorphism. -/
theorem copy_concreteOmega_isPartialHom :
    IsPartialHom (VariableAlignment.concreteOmega (A := VariableAlignment.refl copyModel)) :=
  VariableAlignment.concreteOmega_isPartialHom refl_cellOf_nonempty

/-- **Proposition 70 (b) applies** to the iso-constructive abstraction with the bijection `flip`. -/
theorem isoExample_omega_isPartialHom :
    IsPartialHom (M := isoExample.alignment.CellDo) (N := flipped.ConcreteDo)
      isoExample.toExact.omega :=
  isoExample.toExact_omega_isPartialHom

/-- In the same example, the distributed Do-interventions compose as their indices. -/
theorem isoExample_distributedAct_mul (σ τ : isoExample.alignment.CellDo) :
    isoExample.distributedAct (σ * τ) = isoExample.distributedAct τ * isoExample.distributedAct σ :=
  isoExample.distributedAct_mul σ τ

/-- The output `true` of `copyModel` is not an input. -/
theorem true_nonInput : ({true} : Set Bool) ⊆ copyModel.inputsᶜ := by
  intro X hX
  rw [Set.mem_singleton_iff] at hX
  subst hX
  simp [copyModel]

/-- **Equation (39) for `Do(true = b)` in `copyModel`.** -/
theorem copy_parallel_doIntervened (b : Bool) :
    (copyModel.hardIntervened (fix {true} fun _ ↦ b)).parallel =
      (fix {true} fun _ ↦ b).overwrite ∘ copyModel.parallel :=
  copyModel.parallel_doIntervened true_nonInput _

/-- The interchange target map that sends the output to the single source and leaves the input
alone. -/
def target : Bool → Option (Fin 1) := fun X ↦ if X then some 0 else none

/-- **Equation (39) for an interchange intervention in `copyModel`.** The output takes its value
from a run on the source input, and the input is not a target. -/
theorem copy_parallel_interchange (xs : Fin 1 → Setting Val ({false} : Set Bool)) :
    (copyModel.hardIntervened (copyModel.interchange {false} target xs)).parallel =
      (copyModel.interchange {false} target xs).overwrite ∘ copyModel.parallel :=
  copyModel.parallel_interchange {false} (fun X hX ↦ by
    rw [show X = false from hX]
    rfl) xs

open Classical in
/-- **Equations (45) and (46) in the iso-constructive example.** Each Do-intervention on cells
leaves the inputs of `ρ(L)` alone, so its pull-back along `flip` has the predicted parallel
channel. -/
theorem isoExample_distributed_parallel (σ : isoExample.alignment.CellDo) (v : TotalSetting Val) :
    (fun X ↦ if X ∈ copyModel.inputs then v X else
      (copyModel.model.intervene (isoExample.distributedAct σ)).mech X v) =
      flip.symm ((fix (isoExample.alignment.cellSet σ.vars) σ.values).overwrite
        (flip (copyModel.parallel v))) :=
  distributed_parallel copyModel flip flipSplit (isoExample.cellDo_fix_inputs σ) v

/-- In the same example, `copyModel` under a distributed Do-intervention and fixed inputs has
exactly one solution. -/
theorem isoExample_existsUnique_solution (σ : isoExample.alignment.CellDo)
    (i : Setting Val copyModel.inputs) :
    ∃! v, v ∈ (copyModel.model.intervene
      (isoExample.distributedAct σ * hard (fix copyModel.inputs i))).solutions :=
  existsUnique_solution_distributed copyModel flip isoExample.respects
    (isoExample.cellDo_fix_inputs σ) i

/-- **Corollary 26 as a strong causal abstraction, with a non-identity alignment.** The negation
alignment of the copy model is constructive, so it gives a strong causal abstraction. -/
noncomputable def not_strong :
    StrongCausalAbstraction Example.copyModel Example.notAlignment.cellDoAct Example.copyModel :=
  VariableAlignment.toStrong Example.notAlignment_isConstructive

/-- **Proposition 70 (a) with a non-identity alignment.** The cells of the negation alignment are
non-empty, so its map `ω` on all concrete Do-interventions is a partial homomorphism. -/
theorem not_concreteOmega_isPartialHom :
    IsPartialHom (VariableAlignment.concreteOmega (A := Example.notAlignment)) :=
  VariableAlignment.concreteOmega_isPartialHom fun X ↦ ⟨X, rfl⟩

end CompositionalAbstraction.Causal.Examples.InterventionMonoidSanity
