import LeanInterp.CompositionalAbstraction.Causal.InterventionMonoid
import LeanInterp.CompositionalAbstraction.Examples.IsoConstructiveSanity

/-!
# Composing Do-interventions in a small model (sanity check for Proposition 70)

Proposition 70 has hypotheses: a constructive or iso-constructive abstraction, and for the map
`ω` on all concrete Do-interventions, non-empty cells. This file shows that they hold in the
two-variable model `copyModel`, and that the monoid of Example 69 (2) is not trivial there.

## Main declarations

* `doOut`: the Do-intervention that sets the output to a given value.
* `doOut_mul`, `doOut_mul_ne`: the left factor wins, so the monoid is not commutative.
* `refl_cellOf_nonempty`, `copy_concreteOmega_isPartialHom`: Proposition 70 (a) applies.
* `isoExample_omega_isPartialHom`, `isoExample_distributedAct_mul`: Proposition 70 (b) applies to
  the iso-constructive abstraction of `IsoConstructiveSanity.lean`.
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

open Classical in
/-- **Proposition 70 (a) applies** to the identity alignment of `copyModel`: the partial map `ω` on
all concrete Do-interventions is a partial homomorphism. -/
theorem copy_concreteOmega_isPartialHom :
    IsPartialHom fun d : copyModel.ConcreteDo ↦
      if h : ∃ σ, VariableAlignment.toLowHom (A := VariableAlignment.refl copyModel) σ = d then
        some (VariableAlignment.upHom h.choose) else none :=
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

end CompositionalAbstraction.Causal.Examples.InterventionMonoidSanity
