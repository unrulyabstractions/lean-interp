import LeanInterp.CompositionalAbstraction.ModelCategory.Transformation
import LeanInterp.CompositionalAbstraction.Examples.Toy

/-!
# Sanity checks for the category of models (Appendix F.3)

This file checks that the hypotheses of the results on `Model(C)` can be met in a case that is not
degenerate. It reuses the toy models of `Examples/Toy.lean`: a low-level model that counts how
many of two bits are on, and a high-level model that takes their conjunction. It is a sanity check,
not a result of the paper.

* The downward abstraction `countAbstractsAnd` is a map in `Model(Type)`, and it is not strict:
  its abstraction map on outputs reads the counts `0` and `1` both as `false`.
* The same data, read upward, is an upward abstraction. Its transformation (74) has a left leg
  that is injective on generators and a right leg that is strict and surjective.
* The low-level model, with itself as structure, has abstract queries, so it has a strict
  morphism `|-| : Q_M ⟶ S_M`.
* The toy abstraction is also a component-level abstraction between these abstract query models,
  and its square in `Model(Type)` commutes.
-/

namespace CompositionalAbstraction.Examples.Toy

open CategoryTheory Model

/-- The toy downward abstraction is a map `π : Q_H ⟶ Q_L` of `Model(Type)`. -/
theorem countAbstractsAnd_isMap : (ofDownward countAbstractsAnd).IsMap :=
  ⟨_, _, ofDownward_isMapVia countAbstractsAnd⟩

/-- The toy abstraction map on outputs is not invertible: reading a count as "is it 2?" sends
both `0` and `1` to `false`. -/
theorem not_isIso_tauMap_output : ¬ IsIso (tauMap .output) := by
  intro hiso
  have hinj : Function.Injective (tauMap .output) := ((isIso_iff_bijective _).1 hiso).1
  have hsame : tauMap .output (0 : Fin 3) = tauMap .output (1 : Fin 3) := rfl
  have h01 : (0 : Fin 3) = 1 := hinj hsame
  exact absurd h01 (by decide)

/-- The toy downward abstraction is **not** strict, since a strict morphism has invertible
reading maps. -/
theorem countAbstractsAnd_not_isStrict : ¬ (ofDownward countAbstractsAnd).IsStrict := by
  intro hstrict
  have hiso := hstrict.isIso_app IOType.output
  erw [ofDownward_tau_app] at hiso
  exact not_isIso_tauMap_output hiso

/-- The toy abstraction read upward (Definition 16): a low-level query goes up to the same
query, and consistency is that of `countAbstractsAnd`. -/
def countUpward : UpwardAbstraction lowModel highModel where
  toTypeAlignment := countAbstractsAnd.toTypeAlignment
  omega q := some q
  omega_surjective q := ⟨q, rfl⟩
  consistent {X Y} qL qH h := by
    cases Option.some_inj.1 h
    match X, Y, qL with
    | .input, .output, () => exact countAbstractsAnd.consistent (X := .input) (Y := .output) ()

/-- **Equation (74) on the toy example.** The transformation of `countUpward` has a left leg that
is injective on generators, and a right leg that is the identity on types, strict, and
surjective. -/
theorem countUpward_transformation :
    (∀ {X Y : IOType},
      Function.Injective (countUpward.toTransformation.lower.queryMap (X := X) (Y := Y))) ∧
    (∀ X, countUpward.toTransformation.upper.typeMap X = X) ∧
    countUpward.toTransformation.upper.hom.IsStrict ∧
    GenSurjective countUpward.toTransformation.upper.typeMap
      countUpward.toTransformation.upper.queryMap :=
  ⟨fun {_ _} ↦ countUpward.toTransformation_lower_injective,
    countUpward.toTransformation.upper_typeMap,
    countUpward.toTransformation.upper_strict, countUpward.toTransformation.upper_surjective⟩

/-- The low-level toy model as a model of abstract queries (Definition 9): the structure is the
free category of its own signature, and each query is its own diagram. -/
def lowAbstract : AbstractQueryModel.{0, 0, 0, 0} (Type) where
  Struct := ioSignature.Free
  interp := lowModel.functor
  Q := ioSignature
  abs := Paths.of ioSignature.Vertices

/-- **Definition 81, first bullet, on the toy example.** The abstract queries of `lowAbstract`
give a strict morphism `|-| : Q_M ⟶ S_M`. -/
theorem lowAbstract_absHom_isStrict : (absHom lowAbstract).IsStrict :=
  absHom_isStrict lowAbstract

/-- The high-level toy model as a model of abstract queries, in the same way as `lowAbstract`. -/
def highAbstract : AbstractQueryModel.{0, 0, 0, 0} (Type) where
  Struct := ioSignature.Free
  interp := highModel.functor
  Q := ioSignature
  abs := Paths.of ioSignature.Vertices

/-- The toy abstraction as a component-level abstraction (Definition 46). The functor `π^S` sends
the high-level diagram of `io` to the low-level one, and `τ` is the toy abstraction map. It is not
strict. -/
def countComponent : ComponentAbstraction lowAbstract highAbstract where
  typeMap := countAbstractsAnd.typeMap
  queryMap := countAbstractsAnd.queryMap
  structFunctor := DownwardAbstraction.freeFunctor countAbstractsAnd.typeMap
    countAbstractsAnd.queryMap
  tau := (ofDownward countAbstractsAnd).tau
  tau_epi := (ofDownward countAbstractsAnd).tau_epi
  tau_deterministic := (ofDownward countAbstractsAnd).tau_deterministic
  square_obj _ := rfl
  square_map q := by
    refine Eq.trans ?_ ((eqToHom_comp_self _ _).trans (comp_eqToHom_self _ _)).symm
    exact (Paths.lift_toPath (V := ioSignature.Vertices) (C := ioSignature.Free)
      { obj := countAbstractsAnd.typeMap
        map := fun q ↦ (countAbstractsAnd.queryMap q).toFree } q).symm

/-- The component-level abstraction `countComponent` is not strict (Section 6.1): its
abstraction map at the output wire is the toy map, which is not invertible. -/
theorem countComponent_not_isStrict : ¬ countComponent.IsStrict := by
  rintro ⟨h, htau⟩
  have hiso : IsIso ((ofDownward countAbstractsAnd).tau.app IOType.output) := by
    change IsIso (countComponent.tau.app IOType.output)
    rw [htau]
    exact NatIso.isIso_app_of_isIso _ _
  erw [ofDownward_tau_app] at hiso
  exact not_isIso_tauMap_output hiso

/-- **Definition 81, third bullet, on the toy example.** The component-level abstraction
`countComponent` gives a commuting square in `Model(Type)`. -/
theorem countComponent_square :
    countComponent.queryHom ≫ absHom lowAbstract = absHom highAbstract ≫ countComponent.structHom :=
  countComponent.square

end CompositionalAbstraction.Examples.Toy
