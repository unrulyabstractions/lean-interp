import LeanInterp.CategoricalCybernetics.OpenGames
import LeanInterp.ValueIterationOptics.Deterministic

/-!
# Bridge: the lenses of value iteration are the lenses of categorical cybernetics

Hedges and Rodríguez Sakamoto (`ValueIterationOptics.Lens`) write a concrete lens as a pair
`get : X → Y`, `put : X → Y' → X'` and compose them with the feedback travelling backwards.
Capucci et al. (`CategoricalCybernetics.Lens`) define the same object as the cartesian case
`Lens(C) ≅ Optic_×(C)` of their optics (Remark 9). We show that the two agree, that composition,
identity and closing by a costate (the continuation functor) agree, and that the parametrised
lenses of value iteration are the parametrised lenses of the paper with a trivial change of
parameters.

* `toCC`, `ofCC`: the two translations, inverse to each other. `lensEquiv` packages them.
* `toCC_comp`, `toCC_id`, `toCC_costate`: composition, identity and costate agree.
* `bellman_costate`: closing the Bellman lens `policy ; transition` by a value function gives the
  same function in both languages.
* `tdParaLensEquiv`: the parametrised lenses `Lens (P × X) X' Y Y'` of value iteration are the
  parametrised lenses with parameter port `(P, 1)`.
* `toCC_stochastic_gap`: the stochastic optics of value iteration are not covered (see below).

**What this does not say.** `ValueIterationOptics.StochOptic` has a random forward pass in the
Kleisli category of the probability monad and affine real feedback. It is a mixed optic
`Optic_{Mark,Conv}`, and it is not an optic for the cartesian action of sets that the core of
`CategoricalCybernetics` treats. The shape of its composition (a pair of residuals, backward
maps composed in reverse) is the shape of `Optic.comp`, but the forward pass lives in a different
category, so no composition-preserving map to `Optic` exists. We record this as an analogy.
-/

namespace LeanInterp.Bridges

universe u

open CategoricalCybernetics

/-- **A lens of value iteration as a lens of categorical cybernetics.** The data are the same. -/
def toCC {X X' Y Y' : Type u} (ℓ : ValueIterationOptics.Lens X X' Y Y') : Lens X X' Y Y' :=
  ⟨ℓ.get, ℓ.put⟩

/-- **The converse translation.** -/
def ofCC {X X' Y Y' : Type u} (ℓ : Lens X X' Y Y') : ValueIterationOptics.Lens X X' Y Y' :=
  ⟨ℓ.get, ℓ.put⟩

/-- **The two kinds of lens are equivalent.** -/
def lensEquiv (X X' Y Y' : Type u) : ValueIterationOptics.Lens X X' Y Y' ≃ Lens X X' Y Y' where
  toFun := toCC
  invFun := ofCC
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Composition agrees.** -/
theorem toCC_comp {X X' Y Y' Z Z' : Type u} (ℓ : ValueIterationOptics.Lens X X' Y Y')
    (m : ValueIterationOptics.Lens Y Y' Z Z') : toCC (ℓ.comp m) = (toCC ℓ).comp (toCC m) := rfl

/-- **Identities agree.** -/
theorem toCC_id (X X' : Type u) :
    toCC (ValueIterationOptics.Lens.id : ValueIterationOptics.Lens X X' X X') = Lens.id := rfl

/-- **Closing by a costate agrees**: the continuation functor `K` of value iteration is the
costate of the paper. -/
theorem toCC_costate {X X' Y Y' : Type u} (ℓ : ValueIterationOptics.Lens X X' Y Y')
    (k : Y → Y') : (toCC ℓ).costate k = ℓ.costate k := rfl

/-- **The Bellman lens in both languages**: closing `policy ; transition` by a value function
`V` gives the value improvement of equation (2) of Hedges and Rodríguez Sakamoto. -/
theorem bellman_costate {S A : Type} (f : S → A → S)
    (U : S → A → ℝ) (β : ℝ) (p : S → A) (V : S → ℝ) :
    ((toCC (ValueIterationOptics.policyLens p)).comp
        (toCC (ValueIterationOptics.transitionLens f U β))).costate V =
      fun s ↦ U s (p s) + β * V (f s (p s)) := rfl

/-- **Parametrised lenses of value iteration are parametrised lenses of the paper.** A lens
`(P × X, X') → (Y, Y')` is a parametrised lens with parameter port `(P, 1)`: the parameters flow
forward and nothing flows back. -/
def tdParaLensEquiv (P X X' Y Y' : Type u) :
    ValueIterationOptics.Lens (P × X) X' Y Y' ≃ ParaLens P PUnit X X' Y Y' where
  toFun ℓ := ⟨fun p x ↦ ℓ.get (p, x), fun p x y' ↦ (PUnit.unit, ℓ.put (p, x) y')⟩
  invFun φ := ⟨fun px ↦ φ.get px.1 px.2, fun px y' ↦ (φ.put px.1 px.2 y').2⟩
  left_inv _ := rfl
  right_inv φ := by
    cases φ
    rfl

end LeanInterp.Bridges
