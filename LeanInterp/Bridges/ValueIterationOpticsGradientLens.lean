import LeanInterp.GradientLearning.Lens
import LeanInterp.ValueIterationOptics.Lens

/-!
# Bridge: the lenses of value iteration and the lenses of gradient-based learning

Cruttwell et al. (arXiv 2103.01931, Definition 2.4) define the category `Lens C` of a cartesian
category `C`: a morphism is a forward part `get : A → B` and a backward part `put : A × B' → A'`.
Hedges and Rodríguez Sakamoto (arXiv 2206.04547, Section 3.1, Example 1) use the same pair in
`Set`. The deterministic part of the value-iteration formalization (`ValueIterationOptics.Lens`)
defines it concretely with a curried `put`.

This file shows the two are the same object for `C = Type`. A concrete lens is a morphism of
`Lens (Type u)`, and composition and identities correspond. So the deterministic Bellman backup
of `ValueIterationOptics.Deterministic` is a composite in the category that the backpropagation
functor of `GradientLearning` also lands in.

**What this does not say.** The stochastic optics of `ValueIterationOptics.Optic` have a random
forward pass and affine real feedback. They are not morphisms of `Lens (Type u)`. The lenses of
`BayesianLenses` have a Bayesian inversion as backward pass. We record both as analogies, not
theorems.

Main declarations:

* `toGradientLens`: a concrete lens as a morphism of `Lens (Type u)`.
* `toGradientLens_comp`, `toGradientLens_id`: it preserves composition and identities.
-/

namespace LeanInterp.Bridges

open CategoryTheory

universe u

/-- **A concrete lens as a lens of `GradientLearning`.** Same forward map. The backward map is
uncurried. -/
def toGradientLens {X X' Y Y' : Type u} (ℓ : ValueIterationOptics.Lens X X' Y Y') :
    (⟨X, X'⟩ : GradientLearning.Lens (Type u)) ⟶ ⟨Y, Y'⟩ where
  get := TypeCat.ofHom ℓ.get
  put := TypeCat.ofHom fun p : X × Y' => ℓ.put p.1 p.2

/-- **Composition agrees.** The composite of concrete lenses is the composite in
`Lens (Type u)`. -/
theorem toGradientLens_comp {X X' Y Y' Z Z' : Type u} (ℓ : ValueIterationOptics.Lens X X' Y Y')
    (m : ValueIterationOptics.Lens Y Y' Z Z') :
    toGradientLens (ℓ.comp m) = toGradientLens ℓ ≫ toGradientLens m := rfl

/-- **Identities agree.** -/
theorem toGradientLens_id (X X' : Type u) :
    toGradientLens (ValueIterationOptics.Lens.id : ValueIterationOptics.Lens X X' X X')
      = 𝟙 (⟨X, X'⟩ : GradientLearning.Lens (Type u)) := rfl

end LeanInterp.Bridges
