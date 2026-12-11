import Mathlib

/-!
# Euclidean spaces and smooth maps

The two papers work with parametrised functions between finite dimensional real vector spaces.
We need the inner product to define a gradient, and we need the product of two spaces to be a
space of the same kind. The plain product `V × W` carries the sup norm, so we use Mathlib's
`WithLp 2 (V × W)`, the product with the Euclidean norm.

* `Euclid`: a finite dimensional real inner product space, bundled.
* `Euclid.prod V W`: the product `V ⊕₂ W`. `Euclid.unit`: the zero space `ℝ⁰`.
* `Euclid.Smooth V W`: a `C^∞` map from `V` to `W`.
-/

open scoped ContDiff

namespace LeanInterp.GradientLearning

/-- **Euclidean space**: a finite dimensional real inner product space, bundled with its
structure. The objects of both papers' parametrised categories. -/
structure Euclid : Type 1 where
  /-- The underlying type. -/
  carrier : Type
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℝ carrier]
  [finiteDimensional : FiniteDimensional ℝ carrier]

attribute [instance] Euclid.normedAddCommGroup Euclid.innerProductSpace
  Euclid.finiteDimensional

/-- A Euclidean space is read as its carrier type. -/
instance : CoeSort Euclid Type := ⟨Euclid.carrier⟩

namespace Euclid

/-- The Euclidean space of an inner product space of finite dimension. -/
abbrev of (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    Euclid := ⟨V⟩

/-- **Product of Euclidean spaces**, with the `L²` norm: `‖(v, w)‖² = ‖v‖² + ‖w‖²`. -/
noncomputable abbrev prod (V W : Euclid) : Euclid := ⟨WithLp 2 (V × W)⟩

/-- **The zero space** `ℝ⁰`, the unit of the product. -/
noncomputable abbrev unit : Euclid := of (EuclideanSpace ℝ (Fin 0))

/-- A smooth map between Euclidean spaces: the morphisms of the category `Smooth` of
Cruttwell et al. (Example 2.2). -/
structure Smooth (V W : Euclid) where
  /-- The underlying function. -/
  toFun : V → W
  /-- The function is infinitely differentiable. -/
  smooth : ContDiff ℝ ∞ toFun

end Euclid

end LeanInterp.GradientLearning
