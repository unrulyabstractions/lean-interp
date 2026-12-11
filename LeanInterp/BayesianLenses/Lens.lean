import LeanInterp.BayesianLenses.Composition

/-!
# The category of Bayesian lenses

Smithe, *Bayesian Updates Compose Optically*, Section 3 (state-dependent channels and
Grothendieck lenses), Section 4 (Definition 4.3, Bayesian lenses) and Corollary 5.3; thesis,
Chapter 4.

A **lens** is a pair of maps that run in opposite directions: a forward map that views, and a
backward map that updates. A **state-dependent lens** `(X, A) ⇸ (Y, B)` has a forward channel
`c : X ⟶ Y` and, for each prior `π` on `X`, a backward channel `c†_π : B ⟶ A`. Two such lenses
compose with the backward channels in the reverse order, and the second one is evaluated at the
prior that the first one pushes forward:

`(c, c†) ≫ (d, d†) = (c ≫ d, π ↦ d†_{c ∘ π} ≫ c†_π)`.

This is the lens category `StatLens` (the Grothendieck lenses of Section 3). A **Bayesian lens** is
the case where the backward channel is a Bayesian inversion. For these **exact** lenses the
product rule holds at every prior, `ExactLens`, and Theorem 5.2 says they are closed under
composition. A channel with a chosen inversion is an exact lens, so channels embed into exact
lenses (Corollary 5.3).

We state the embedding without quotienting by almost-equality. Two exact lenses with the same
forward channel have almost-equal backward channels (`ExactLens.stronglyEquiv_of_fwd_eq`), so the
forward functor `ExactLens.forget` is full and faithful up to strong equivalence. The canonical
choice `ExactLens.canonical` composes up to strong equivalence (`ExactLens.canonical_comp`). This
is the thesis's "almost sure section" (Remark 4.3.16).

## Main declarations

* `BayesianLenses.StatLens`, with `Category` instance `BayesianLenses.StatObj`.
* `BayesianLenses.ExactLens`: exact simple Bayesian lenses, a category `BayesianLenses.BayesObj`.
* `BayesianLenses.ExactLens.forget`: the functor to `DStoch` returning the forward channel; it is
  full (`BayesianLenses.ExactLens.forget_full`).
* `BayesianLenses.ExactLens.canonical`, `BayesianLenses.ExactLens.canonical_comp`: Corollary 5.3.
-/

namespace LeanInterp

open CategoryTheory

universe u

namespace BayesianLenses

noncomputable section

/-! ## State-dependent lenses -/

/-- An object of the lens category: a pair `(X, A)` of a type of causes and a type of beliefs
that the backward channel returns. -/
structure StatObj where
  /-- Build an object from the forward type and the backward type. -/
  of ::
  /-- The type on which the forward channel starts. -/
  base : DStoch.{u}
  /-- The type that the backward channel returns. -/
  fiber : DStoch.{u}

/-- A **state-dependent lens** `(X, A) ⇸ (Y, B)` (Section 3): a forward channel `X ⟶ Y`, and for
each prior on `X` a backward channel `B ⟶ A`. -/
@[ext] structure StatLens (S T : StatObj.{u}) where
  /-- The forward channel, the "view". -/
  fwd : S.base ⟶ T.base
  /-- The backward channel for each prior, the "update". -/
  bwd : PMF S.base → (T.fiber ⟶ S.fiber)

/-- **Lens composition.** The forward channels compose in order. The backward channel of the
second lens is taken at the prior pushed through the first, and then followed by the backward
channel of the first lens. -/
def StatLens.comp {S T U : StatObj.{u}} (f : StatLens S T) (g : StatLens T U) : StatLens S U where
  fwd := f.fwd ≫ g.fwd
  bwd π := g.bwd (π.bind f.fwd) ≫ f.bwd π

/-- Lenses with their identity and composition. The identity lens has the identity channel as
both its forward and backward parts. -/
instance : CategoryStruct StatObj.{u} where
  Hom S T := StatLens S T
  id S := ⟨𝟙 S.base, fun _ => 𝟙 S.fiber⟩
  comp := StatLens.comp

/-- Pushing a prior through the identity channel changes nothing. -/
@[simp] theorem bind_id {X : DStoch.{u}} (π : PMF X) : π.bind (𝟙 X) = π := PMF.bind_pure π

/-- The backward channel of a composite lens. -/
@[simp] theorem StatLens.comp_bwd {S T U : StatObj.{u}} (f : S ⟶ T) (g : T ⟶ U) (π : PMF S.base) :
    (f ≫ g).bwd π = g.bwd (π.bind f.fwd) ≫ f.bwd π := rfl

/-- The forward channel of a composite lens. -/
@[simp] theorem StatLens.comp_fwd {S T U : StatObj.{u}} (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).fwd = f.fwd ≫ g.fwd := rfl

/-- The backward channel of the identity lens. -/
@[simp] theorem StatLens.id_bwd (S : StatObj.{u}) (π : PMF S.base) :
    (𝟙 S : S ⟶ S).bwd π = 𝟙 S.fiber := rfl

/-- The forward channel of the identity lens. -/
@[simp] theorem StatLens.id_fwd (S : StatObj.{u}) : (𝟙 S : S ⟶ S).fwd = 𝟙 S.base := rfl

/-- **The category of state-dependent lenses** (Section 3). Composition is associative because
pushing a prior through `f ≫ g` is pushing it through `f` and then `g`. -/
instance : Category StatObj.{u} where
  id_comp f := by
    apply StatLens.ext
    · simp
    · funext π
      simp
  comp_id f := by
    apply StatLens.ext
    · simp
    · funext π
      simp
  assoc f g h := by
    apply StatLens.ext
    · simp
    · funext π
      simp [bind_comp]

/-! ## Exact Bayesian lenses -/

/-- A **simple exact Bayesian lens** `X ⇸ Y` (Definition 5.1): a forward channel `c`, and for each
prior `π` a backward channel that is a Bayesian inversion of `c` at `π`. -/
@[ext] structure ExactLens (X Y : DStoch.{u}) where
  /-- The forward channel. -/
  fwd : X ⟶ Y
  /-- The backward channel at each prior. -/
  bwd : PMF X → (Y ⟶ X)
  /-- The backward channel inverts the forward one at every prior. -/
  exact : ∀ π, IsInversion fwd π (bwd π)

/-- An object of the category of exact lenses: a type. This wrapper keeps the category of lenses
apart from `DStoch` itself. -/
structure BayesObj where
  /-- Build an object from a type of values. -/
  of ::
  /-- The underlying object of `DStoch`. -/
  carrier : DStoch.{u}

/-- **Exact lenses compose** (Theorem 5.2). The composite backward channel is again a Bayesian
inversion, so exact lenses are closed under lens composition. -/
def ExactLens.comp {X Y Z : DStoch.{u}} (f : ExactLens X Y) (g : ExactLens Y Z) :
    ExactLens X Z where
  fwd := f.fwd ≫ g.fwd
  bwd π := g.bwd (π.bind f.fwd) ≫ f.bwd π
  exact π := (f.exact π).comp (g.exact (π.bind f.fwd))

/-- Exact lenses with their identity and composition. -/
instance : CategoryStruct BayesObj.{u} where
  Hom X Y := ExactLens X.carrier Y.carrier
  id X := ⟨𝟙 X.carrier, fun _ => 𝟙 X.carrier, fun π => IsInversion.id π⟩
  comp := ExactLens.comp

/-- The backward channel of a composite exact lens. -/
@[simp] theorem ExactLens.comp_bwd {X Y Z : BayesObj.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (π : PMF X.carrier) : (f ≫ g).bwd π = g.bwd (π.bind f.fwd) ≫ f.bwd π := rfl

/-- The forward channel of a composite exact lens. -/
@[simp] theorem ExactLens.comp_fwd {X Y Z : BayesObj.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).fwd = f.fwd ≫ g.fwd := rfl

/-- The backward channel of the identity exact lens. -/
@[simp] theorem ExactLens.id_bwd (X : BayesObj.{u}) (π : PMF X.carrier) :
    (𝟙 X : X ⟶ X).bwd π = 𝟙 X.carrier := rfl

/-- The forward channel of the identity exact lens. -/
@[simp] theorem ExactLens.id_fwd (X : BayesObj.{u}) : (𝟙 X : X ⟶ X).fwd = 𝟙 X.carrier := rfl

/-- **The category of exact Bayesian lenses** (Definition 4.3 with exact lenses, Corollary 5.3).
Composition is lens composition. -/
instance : Category BayesObj.{u} where
  id_comp f := by
    apply ExactLens.ext
    · simp
    · funext π
      simp
  comp_id f := by
    apply ExactLens.ext
    · simp
    · funext π
      simp
  assoc f g h := by
    apply ExactLens.ext
    · simp
    · funext π
      simp [bind_comp]

/-- **Forgetting the backward channel.** The functor from exact lenses to channels that returns
the forward channel. -/
def ExactLens.forget : BayesObj.{u} ⥤ DStoch.{u} where
  obj X := X.carrier
  map f := f.fwd

/-- **Strong equivalence** (thesis, Remark 4.3.16). Two exact lenses are strongly equivalent when
they have the same forward channel and their backward channels are almost-equal at every prior,
that is, they agree wherever the observation has positive probability. -/
def ExactLens.StronglyEquiv {X Y : DStoch.{u}} (f g : ExactLens X Y) : Prop :=
  f.fwd = g.fwd ∧ ∀ π, AlmostEq (π.bind f.fwd) (f.bwd π) (g.bwd π)

/-- **Exact lenses over one channel are strongly equivalent.** If two exact lenses have the same
forward channel, their backward channels agree at every prior wherever the observation has
positive probability. So the forward functor is faithful up to strong equivalence. -/
theorem ExactLens.stronglyEquiv_of_fwd_eq {X Y : DStoch.{u}} (f g : ExactLens X Y)
    (h : f.fwd = g.fwd) : f.StronglyEquiv g := by
  refine ⟨h, fun π => ?_⟩
  have hg : IsInversion f.fwd π (g.bwd π) := h ▸ g.exact π
  exact (f.exact π).almostEq hg

/-- **The canonical exact lens of a channel.** Its backward channel is the canonical Bayesian
inversion `bayesInverse`. -/
def ExactLens.canonical {X Y : DStoch.{u}} (c : X ⟶ Y) : ExactLens X Y :=
  ⟨c, bayesInverse c, isInversion_bayesInverse c⟩

/-- **Every channel is the forward part of an exact lens** (Corollary 4.3.15, on morphisms): the
forgetful functor is full. -/
instance ExactLens.forget_full : ExactLens.forget.{u}.Full where
  map_surjective c := ⟨ExactLens.canonical c, rfl⟩

/-- **The almost sure section** (thesis, Corollary 4.3.15 and Remark 4.3.16; Smithe, Corollary
5.3). The canonical lens of a composite is strongly equivalent to the lens composite of the
canonical lenses. So channels embed into exact lenses, functorially up to strong equivalence. -/
theorem ExactLens.canonical_comp {X Y Z : DStoch.{u}} (c : X ⟶ Y) (d : Y ⟶ Z) :
    (canonical (c ≫ d)).StronglyEquiv ((canonical c).comp (canonical d)) :=
  ⟨rfl, fun π => bayesInverse_comp c d π⟩

/-- The canonical lens of the identity channel is strongly equivalent to the identity lens. -/
theorem ExactLens.canonical_id (X : DStoch.{u}) :
    (canonical (𝟙 X)).StronglyEquiv (𝟙 (BayesObj.of X)) :=
  stronglyEquiv_of_fwd_eq _ _ rfl

end

end BayesianLenses

end LeanInterp
