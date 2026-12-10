import LeanInterp.CompositionalAbstraction.Semantics

/-!
# Discrete stochastic maps form a Markov category (Lorenz and Tull, Example 3)

The paper's main semantics category for probabilistic causal models is `FStoch` (Example 3). Its
objects are finite sets. A morphism `f : X → Y` is a **probability channel**: for each input
`x` it gives a probability distribution `f(- | x)` over `Y`. Channels compose by summing over the
middle value, `(g ∘ f)(z | x) = Σ_y g(z | y) f(y | x)`, and they run side by side as independent
channels, `(f ⊗ g)(w, z | x, y) = f(w | x) g(z | y)`.

**Plain intuition.** A channel is a random process: feed it an input, and it returns a random
output. Composing two channels runs one and feeds its random output to the other. Running two
channels side by side runs them independently. Copying a value and discarding it are channels
with no randomness.

## The encoding

We use Mathlib's probability mass functions `PMF Y`: a function `Y → [0, ∞]` that sums to `1`. A
channel `X → Y` is then a function `X → PMF Y`. Composition is `PMF.bind`, and the identity is the
point distribution `PMF.pure`. This is the **Kleisli category** of the monad `PMF`.

We do not require the sets to be finite. A `PMF` on any type has countable support, so the
category `DStoch` of all types with these channels contains the paper's `FStoch` as its full
subcategory on finite types. No result we formalize uses finiteness, and the causal models of
`Causal/` have value types that need not be finite. So we state every result for `DStoch`; the
finite case is the restriction.

We build the structure by hand rather than through Mathlib's `Stoch`, whose morphisms are
measure-theoretic Markov kernels. With `PMF` every equation of channels reduces to the monad laws
of `PMF` and the fact that independent samples may be drawn in either order (`PMF.bind_comm`).

## Main declarations

* `DStoch`, its `Category`, `MonoidalCategory`, `SymmetricCategory` instances.
* `DStoch.instMarkov`: `DStoch` is a `MarkovCategory` (Definition 2).
* `DStoch.ofFun`: a function as a channel with no randomness.
* `DStoch.deterministic_iff`: a channel is deterministic (Equation (2)) exactly when it comes from
  a function, as Example 3 states.
* `DStoch.sharpStateEquiv`: sharp states of `X` (Equation (3)) are the elements of `X`.
* `DStoch.epi_ofFun_iff`: a function channel is epic exactly when the function is surjective.
-/

namespace CompositionalAbstraction

open CategoryTheory MonoidalCategory ComonObj

universe u

/-- An object of `DStoch`, the category of **discrete stochastic maps**: a type of values. The
paper's `FStoch` (Example 3) is the full subcategory on finite types. -/
structure DStoch : Type (u + 1) where
  /-- Make an object from a type of values. -/
  of ::
  /-- The values of the object. -/
  carrier : Type u

namespace DStoch

noncomputable section

instance : CoeSort DStoch (Type u) := ⟨DStoch.carrier⟩

/-! ## The category -/

/-- **Example 3, the category.** A morphism `X ⟶ Y` is a channel: a probability distribution on
`Y` for each value of `X`. Composition runs the first channel and feeds its random output to the
second (`PMF.bind`), which is the paper's matrix product. The identity returns its input with
probability one. -/
instance : LargeCategory DStoch.{u} where
  Hom X Y := X → PMF Y
  id _ := PMF.pure
  comp f g := fun x ↦ (f x).bind g
  id_comp f := funext fun x ↦ PMF.pure_bind x f
  comp_id f := funext fun x ↦ PMF.bind_pure (f x)
  assoc f g h := funext fun x ↦ PMF.bind_bind (f x) g h

variable {X Y Z W : DStoch.{u}}

/-- Two channels are equal when they give the same distribution at every input. -/
@[ext] theorem hom_ext {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g := funext h

/-- Composite channels sample the first channel and feed the result to the second. -/
@[simp] theorem comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) : (f ≫ g) x = (f x).bind g := rfl

/-- The identity channel returns its input with probability one. -/
@[simp] theorem id_apply (x : X) : (𝟙 X : X ⟶ X) x = PMF.pure x := rfl

/-- A function, read as a channel with no randomness: `x` goes to the point distribution at
`f x`. Example 3 calls these the deterministic morphisms. -/
def ofFun (f : X → Y) : X ⟶ Y := fun x ↦ PMF.pure (f x)

/-- A function channel returns the point distribution at the function's value. -/
@[simp] theorem ofFun_apply (f : X → Y) (x : X) : ofFun f x = PMF.pure (f x) := rfl

/-- Composing function channels composes the functions. -/
theorem ofFun_comp (f : X → Y) (g : Y → Z) : ofFun f ≫ ofFun g = ofFun (g ∘ f) := by
  ext x; simp

/-- The identity channel is the function channel of the identity. -/
theorem ofFun_id : ofFun (id : X → X) = 𝟙 X := rfl

/-- An isomorphism of channels from a bijection of value types. -/
@[simps]
def isoOfEquiv (e : X ≃ Y) : X ≅ Y where
  hom := ofFun e
  inv := ofFun e.symm
  hom_inv_id := by ext x; simp
  inv_hom_id := by ext x; simp

/-! ## Independent channels side by side -/

/-- Two independent random values as one random pair: sample `a` from `p` and `b` from `q`. -/
def prodPMF {α β : Type u} (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind fun a ↦ q.bind fun b ↦ PMF.pure (a, b)

/-- The two samples of an independent pair can be drawn in either order. -/
theorem prodPMF_bind_comm {α β γ : Type u} (p : PMF α) (q : PMF β) (f : α → β → PMF γ) :
    (p.bind fun a ↦ q.bind fun b ↦ f a b) = q.bind fun b ↦ p.bind fun a ↦ f a b :=
  PMF.bind_comm p q f

/-- **Example 3, the monoidal product.** On objects `X ⊗ Y = X × Y`; on channels, `f ⊗ g` runs
`f` and `g` independently, `(f ⊗ g)(w, z | x, y) = f(w | x) g(z | y)`. The unit `I` is a
one-point set. The associator, unitors and braiding are the evident bijections of pairs. -/
instance : MonoidalCategory DStoch.{u} where
  tensorObj X Y := of (X × Y)
  whiskerLeft X _ _ g := fun p ↦ (g p.2).bind fun b ↦ PMF.pure (p.1, b)
  whiskerRight f Y := fun p ↦ (f p.1).bind fun a ↦ PMF.pure (a, p.2)
  tensorHom f g := fun p ↦ (f p.1).bind fun a ↦ (g p.2).bind fun b ↦ PMF.pure (a, b)
  tensorUnit := of PUnit
  associator X Y Z := isoOfEquiv (Equiv.prodAssoc X Y Z)
  leftUnitor X := isoOfEquiv (Equiv.punitProd X)
  rightUnitor X := isoOfEquiv (Equiv.prodPUnit X)
  tensorHom_def f g := by
    ext1 p
    simp [PMF.bind_bind, PMF.pure_bind]
  id_tensorHom_id X Y := by
    ext1 p
    simp [PMF.pure_bind]
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    ext1 p
    simp only [comp_apply, PMF.bind_bind, PMF.pure_bind]
    exact congrArg _ (funext fun a ↦ PMF.bind_comm _ _ _)
  whiskerLeft_id X Y := by
    ext1 p
    simp [PMF.pure_bind]
  id_whiskerRight X Y := by
    ext1 p
    simp [PMF.pure_bind]
  associator_naturality f₁ f₂ f₃ := by
    ext1 p
    simp [PMF.bind_bind, PMF.pure_bind]
  leftUnitor_naturality f := by
    ext1 p
    simp [PMF.pure_bind, PMF.bind_pure]
  rightUnitor_naturality f := by
    ext1 p
    simp [PMF.pure_bind, PMF.bind_pure]
  pentagon W X Y Z := by
    ext1 p
    simp [PMF.pure_bind]
  triangle X Y := by
    ext1 p
    simp [PMF.pure_bind]

/-- Running `f` beside `g` samples `f` on the first value and `g` on the second, independently. -/
@[simp] theorem tensorHom_apply {X₁ Y₁ X₂ Y₂ : DStoch.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (p : X₁ × X₂) :
    (f ⊗ₘ g : (X₁ ⊗ X₂ : DStoch) ⟶ (Y₁ ⊗ Y₂ : DStoch)) p =
      (f p.1).bind fun a ↦ (g p.2).bind fun b ↦ PMF.pure (a, b) := rfl

/-- Whiskering on the left runs the channel on the second value and keeps the first. -/
@[simp] theorem whiskerLeft_apply (X : DStoch.{u}) {Y₁ Y₂ : DStoch.{u}} (g : Y₁ ⟶ Y₂)
    (p : X × Y₁) :
    (X ◁ g : (X ⊗ Y₁ : DStoch) ⟶ (X ⊗ Y₂ : DStoch)) p = (g p.2).bind fun b ↦ PMF.pure (p.1, b) :=
  rfl

/-- Whiskering on the right runs the channel on the first value and keeps the second. -/
@[simp] theorem whiskerRight_apply {X₁ X₂ : DStoch.{u}} (f : X₁ ⟶ X₂) (Y : DStoch.{u})
    (p : X₁ × Y) :
    (f ▷ Y : (X₁ ⊗ Y : DStoch) ⟶ (X₂ ⊗ Y : DStoch)) p = (f p.1).bind fun a ↦ PMF.pure (a, p.2) :=
  rfl

/-- The associator rebrackets a triple. -/
@[simp] theorem associator_hom_apply (X Y Z : DStoch.{u}) (p : (X × Y) × Z) :
    (α_ X Y Z).hom p = PMF.pure (p.1.1, p.1.2, p.2) := rfl

/-- The inverse associator rebrackets a triple the other way. -/
@[simp] theorem associator_inv_apply (X Y Z : DStoch.{u}) (p : X × Y × Z) :
    (α_ X Y Z).inv p = PMF.pure ((p.1, p.2.1), p.2.2) := rfl

/-- The left unitor drops the one-point first value. -/
@[simp] theorem leftUnitor_hom_apply (X : DStoch.{u}) (p : PUnit × X) :
    (λ_ X).hom p = PMF.pure p.2 := rfl

/-- The inverse left unitor pairs a value with the point. -/
@[simp] theorem leftUnitor_inv_apply (X : DStoch.{u}) (x : X) :
    (λ_ X).inv x = PMF.pure (PUnit.unit, x) := rfl

/-- The right unitor drops the one-point second value. -/
@[simp] theorem rightUnitor_hom_apply (X : DStoch.{u}) (p : X × PUnit) :
    (ρ_ X).hom p = PMF.pure p.1 := rfl

/-- The inverse right unitor pairs a value with the point. -/
@[simp] theorem rightUnitor_inv_apply (X : DStoch.{u}) (x : X) :
    (ρ_ X).inv x = PMF.pure (x, PUnit.unit) := rfl

/-! ## Swapping, copying and discarding -/

/-- **Swapping wires.** The braiding swaps the two values of a pair; swapping twice changes
nothing, so the monoidal category is symmetric. -/
instance : SymmetricCategory DStoch.{u} where
  braiding X Y :=
    { hom := ofFun Prod.swap
      inv := ofFun Prod.swap
      hom_inv_id := by ext1 p; simp
      inv_hom_id := by ext1 p; simp }
  braiding_naturality_right X _ _ f := by
    ext1 p
    simp [PMF.pure_bind, PMF.bind_bind]
  braiding_naturality_left f Z := by
    ext1 p
    simp [PMF.pure_bind, PMF.bind_bind]
  hexagon_forward X Y Z := by
    ext1 p
    simp [PMF.pure_bind]
  hexagon_reverse X Y Z := by
    ext1 p
    simp [PMF.pure_bind]
  symmetry X Y := by
    ext1 p
    simp [PMF.pure_bind]

/-- The braiding swaps the two values. -/
@[simp] theorem braiding_hom_apply (X Y : DStoch.{u}) (p : X × Y) :
    (β_ X Y).hom p = PMF.pure (p.2, p.1) := rfl

/-- **Copying and discarding** (Example 3). Copying sends `x` to the pair `(x, x)` with
probability one, `copy(y, z | x) = δ_{x,y,z}`. Discarding sends every value to the single point of
the unit. We give this comonoid structure only through the copy-discard instance below, so that
there is one path to it for instance search. -/
abbrev copyDiscardComon (X : DStoch.{u}) : ComonObj X where
  counit := ofFun fun _ ↦ PUnit.unit
  comul := ofFun fun x ↦ (x, x)
  counit_comul := by
    ext1 x
    simp [PMF.pure_bind]
  comul_counit := by
    ext1 x
    simp [PMF.pure_bind]
  comul_assoc := by
    ext1 x
    simp [PMF.pure_bind]

section

attribute [local instance] copyDiscardComon

/-- Copying, through the comonoid structure, before the copy-discard instance exists. -/
theorem copy_apply_aux (X : DStoch.{u}) (x : X) :
    (Δ[X] : X ⟶ X ⊗ X) x = PMF.pure (x, x) := rfl

/-- Discarding, through the comonoid structure, before the copy-discard instance exists. -/
theorem discard_apply_aux (X : DStoch.{u}) (x : X) :
    (ε[X] : X ⟶ 𝟙_ DStoch) x = PMF.pure PUnit.unit := rfl

/-- **Discrete stochastic maps form a copy-discard category.** Copying is commutative, and copying
or discarding a pair is copying or discarding each part. -/
instance instCopyDiscard : CopyDiscardCategory DStoch.{u} where
  comonObj := copyDiscardComon
  isCommComonObj X := ⟨by ext1 x; exact PMF.pure_bind _ _⟩
  copy_tensor X Y := by
    ext1 p
    change PMF.pure (p, p) = _
    simp [copy_apply_aux, PMF.pure_bind, tensorμ]
  discard_tensor X Y := by
    ext1 p
    change PMF.pure PUnit.unit = _
    simp [discard_apply_aux, PMF.pure_bind]
  copy_unit := by
    ext1 ⟨⟩
    rfl
  discard_unit := by
    ext1 p
    change PMF.pure PUnit.unit = PMF.pure p
    rfl

end

/-- Copying `x` gives the pair `(x, x)`. -/
@[simp] theorem copy_apply (X : DStoch.{u}) (x : X) : (Δ[X] : X ⟶ X ⊗ X) x = PMF.pure (x, x) :=
  rfl

/-- Discarding gives the single point of the unit. -/
@[simp] theorem discard_apply (X : DStoch.{u}) (x : X) :
    (ε[X] : X ⟶ 𝟙_ DStoch) x = PMF.pure PUnit.unit := rfl

/-- **Example 3 is a Markov category** (Definition 2). Discarding the output of any channel is the
same as discarding its input, because every channel gives a distribution with total mass one. -/
instance instMarkov : MarkovCategory DStoch.{u} where
  discard_natural f := by
    ext1 x
    exact PMF.bind_const (f x) _


/-! ## Deterministic channels are functions (Example 3) -/

/-- Composing a channel with a function channel pushes its distribution forward along the
function. -/
@[simp] theorem comp_ofFun_apply (f : X ⟶ Y) (g : Y → Z) (x : X) :
    (f ≫ ofFun g) x = (f x).map g := rfl

/-- Composing a function channel with a channel feeds it the function's value. -/
@[simp] theorem ofFun_comp_apply (g : X → Y) (f : Y ⟶ Z) (x : X) :
    (ofFun g ≫ f) x = f (g x) := PMF.pure_bind _ _

/-- A distribution whose support is the single point `a` is the point distribution at `a`. -/
theorem eq_pure_of_support_eq {α : Type u} (p : PMF α) (a : α) (h : p.support = {a}) :
    p = PMF.pure a := by
  ext b
  by_cases hb : b = a
  · subst hb
    rw [PMF.pure_apply_self]
    exact (p.apply_eq_one_iff b).2 h
  · rw [PMF.pure_apply_of_ne _ _ hb, p.apply_eq_zero_iff, h]
    exact hb

/-- Point distributions at different points differ. -/
theorem pure_injective {α : Type u} : Function.Injective (PMF.pure : α → PMF α) := by
  intro a b h
  have := congrArg PMF.support h
  rwa [PMF.support_pure, PMF.support_pure, Set.singleton_eq_singleton_iff] at this

/-- A function channel is **deterministic** (Equation (2)): copying its output is the same as
running it on two copies of its input. -/
instance deterministic_ofFun (f : X → Y) : Deterministic (ofFun f) where
  hom_counit := by ext1 x; simp [PMF.pure_bind]
  hom_comul := by ext1 x; simp [PMF.pure_bind]

/-- A deterministic channel gives a point distribution at every input. The proof: if `a` and `b`
were both possible outputs at `x`, then running the channel twice independently could give the
pair `(a, b)`, while copying one output only gives pairs `(y, y)`; so `a = b`. -/
theorem exists_eq_pure_of_deterministic (f : X ⟶ Y) [Deterministic f] (x : X) :
    ∃ y, f x = PMF.pure y := by
  have h := congrFun (Deterministic.copy_natural f) x
  change (f x).bind (fun y ↦ PMF.pure (y, y)) = (PMF.pure (x, x)).bind (f ⊗ₘ f) at h
  rw [PMF.pure_bind, tensorHom_apply] at h
  obtain ⟨a, ha⟩ := (f x).support_nonempty
  refine ⟨a, eq_pure_of_support_eq _ _ (Set.eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb ↦ ?_⟩)⟩
  have hab : (a, b) ∈ ((f x).bind fun a ↦ (f x).bind fun b ↦ PMF.pure (a, b)).support := by
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨a, ha, b, hb, rfl⟩
  rw [← h] at hab
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hab
  obtain ⟨y, -, rfl, rfl⟩ := hab
  rfl

/-- **Example 3, deterministic morphisms.** A channel is deterministic (Equation (2)) exactly
when it comes from a function: `f = ofFun g` for some function `g`. -/
theorem deterministic_iff (f : X ⟶ Y) : Deterministic f ↔ ∃ g : X → Y, f = ofFun g := by
  constructor
  · intro hf
    choose g hg using exists_eq_pure_of_deterministic f
    exact ⟨g, funext hg⟩
  · rintro ⟨g, rfl⟩
    infer_instance

/-- **Example 3, sharp states.** A sharp state of `X` (Equation (3)), that is a deterministic
channel from the one-point set, is a point distribution `δ_x`. So sharp states of `X` are exactly
the elements of `X`. -/
def sharpStateEquiv (X : DStoch.{u}) : SharpState X ≃ X where
  toFun s := Classical.choose
    (@exists_eq_pure_of_deterministic _ _ s.state s.deterministic PUnit.unit)
  invFun x := ⟨ofFun fun _ ↦ x, inferInstance⟩
  left_inv s := by
    obtain ⟨state, det⟩ := s
    have h := Classical.choose_spec (@exists_eq_pure_of_deterministic _ _ state det PUnit.unit)
    simp only [SharpState.mk.injEq]
    ext1 ⟨⟩
    exact h.symm
  right_inv x := by
    have h := Classical.choose_spec
      (@exists_eq_pure_of_deterministic _ _ (ofFun fun _ : PUnit ↦ x) inferInstance PUnit.unit)
    exact (pure_injective h).symm

/-- The state of the sharp state at `x` is the point distribution at `x`. -/
@[simp] theorem sharpStateEquiv_symm_state (X : DStoch.{u}) (x : X) :
    ((sharpStateEquiv X).symm x).state = ofFun fun _ ↦ x := rfl

/-- Every sharp state is the point distribution at its element. -/
theorem sharpState_state_eq (X : DStoch.{u}) (s : SharpState X) :
    s.state = ofFun fun _ ↦ sharpStateEquiv X s := by
  conv_lhs => rw [← (sharpStateEquiv X).symm_apply_apply s]
  rfl

/-- **Epic function channels.** A function channel is an epimorphism exactly when the function is
surjective. The paper uses epimorphisms as its notion of a surjective abstraction map (Def. 14). -/
theorem epi_ofFun_iff (t : X → Y) : Epi (ofFun t) ↔ Function.Surjective t := by
  constructor
  · intro ht y
    by_contra hy
    push Not at hy
    classical
    let g : Y ⟶ of (ULift.{u} Bool) := fun _ ↦ PMF.pure (ULift.up true)
    let h : Y ⟶ of (ULift.{u} Bool) := fun y' ↦ PMF.pure (ULift.up (decide (y' ≠ y)))
    have hgh : ofFun t ≫ g = ofFun t ≫ h := by
      ext1 x
      simp [g, h, hy x]
    have := pure_injective (congrFun (ht.left_cancellation g h hgh) y)
    simp at this
  · intro ht
    constructor
    intro Z g h hgh
    ext1 y
    obtain ⟨x, rfl⟩ := ht y
    have := congrFun hgh x
    simpa using this

end

end DStoch

end CompositionalAbstraction
