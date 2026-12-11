import Mathlib

/-!
# Discrete stochastic maps: the Kleisli category of `PMF` as a Markov category

A **probability channel** (or Markov kernel) `f : X → Y` gives, for each input `x`, a probability
distribution `f(- | x)` on `Y`. Channels compose by summing over the middle value,
`(g ∘ f)(z | x) = Σ_y g(z | y) f(y | x)`, and they run side by side as independent channels,
`(f ⊗ g)(w, z | x, y) = f(w | x) g(z | y)`. This file builds the category `DStoch` of types and
channels and proves that it is a Markov category in Mathlib's sense.

Several formalizations use it.

* Lorenz and Tull (Example 3) call its full subcategory on finite sets `FStoch`. Their causal
  models and queries live in it (`CompositionalAbstraction.DStoch` is this category).
* An autoregressive language model (Bradley and Vigneaux, Section 2.2) is a channel from prompts
  to next symbols, and its distribution on texts is an iterated composite of channels.
* The stochastic intervention of Zhu et al. (Remark 1) is a state, that is a channel out of the
  one-point type, and its averaging is composition.

**Plain intuition.** A channel is a random process: feed it an input, and it returns a random
output. Composing two channels runs one and feeds its random output to the other. Running two
channels side by side runs them independently. Copying a value and discarding it are channels
with no randomness.

## The encoding

We use Mathlib's probability mass functions `PMF Y`: a function `Y → [0, ∞]` that sums to `1`. A
channel `X → Y` is then a function `X → PMF Y`. Composition is `PMF.bind`, and the identity is the
point distribution `PMF.pure`. This is the **Kleisli category** of the monad `PMF`.

We do not require the sets to be finite. A `PMF` on any type has countable support, so `DStoch`
contains `FStoch` as its full subcategory on finite types.

We build the structure by hand rather than through Mathlib's `Stoch`, whose morphisms are
measure-theoretic Markov kernels. With `PMF` every equation of channels reduces to the monad laws
of `PMF` and the fact that independent samples may be drawn in either order (`PMF.bind_comm`).

## Main declarations

* `DStoch`, its `Category`, `MonoidalCategory`, `SymmetricCategory` instances.
* `DStoch.instMarkov`: `DStoch` is a Mathlib `MarkovCategory`.
* `DStoch.ofKernel`, `DStoch.comp_apply`: a function `α → PMF β` is a morphism, and composition
  is `PMF.bind`.
* `DStoch.ofFun`, `DStoch.deterministic_iff`: deterministic morphisms are exactly functions.
* `DStoch.ofPMF`, `DStoch.stateEquiv`: states `𝟙_ ⟶ X` are exactly distributions on `X`.
* `DStoch.epi_ofFun_iff`: a function channel is epic exactly when the function is surjective.

* `DStoch.iterate`, `DStoch.reachProb`, `DStoch.reachProb_mul_le`: a channel `k : X ⟶ X` run
  `n` times, and the best probability of going from `x` to `y` in some number of steps. These
  probabilities make `X` a category enriched over `[0, 1]`.
* `DStoch.IsLumpable`, `DStoch.exists_coarse_iff_isLumpable`: a channel has a coarse-grained
  version along a surjection exactly when it is lumpable.
-/

namespace LeanInterp

open CategoryTheory MonoidalCategory ComonObj

open scoped ENNReal

universe u

/-- An object of `DStoch`, the category of **discrete stochastic maps**: a type of values.
Lorenz and Tull's `FStoch` (Example 3) is the full subcategory on finite types. -/
structure DStoch : Type (u + 1) where
  /-- Make an object from a type of values. -/
  of ::
  /-- The values of the object. -/
  carrier : Type u

namespace DStoch

noncomputable section

/-- An object of `DStoch` can be used as the type of its values. -/
instance : CoeSort DStoch (Type u) := ⟨DStoch.carrier⟩

/-! ## The category -/

/-- **The category of channels.** A morphism `X ⟶ Y` is a channel: a probability distribution on
`Y` for each value of `X`. Composition runs the first channel and feeds its random output to the
second (`PMF.bind`), which is the matrix product of stochastic matrices. The identity returns its
input with probability one. -/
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

/-- **Composition is `bind`.** The composite channel samples the first channel and feeds the
result to the second. -/
@[simp] theorem comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) : (f ≫ g) x = (f x).bind g := rfl

/-- The identity channel returns its input with probability one. -/
@[simp] theorem id_apply (x : X) : (𝟙 X : X ⟶ X) x = PMF.pure x := rfl

/-- **Chapman–Kolmogorov.** The probability that the composite channel sends `x` to `z` sums,
over every middle value `y`, the probability of going from `x` to `y` and then from `y` to `z`. -/
theorem comp_apply_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) (z : Z) :
    (f ≫ g) x z = ∑' y, f x y * g y z := PMF.bind_apply _ _ _

/-- A **Markov kernel** `k : α → PMF β` read as a morphism of `DStoch`. This is the identity on
data: a morphism of `DStoch` is a Markov kernel. -/
def ofKernel {α β : Type u} (k : α → PMF β) : of α ⟶ of β := k

/-- The channel of a kernel gives the kernel's distribution. -/
@[simp] theorem ofKernel_apply {α β : Type u} (k : α → PMF β) (a : α) : ofKernel k a = k a := rfl

/-- A function, read as a channel with no randomness: `x` goes to the point distribution at
`f x`. Lorenz and Tull's Example 3 calls these the deterministic morphisms. -/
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

/-- **The monoidal product.** On objects `X ⊗ Y = X × Y`; on channels, `f ⊗ g` runs `f` and `g`
independently, `(f ⊗ g)(w, z | x, y) = f(w | x) g(z | y)`. The unit `I` is a one-point set. The
associator, unitors and braiding are the evident bijections of pairs. -/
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

/-- **Copying and discarding.** Copying sends `x` to the pair `(x, x)` with probability one,
`copy(y, z | x) = δ_{x,y,z}`. Discarding sends every value to the single point of the unit. We
give this comonoid structure only through the copy-discard instance below, so that there is one
path to it for instance search. -/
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

/-- **`DStoch` is a Markov category** (Lorenz and Tull, Definition 2). Discarding the output of
any channel is the same as discarding its input, because every channel gives a distribution with
total mass one. -/
instance instMarkov : MarkovCategory DStoch.{u} where
  discard_natural f := by
    ext1 x
    exact PMF.bind_const (f x) _

/-! ## States are distributions -/

/-- The **state** of a distribution `μ` on `X`: the channel from the one-point type that returns
`μ`. Lorenz and Tull draw states as boxes with no input. -/
def ofPMF (μ : PMF X) : 𝟙_ DStoch ⟶ X := fun _ ↦ μ

/-- The state of `μ` returns `μ`. -/
@[simp] theorem ofPMF_apply (μ : PMF X) (u : PUnit) : ofPMF μ u = μ := rfl

/-- **States are distributions.** A channel from the one-point type is the same thing as one
distribution on its output. -/
def stateEquiv (X : DStoch.{u}) : (𝟙_ DStoch ⟶ X) ≃ PMF X where
  toFun s := s PUnit.unit
  invFun := ofPMF
  left_inv _ := funext fun ⟨⟩ ↦ rfl
  right_inv _ := rfl

/-- Feeding a state into a channel binds the distribution: `μ ≫ f` is `μ.bind f`. -/
theorem ofPMF_comp (μ : PMF X) (f : X ⟶ Y) : ofPMF μ ≫ f = ofPMF (μ.bind f) := rfl

/-- Feeding a state into a function channel pushes the distribution forward. -/
theorem ofPMF_comp_ofFun (μ : PMF X) (g : X → Y) : ofPMF μ ≫ ofFun g = ofPMF (μ.map g) := rfl

/-- The state of a point distribution is the constant function channel. Lorenz and Tull call it
a sharp state. -/
theorem ofPMF_pure (x : X) : ofPMF (PMF.pure x) = ofFun fun _ ↦ x := rfl

/-! ## Deterministic channels are functions -/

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

/-- Different functions give different function channels. -/
theorem ofFun_injective : Function.Injective (ofFun : (X → Y) → (X ⟶ Y)) :=
  fun _ _ h ↦ funext fun x ↦ pure_injective (congrFun h x)

/-- A function channel is **deterministic**: copying its output is the same as running it on two
copies of its input. -/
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

/-- **Deterministic morphisms are functions** (Lorenz and Tull, Example 3). A channel is
deterministic (their Equation (2)) exactly when it comes from a function: `f = ofFun g`. -/
theorem deterministic_iff (f : X ⟶ Y) : Deterministic f ↔ ∃ g : X → Y, f = ofFun g := by
  constructor
  · intro hf
    choose g hg using exists_eq_pure_of_deterministic f
    exact ⟨g, funext hg⟩
  · rintro ⟨g, rfl⟩
    infer_instance

/-- **Epic function channels.** A function channel is an epimorphism exactly when the function is
surjective. Lorenz and Tull use epimorphisms as their notion of a surjective abstraction map
(Definition 14). -/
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

/-! ## Iterated channels and reachability -/

/-- The channel `k : X ⟶ X` run `n` times in a row, `k ≫ k ≫ ⋯ ≫ k`. The zeroth iterate is the
identity. If `k` is the transition kernel of a Markov chain, `iterate k n x y` is the probability
of being at `y` after `n` steps from `x`. -/
def iterate (k : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => k ≫ iterate k n

/-- Running a channel zero times does nothing. -/
@[simp] theorem iterate_zero (k : X ⟶ X) : iterate k 0 = 𝟙 X := rfl

/-- Running a channel `n + 1` times is one step followed by `n` more. -/
theorem iterate_succ (k : X ⟶ X) (n : ℕ) : iterate k (n + 1) = k ≫ iterate k n := rfl

/-- Running a channel `m + n` times is `m` times followed by `n` times. -/
theorem iterate_add (k : X ⟶ X) (m n : ℕ) : iterate k (m + n) = iterate k m ≫ iterate k n := by
  induction m with
  | zero => rw [Nat.zero_add, iterate_zero, Category.id_comp]
  | succ m ih => rw [Nat.succ_add, iterate_succ, ih, iterate_succ, Category.assoc]

/-- Running a channel `n + 1` times is `n` steps followed by one more. -/
theorem iterate_succ' (k : X ⟶ X) (n : ℕ) : iterate k (n + 1) = iterate k n ≫ k := by
  rw [iterate_add k n 1, iterate_succ, iterate_zero, Category.comp_id]

/-- Going from `x` to `y` in `m` steps and then from `y` to `z` in `n` steps is one way of going
from `x` to `z` in `m + n` steps, so its probability is at most that of the latter. -/
theorem iterate_mul_le (k : X ⟶ X) (m n : ℕ) (x y z : X) :
    iterate k m x y * iterate k n y z ≤ iterate k (m + n) x z := by
  rw [iterate_add, comp_apply_apply]
  exact le_tsum (fun w ↦ iterate k m x w * iterate k n w z) y

/-- The **reachability probability** of `y` from `x` under `k`: the largest probability, over all
step counts `n`, of being at `y` after exactly `n` steps from `x`. When the chain can visit `y`
at only one step count, as a language model visits a text only at the step that matches its
length, this is the probability that the chain ever visits `y`. -/
def reachProb (k : X ⟶ X) (x y : X) : ℝ≥0∞ := ⨆ n, iterate k n x y

/-- The probability of being at `y` after `n` steps is at most the reachability probability. -/
theorem iterate_apply_le_reachProb (k : X ⟶ X) (n : ℕ) (x y : X) :
    iterate k n x y ≤ reachProb k x y :=
  le_iSup (fun n ↦ iterate k n x y) n

/-- Reachability probabilities are probabilities: at most one. -/
theorem reachProb_le_one (k : X ⟶ X) (x y : X) : reachProb k x y ≤ 1 :=
  iSup_le fun _ ↦ PMF.coe_le_one _ _

/-- Every value reaches itself with probability one, in zero steps. -/
theorem reachProb_self (k : X ⟶ X) (x : X) : reachProb k x x = 1 := by
  refine le_antisymm (reachProb_le_one k x x) ?_
  have h := iterate_apply_le_reachProb k 0 x x
  rwa [iterate_zero, id_apply, PMF.pure_apply_self] at h

/-- **Reachability composes.** Reaching `y` from `x` and then `z` from `y` is at most as likely as
reaching `z` from `x`. With `reachProb_self` this says that `X` with homs `reachProb k x y` is a
category enriched over `([0, 1], ≤, ·, 1)`, for every channel `k`. -/
theorem reachProb_mul_le (k : X ⟶ X) (x y z : X) :
    reachProb k x y * reachProb k y z ≤ reachProb k x z := by
  rw [reachProb, reachProb, ENNReal.iSup_mul]
  refine iSup_le fun m ↦ ?_
  rw [ENNReal.mul_iSup]
  exact iSup_le fun n ↦ (iterate_mul_le k m n x y z).trans (iterate_apply_le_reachProb k _ x z)

/-! ## Coarse-graining a channel: lumpability -/

variable {X' Y' : DStoch.{u}}

/-- A channel `f : X ⟶ Y` is **lumpable** along maps `τ : X → X'` and `σ : Y → Y'` when two
inputs with the same coarse value give the same coarse output distribution: `τ x = τ x'` implies
`(f x).map σ = (f x').map σ`. For a Markov chain (`Y = X`, `σ = τ`) this is the classical
strong lumpability of the chain. -/
def IsLumpable (f : X ⟶ Y) (τ : X → X') (σ : Y → Y') : Prop :=
  ∀ x x', τ x = τ x' → (f x).map σ = (f x').map σ

/-- **A coarse-grained channel exists exactly when the channel is lumpable.** For a surjective
`τ`, there is a channel `h : X' ⟶ Y'` with `f ≫ σ = τ ≫ h` exactly when `f` is lumpable along `τ`
and `σ`. Then `h(x') = (f x).map σ` for any `x` with `τ x = x'`. -/
theorem exists_coarse_iff_isLumpable (f : X ⟶ Y) {τ : X → X'} (σ : Y → Y')
    (hτ : Function.Surjective τ) :
    (∃ h : X' ⟶ Y', f ≫ ofFun σ = ofFun τ ≫ h) ↔ IsLumpable f τ σ := by
  constructor
  · rintro ⟨h, hf⟩ x x' hxx
    have hx := congrFun hf x
    have hx' := congrFun hf x'
    rw [comp_ofFun_apply, ofFun_comp_apply] at hx hx'
    rw [hx, hx', hxx]
  · intro hl
    refine ⟨fun x' ↦ (f (Function.surjInv hτ x')).map σ, ?_⟩
    ext1 x
    rw [comp_ofFun_apply, ofFun_comp_apply]
    exact hl _ _ (Function.surjInv_eq hτ (τ x)).symm

/-- The coarse-grained channel is unique: `τ` is epic, so it can be cancelled. -/
theorem coarse_unique (f : X ⟶ Y) {τ : X → X'} {σ : Y → Y'} (hτ : Function.Surjective τ)
    {h h' : X' ⟶ Y'} (hh : f ≫ ofFun σ = ofFun τ ≫ h) (hh' : f ≫ ofFun σ = ofFun τ ≫ h') :
    h = h' :=
  have : Epi (ofFun τ) := (epi_ofFun_iff τ).2 hτ
  (cancel_epi (ofFun τ)).1 (hh.symm.trans hh')

end

end DStoch

end LeanInterp
