import LeanInterp.CausalAbstraction.Intervention

/-!
# Hard interventions and intervention algebras (Geiger et al., Section 2.2)

Hard interventions have a simple algebra under composition. Interventions on different variables
commute. A second intervention on the same variable erases the first. Section 2.2 calls any
structure with exactly this algebra an **intervention algebra** (Definition 15). This file sets up
the hard interventions `Φ`, their universal property, and Definitions 15 and 24.

## How we encode the hard interventions `Φ`

Definition 9 defines a hard intervention as a partial setting on a *finite* set of variables. We
call the monoid of these partial settings `HardIntervention Val`. Its product is composition of
hard interventions (`i * j`: first `i`, then `j`).

The paper takes `Φ` to be the set of hard interventions viewed as *functions* from models to
models. The two views agree when every variable has at least two values, because then the map
`hard` from syntax to functions is injective (`hard_injective`). They disagree when a variable has
a single value: fixing that variable then does nothing, so the functional view merges two
different syntactic interventions (`hard_single_eq_one`). Theorem 20 is false for the functional
view in that case, so we use the syntactic `Φ`, which is also what the paper's proof of Theorem 20
uses.

## The universal property

Any monoid elements that satisfy the two laws of Definition 16 receive a unique compatible map
from `Φ` (`HardIntervention.lift`, `HardIntervention.hom_ext`). The map multiplies the atoms of a
finite partial setting in any order; the atoms commute, so the order does not matter. It is built
on Mathlib's `Finset.noncommProd`. Theorems 20 and 21 both follow from this property.

## Main declarations

* `HardIntervention`: the hard interventions `Φ` of Definition 9 with composition.
* `HardIntervention.lift`, `HardIntervention.lift_atom`, `HardIntervention.hom_ext`: the
  universal property.
* `IsInterventionAlgebra`: Definition 15.
* `InterventionLE`, `PartialSetting.interventionLE_iff`: Definition 24.
* `PartialSetting.overwrite_single`: Remark 23, mutations of assignments.
* `soft_injective`, `hard_injective`, `hard_single_eq_one`: syntax versus functions.
-/

namespace CausalAbstraction

universe u v w

variable {V : Type u} {Val : V → Type v}

/-! ## Finite hard interventions -/

namespace PartialSetting

/-- The support of a product lies in the union of the supports. -/
theorem support_mul_subset (i j : PartialSetting Val) :
    (i * j).support ⊆ i.support ∪ j.support := by
  intro X hX
  simp only [mem_support, PartialSetting.mul_apply, Set.mem_union] at hX ⊢
  cases hj : j X <;> cases hi : i X <;> simp_all

/-- The unit partial setting has empty support. -/
theorem support_one : (1 : PartialSetting Val).support = ∅ := by
  ext X; simp [mem_support, one_apply]

/-- A single assignment has a one-variable support. -/
theorem support_single [DecidableEq V] (X : V) (x : Val X) : (single X x).support = {X} := by
  ext Y
  by_cases h : Y = X
  · subst h; simp [mem_support]
  · simp [mem_support, h]

/-- The submonoid of partial settings with finite support. -/
def finiteSupport : Submonoid (PartialSetting Val) where
  carrier := {i | i.support.Finite}
  one_mem' := by simp [support_one]
  mul_mem' {i j} hi hj := (hi.union hj).subset (support_mul_subset i j)

/-- **Remark 23.** A hard intervention acts on total settings ("assignments") by overwriting.
An atomic one is exactly the mutation `g[x ↦ d]` of an assignment. -/
theorem overwrite_single [DecidableEq V] (X : V) (x : Val X) (v : TotalSetting Val) :
    (single X x).overwrite v = Function.update v X x := by
  funext Y
  by_cases h : Y = X
  · subst h; simp [overwrite]
  · simp [overwrite, h]

/-- Two atomic interventions on the same variable, stated for a variable given up to equality. -/
theorem single_mul_single_of_eq [DecidableEq V] {X Y : V} (h : X = Y) (x : Val X) (y : Val Y) :
    single X x * single Y y = single Y y := by
  subst h; exact single_mul_single_same X x y

/-- Remove the variable `X` from a partial setting. -/
def erase [DecidableEq V] (X : V) (i : PartialSetting Val) : PartialSetting Val :=
  fun Y ↦ if Y = X then none else i Y

/-- A partial setting is its value at `X` put back on top of the setting with `X` erased. -/
theorem erase_mul_single [DecidableEq V] {i : PartialSetting Val} {X : V} {x : Val X}
    (h : i X = some x) : erase X i * single X x = i := by
  funext Y
  by_cases hY : Y = X
  · subst hY; simp [PartialSetting.mul_apply, h]
  · simp [PartialSetting.mul_apply, erase, hY]

end PartialSetting

open PartialSetting

variable (Val) in
/-- The **hard interventions** `Φ` of Definition 9: partial settings that fix finitely many
variables. The product `i * j` is composition, first `i` then `j`. -/
abbrev HardIntervention := ↥(finiteSupport (Val := Val))

namespace HardIntervention

variable [DecidableEq V]

/-- The atomic hard intervention that fixes `X` to `x`, as an element of `Φ`. -/
def atom (X : V) (x : Val X) : HardIntervention Val :=
  ⟨single X x, by simp [finiteSupport, support_single]⟩

/-- Every finite partial setting is a composition of atomic hard interventions. -/
theorem mem_closure_atoms (i : PartialSetting Val) (hi : i.support.Finite) :
    i ∈ Submonoid.closure (Set.range fun p : Σ X, Val X ↦ single p.1 p.2) := by
  suffices key : ∀ S : Finset V, ∀ i : PartialSetting Val, (∀ Y, i Y ≠ none → Y ∈ S) →
      i ∈ Submonoid.closure (Set.range fun p : Σ X, Val X ↦ single p.1 p.2) from
    key hi.toFinset i (fun Y hY ↦ by simpa [mem_support] using hY)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro i hi
    have : i = 1 := by
      funext Y; by_contra h; exact Finset.notMem_empty Y (hi Y h)
    rw [this]; exact Submonoid.one_mem _
  | insert X S _ ih =>
    intro i hi
    have hsub : ∀ Y, erase X i Y ≠ none → Y ∈ S := by
      intro Y hY
      by_cases hYX : Y = X
      · simp [erase, hYX] at hY
      · simp only [erase, hYX, ite_false] at hY
        exact (Finset.mem_insert.1 (hi Y hY)).resolve_left hYX
    cases hX : i X with
    | none =>
      have : erase X i = i := by
        funext Y; by_cases hYX : Y = X
        · subst hYX; simp [erase, hX]
        · simp [erase, hYX]
      rw [← this]; exact ih _ hsub
    | some x =>
      rw [← erase_mul_single hX]
      exact Submonoid.mul_mem _ (ih _ hsub) (Submonoid.subset_closure ⟨⟨X, x⟩, rfl⟩)

/-- Products of single assignments have finite support. -/
theorem closure_atoms_le : Submonoid.closure (Set.range fun p : Σ X, Val X ↦ single p.1 p.2) ≤
    finiteSupport := by
  rw [Submonoid.closure_le]
  rintro _ ⟨⟨X, x⟩, rfl⟩
  simp [finiteSupport, support_single]

/-- Two monoid maps out of `Φ` that agree on the atomic interventions are equal. -/
theorem hom_ext {M : Type w} [Monoid M] {f g : HardIntervention Val →* M}
    (h : ∀ X x, f (atom X x) = g (atom X x)) : f = g := by
  ext ⟨i, hi⟩
  have hc := mem_closure_atoms i hi
  induction hc using Submonoid.closure_induction with
  | mem j hj =>
    obtain ⟨⟨X, x⟩, rfl⟩ := hj
    exact h X x
  | one => exact (f.map_one.trans g.map_one.symm)
  | mul j k hj hk ihj ihk =>
    have hj' := closure_atoms_le hj
    have hk' := closure_atoms_le hk
    have := f.map_mul ⟨j, hj'⟩ ⟨k, hk'⟩
    have := g.map_mul ⟨j, hj'⟩ ⟨k, hk'⟩
    simp_all [Submonoid.mk_mul_mk]

/-- The closure of the atoms of `Φ` is all of `Φ`. -/
theorem closure_atoms_eq_top :
    Submonoid.closure (Set.range fun p : Σ X, Val X ↦ atom p.1 p.2) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨i, hi⟩ -
  have hc := mem_closure_atoms i hi
  induction hc using Submonoid.closure_induction with
  | mem j hj =>
    obtain ⟨⟨X, x⟩, rfl⟩ := hj
    exact Submonoid.subset_closure ⟨⟨X, x⟩, rfl⟩
  | one => exact Submonoid.one_mem _
  | mul j k hj hk ihj ihk =>
    exact Submonoid.mul_mem _ (ihj (closure_atoms_le hj))
      (ihk (closure_atoms_le hk))

/-! ### The universal property of `Φ` -/

section Lift

variable {M : Type w} [Monoid M] (g : ∀ X, Val X → M)

/-- The monoid element contributed by variable `X` of the partial setting `i`. -/
def atomValue (i : PartialSetting Val) (X : V) : M := (i X).elim 1 (g X)

variable {g}

omit [DecidableEq V] in
/-- The images of the assignments of a partial setting commute pairwise, since they sit on distinct
variables. -/
theorem atomValue_comm (hcomm : ∀ X Y, X ≠ Y → ∀ x y, Commute (g X x) (g Y y))
    (i : PartialSetting Val) (S : Set V) :
    S.Pairwise (Function.onFun Commute (atomValue g i)) := by
  intro X _ Y _ hXY
  simp only [Function.onFun, atomValue]
  cases i X <;> cases i Y <;> simp [hcomm X Y hXY]

omit [DecidableEq V] in
/-- Changing a finset to an equal one does not change the product. -/
theorem noncommProd_eq_of_eq {s t : Finset V} (h : s = t) (f : V → M) (hs ht) :
    s.noncommProd f hs = t.noncommProd f ht := by
  subst h; rfl

variable (g) in
open Classical in
/-- Multiply the atoms of a finite partial setting in any order. The order does not matter
because atoms on different variables commute. -/
noncomputable def liftFun (hcomm : ∀ X Y, X ≠ Y → ∀ x y, Commute (g X x) (g Y y))
    (i : PartialSetting Val) : M :=
  if h : i.support.Finite then
    h.toFinset.noncommProd (atomValue g i) (by
      simpa using atomValue_comm hcomm i (h.toFinset : Set V))
  else 1

variable (hcomm : ∀ X Y, X ≠ Y → ∀ x y, Commute (g X x) (g Y y))
  (hann : ∀ X x y, g X x * g X y = g X y)

omit [DecidableEq V] in
include hcomm in
/-- The lift sends the unit to the unit. -/
theorem liftFun_one : liftFun g hcomm 1 = 1 := by
  have h : (1 : PartialSetting Val).support.Finite := by simp [support_one]
  rw [liftFun, dite_eq_left_of_eq_true (eq_true h)]
  have : h.toFinset = ∅ := by simp [support_one]
  rw [noncommProd_eq_of_eq this _ _ (by simp)]
  rfl

include hann in
/-- Composing with one more atom multiplies by that atom. -/
theorem liftFun_mul_single {i : PartialSetting Val} (hi : i.support.Finite) (X : V) (x : Val X) :
    liftFun g hcomm (i * single X x) = liftFun g hcomm i * g X x := by
  have hfin : (i * single X x).support.Finite :=
    (hi.union (by simp [support_single])).subset (support_mul_subset _ _)
  have hsupp : hfin.toFinset = insert X hi.toFinset := by
    ext Y
    by_cases hY : Y = X
    · subst hY; simp [mem_support, PartialSetting.mul_apply]
    · simp [mem_support, PartialSetting.mul_apply, hY]
  have hnew : atomValue g (i * single X x) X = g X x := by
    simp [atomValue, PartialSetting.mul_apply]
  have hold : ∀ Y, Y ≠ X → atomValue g (i * single X x) Y = atomValue g i Y := by
    intro Y hY
    simp [atomValue, PartialSetting.mul_apply, hY]
  rw [liftFun, dite_eq_left_of_eq_true (eq_true hfin), liftFun,
    dite_eq_left_of_eq_true (eq_true hi)]
  rw [noncommProd_eq_of_eq hsupp _ _ (by simpa using atomValue_comm hcomm _ _)]
  by_cases hX : X ∈ hi.toFinset
  · -- `X` was already fixed: the new atom erases the old one.
    obtain ⟨b, hb⟩ : ∃ b, i X = some b := by
      simpa [mem_support, Option.ne_none_iff_exists'] using hX
    rw [noncommProd_eq_of_eq (Finset.insert_eq_of_mem hX) _ _
      (by simpa using atomValue_comm hcomm _ _)]
    rw [← Finset.noncommProd_erase_mul _ hX (atomValue g (i * single X x)),
      ← Finset.noncommProd_erase_mul _ hX (atomValue g i), hnew, mul_assoc,
      show atomValue g i X = g X b by simp [atomValue, hb], hann]
    congr 1
    exact Finset.noncommProd_congr rfl (fun Y hY ↦ hold Y (Finset.mem_erase.1 hY).1) _
  · -- `X` is new: the product gains one factor at the end.
    rw [Finset.noncommProd_insert_of_notMem' _ _ _ _ hX, hnew]
    congr 1
    exact Finset.noncommProd_congr rfl (fun Y hY ↦ hold Y (fun h ↦ hX (h ▸ hY))) _

omit [DecidableEq V] in
include hann in
/-- The lift preserves products of finitely supported partial settings. -/
theorem liftFun_mul {i j : PartialSetting Val} (hi : i.support.Finite) (hj : j.support.Finite) :
    liftFun g hcomm (i * j) = liftFun g hcomm i * liftFun g hcomm j := by
  classical
  have hc := mem_closure_atoms j hj
  induction hc using Submonoid.closure_induction generalizing i with
  | mem k hk =>
    obtain ⟨⟨X, x⟩, rfl⟩ := hk
    change liftFun g hcomm (i * single X x) = liftFun g hcomm i * liftFun g hcomm (single X x)
    rw [liftFun_mul_single hcomm hann hi, ← one_mul (single X x),
      liftFun_mul_single hcomm hann (by simp [support_one]), liftFun_one hcomm, one_mul]
  | one => rw [mul_one, liftFun_one hcomm, mul_one]
  | mul k l hk hl ihk ihl =>
    have hk' : k.support.Finite := closure_atoms_le hk
    have hl' : l.support.Finite := closure_atoms_le hl
    have hik : (i * k).support.Finite := finiteSupport.mul_mem hi hk'
    rw [← mul_assoc, ihl hik hl', ihk hi hk', ihl hk' hl', mul_assoc]

/-- **The universal property of hard interventions.** Suppose monoid elements `g X x` satisfy the
two laws of Definition 16: elements for different variables commute, and `g X x * g X y = g X y`.
Then there is a monoid map from `Φ` that sends each atomic intervention `X := x` to `g X x`. -/
noncomputable def lift : HardIntervention Val →* M where
  toFun i := liftFun g hcomm i.val
  map_one' := liftFun_one hcomm
  map_mul' i j := liftFun_mul hcomm hann i.property j.property

/-- The lift sends each atomic hard intervention to its prescribed image. -/
theorem lift_atom (X : V) (x : Val X) : lift hcomm hann (atom X x) = g X x := by
  change liftFun g hcomm (single X x) = g X x
  rw [← one_mul (single X x), liftFun_mul_single hcomm hann (by simp [support_one]),
    liftFun_one hcomm, one_mul]

end Lift

end HardIntervention

/-! ## Intervention algebras (Definition 15) -/

/-- **Definition 15.** A set `Λ` with a binary operation is an **intervention algebra** when it is
isomorphic to the hard interventions `Φ` of some signature, with composition as the operation. -/
def IsInterventionAlgebra (Λ : Type u) [Mul Λ] : Prop :=
  ∃ (V : Type u) (Val : V → Type u), Nonempty (HardIntervention Val ≃* Λ)

/-- **Definition 24.** The order on an intervention algebra: `a ≤ b` when doing `b` and then `a`
is the same as doing `b` alone. For hard interventions this says that `b` already contains `a`. -/
def InterventionLE {Λ : Type*} [Mul Λ] (a b : Λ) : Prop := b * a = b

/-- **Definition 24 for hard interventions.** `i ≤ j` exactly when `j` fixes every variable that `i`
fixes, to the same value (the order of Rubenstein et al.: `i ⊆ j`). -/
theorem PartialSetting.interventionLE_iff (i j : PartialSetting Val) :
    InterventionLE i j ↔ ∀ X x, i X = some x → j X = some x := by
  constructor
  · intro h X x hX
    have := congrFun h X
    simp only [PartialSetting.mul_apply, hX, Option.some_or] at this
    exact this.symm
  · intro h
    funext X
    simp only [PartialSetting.mul_apply]
    cases hX : i X with
    | none => rfl
    | some x => simp [h X x hX]

/-! ## Syntax versus functions -/

/-- A soft intervention gives `X` its new mechanism if it targets `X`, and the old one otherwise. -/
theorem soft_apply (I : SoftSyntax Val) (F : Mechanisms Val) (X : V) :
    (soft I).apply F X = (I X).getD (F X) := rfl

/-- If every variable has two values, then for any mechanism `f` of `X` some family of mechanisms
gives `X` a different mechanism. -/
theorem exists_mechanisms_ne [∀ X, Nontrivial (Val X)] (X : V) (f : TotalSetting Val → Val X) :
    ∃ F : Mechanisms Val, F X ≠ f := by
  classical
  obtain ⟨g, hg⟩ := exists_ne f
  exact ⟨fun Y ↦ if h : Y = X then h ▸ g else fun _ ↦ Classical.arbitrary _, by simpa using hg⟩

/-- Soft interventions are determined by their effect, provided every variable has at least two
values: different syntax gives different functions on mechanisms. -/
theorem soft_injective [∀ X, Nontrivial (Val X)] :
    Function.Injective (soft : SoftSyntax Val → Interventional Val) := by
  intro I J h
  funext X
  -- the two interventions agree on the mechanism of `X`, whatever the old mechanisms are
  have key : ∀ F : Mechanisms Val, (I X).getD (F X) = (J X).getD (F X) := fun F ↦ by
    rw [← soft_apply, ← soft_apply, h]
  cases hI : I X <;> cases hJ : J X
  · rfl
  · obtain ⟨F, hF⟩ := exists_mechanisms_ne X ‹_›
    have hF' := key F
    simp only [hI, hJ, Option.getD_none, Option.getD_some] at hF'
    exact absurd hF' hF
  · obtain ⟨F, hF⟩ := exists_mechanisms_ne X ‹_›
    have hF' := key F
    simp only [hI, hJ, Option.getD_none, Option.getD_some] at hF'
    exact absurd hF'.symm hF
  · have hF' := key fun _ _ ↦ Classical.arbitrary _
    simp only [hI, hJ, Option.getD_some] at hF'
    rw [hF']

/-- When every variable has at least two values, hard interventions are determined by their
effect on models. Then the syntactic `Φ` used here is isomorphic to the paper's functional `Φ`. -/
theorem hard_injective [∀ X, Nontrivial (Val X)] :
    Function.Injective (hard : PartialSetting Val → Interventional Val) := by
  intro i j h
  rw [hard_eq_soft, hard_eq_soft] at h
  have hsyntax := soft_injective h
  funext X
  -- a value is determined by the constant mechanism it gives
  have hconst : Function.Injective (fun (x : Val X) (_ : TotalSetting Val) ↦ x) :=
    fun a b hab ↦ congrFun hab fun _ ↦ Classical.arbitrary _
  exact Option.map_injective hconst (congrFun hsyntax X)

/-- When a variable has only one value, fixing it changes nothing. So the functional view of hard
interventions identifies the atomic intervention `X := x` with doing nothing. This is why we take
`Φ` to be the syntactic hard interventions. -/
theorem hard_single_eq_one [DecidableEq V] (X : V) [Subsingleton (Val X)] (x : Val X) :
    hard (single X x) = 1 := by
  ext F Y v
  by_cases h : Y = X
  · subst h; simp only [hard, single_same, Option.elim_some, Interventional.one_apply]
    exact Subsingleton.elim _ _
  · simp [hard, h]

end CausalAbstraction
