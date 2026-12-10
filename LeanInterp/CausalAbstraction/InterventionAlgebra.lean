import LeanInterp.CausalAbstraction.Intervention

/-!
# Intervention algebras (Geiger et al., Section 2.2)

Hard interventions have a simple algebra under composition. Interventions on different variables
commute. A second intervention on the same variable erases the first. Section 2.2 calls any
structure with exactly this algebra an **intervention algebra** (Definition 15) and shows that
the two laws characterize it (Theorem 20). It then shows that atomic soft interventions also
generate an intervention algebra (Theorem 21).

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

## The proof of Theorem 20

The paper proves Lemma 19 with a normal form `Sort(Collapse(α))`. We use an equivalent normal
form that needs no ordering of the variables: the partial setting that a word of atomic
interventions produces. Two words are equivalent exactly when they produce the same partial
setting (`interventionCon_iff`). The inverse map rebuilds a word from a partial setting by
multiplying its atoms in any order; the atoms commute in the quotient, so the order does not
matter (`HardIntervention.lift`, built on Mathlib's `Finset.noncommProd`).

## Main declarations

* `HardIntervention`: the hard interventions `Φ` of Definition 9 with composition.
* `IsInterventionAlgebra`: Definition 15.
* `HardIntervention.lift`: the universal property. Any monoid elements that satisfy the two laws
  of Definition 16 receive a unique compatible map from `Φ`.
* `interchangeRel`, `interventionCon`, `InterventionWords`: Definition 17.
* `interventionCon_iff`: Lemma 19.
* `isInterventionAlgebra_words`: Theorem 20.
* `isInterventionAlgebra_soft`: Theorem 21.
* `InterventionLE`, `PartialSetting.interventionLE_iff`: Definition 24.
* `PartialSetting.overwrite_single`: Remark 23, mutations of assignments.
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

include hcomm in
/-- The lift sends the unit to the unit. -/
theorem liftFun_one : liftFun g hcomm 1 = 1 := by
  have h : (1 : PartialSetting Val).support.Finite := by simp [support_one]
  rw [liftFun, dite_eq_left_of_eq_true (eq_true h)]
  have : h.toFinset = ∅ := by simp [support_one]
  rw [noncommProd_eq_of_eq this _ _ (by simpa using atomValue_comm hcomm _ _)]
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
  rw [liftFun, dite_eq_left_of_eq_true (eq_true hfin), liftFun, dite_eq_left_of_eq_true (eq_true hi)]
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

include hann in
/-- The lift preserves products of finitely supported partial settings. -/
theorem liftFun_mul {i j : PartialSetting Val} (hi : i.support.Finite) (hj : j.support.Finite) :
    liftFun g hcomm (i * j) = liftFun g hcomm i * liftFun g hcomm j := by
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

/-- Soft interventions are determined by their effect, provided every variable has at least two
values: different syntax gives different functions on mechanisms. -/
theorem soft_injective [∀ X, Nontrivial (Val X)] :
    Function.Injective (soft : SoftSyntax Val → Interventional Val) := by
  intro I J h
  have key : ∀ F, (soft I).apply F = (soft J).apply F := fun F ↦ by rw [h]
  funext X
  have hne : ∀ f : TotalSetting Val → Val X, ∃ F : Mechanisms Val, F X ≠ f := by
    intro f
    obtain ⟨g, hg⟩ := exists_ne f
    classical
    exact ⟨fun Y ↦ if h : Y = X then h ▸ g else fun _ ↦ Classical.arbitrary _, by simpa using hg⟩
  cases hI : I X with
  | none =>
    cases hJ : J X with
    | none => rfl
    | some g =>
      obtain ⟨F, hF⟩ := hne g
      have := congrFun (key F) X
      simp [soft, hI, hJ] at this
      exact absurd this hF
  | some f =>
    cases hJ : J X with
    | none =>
      obtain ⟨F, hF⟩ := hne f
      have := congrFun (key F) X
      simp [soft, hI, hJ] at this
      exact absurd this.symm hF
    | some g =>
      have := congrFun (key (fun _ _ ↦ Classical.arbitrary _)) X
      simp [soft, hI, hJ] at this
      rw [this]

/-- When every variable has at least two values, hard interventions are determined by their
effect on models. Then the syntactic `Φ` used here is isomorphic to the paper's functional `Φ`. -/
theorem hard_injective [∀ X, Nontrivial (Val X)] :
    Function.Injective (hard : PartialSetting Val → Interventional Val) := by
  intro i j h
  rw [hard_eq_soft, hard_eq_soft] at h
  have h' := soft_injective h
  funext X
  have hX := congrFun h' X
  have hconst : Function.Injective (fun (x : Val X) (_ : TotalSetting Val) ↦ x) := by
    intro a b hab
    exact congrFun hab (fun _ ↦ Classical.arbitrary _)
  cases hi : i X <;> cases hj : j X <;> simp_all [Option.map]
  exact hconst hX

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

/-! ## Words of interventions modulo the two laws (Definitions 17 and 18, Lemma 19) -/

section Words

variable {A : Type u} (s : Setoid A)

/-- The two generating equations of Definition 17, Eq. (1), on words over `A`:
`x · y ≈ y · x` when `x` and `y` are not equivalent (they target different variables), and
`y · x ≈ x` when they are equivalent (the later one erases the earlier one). -/
def interchangeRel (α β : FreeMonoid A) : Prop :=
  (∃ x y, ¬ s x y ∧ α = .of x * .of y ∧ β = .of y * .of x) ∨
    (∃ x y, s x y ∧ α = .of y * .of x ∧ β = .of x)

/-- **Definition 17.** The relation `≈`: the smallest congruence on words that contains the two
equations of Eq. (1). -/
def interventionCon : Con (FreeMonoid A) := conGen (interchangeRel s)

/-- The words over `A` modulo `≈`, with concatenation (the algebra `(A*/≈, ⊙)` of Theorem 20). -/
abbrev InterventionWords := (interventionCon s).Quotient

/-- The signature of Theorem 20: one variable per equivalence class of `A`. -/
abbrev WordVar := Quotient s

/-- The values of the variable `c` are the members of the class `c`. -/
abbrev WordVal (c : WordVar s) : Type u := {a : A // Quotient.mk s a = c}

open Classical in
/-- Read a single letter `a` as the atomic hard intervention that sets its class to `a`. -/
noncomputable def letterToHard (a : A) : HardIntervention (WordVal s) :=
  HardIntervention.atom (Quotient.mk s a) ⟨a, rfl⟩

open Classical in
/-- Read a word as the composition of its letters' hard interventions. -/
noncomputable def wordToHard : FreeMonoid A →* HardIntervention (WordVal s) :=
  FreeMonoid.lift (letterToHard s)

/-- Lemma 19, one direction: words related by the interchange relation produce the same partial
setting. -/
theorem interchangeRel_le_ker :
    interchangeRel s ≤ ⇑(Con.ker (wordToHard s)) := by
  classical
  rintro α β (⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩)
  · rw [Con.ker_rel]
    simp only [map_mul, wordToHard, FreeMonoid.lift_eval_of, letterToHard]
    apply Subtype.ext
    simp only [HardIntervention.atom, Submonoid.mk_mul_mk]
    convert PartialSetting.single_mul_comm (Val := WordVal s) _ _ _
    exact fun h ↦ hxy (Quotient.exact h)
  · rw [Con.ker_rel]
    simp only [map_mul, wordToHard, FreeMonoid.lift_eval_of, letterToHard]
    apply Subtype.ext
    simp only [HardIntervention.atom, Submonoid.mk_mul_mk]
    convert PartialSetting.single_mul_single_of_eq (Val := WordVal s) _ _ _
    exact Quotient.sound (Setoid.symm hxy)

/-- The map from words modulo `≈` to hard interventions. -/
noncomputable def wordsToHard : InterventionWords s →* HardIntervention (WordVal s) :=
  (interventionCon s).lift (wordToHard s) (by
    rw [interventionCon, Con.conGen_le]; exact interchangeRel_le_ker s)

/-- Definition 17: in the quotient, letters on distinct variables commute. -/
theorem words_comm {x y : A} (h : ¬ s x y) :
    ((FreeMonoid.of x * FreeMonoid.of y : FreeMonoid A) : InterventionWords s) =
      ((FreeMonoid.of y * FreeMonoid.of x : FreeMonoid A) : InterventionWords s) :=
  (Con.eq _).2 (ConGen.Rel.of _ _ (Or.inl ⟨x, y, h, rfl, rfl⟩))

/-- Definition 17: in the quotient, a later letter on the same variable annihilates an earlier one. -/
theorem words_annihilate {x y : A} (h : s x y) :
    ((FreeMonoid.of y * FreeMonoid.of x : FreeMonoid A) : InterventionWords s) =
      ((FreeMonoid.of x : FreeMonoid A) : InterventionWords s) :=
  (Con.eq _).2 (ConGen.Rel.of _ _ (Or.inr ⟨x, y, h, rfl, rfl⟩))

open Classical in
/-- The map back from hard interventions to words modulo `≈`. It sends the atomic intervention
`c := a` to the one-letter word `a`. It exists by the universal property of `Φ`, because one-letter
words already satisfy the two laws modulo `≈`. -/
noncomputable def hardToWords : HardIntervention (WordVal s) →* InterventionWords s :=
  HardIntervention.lift (g := fun _ a ↦ ((FreeMonoid.of a.val : FreeMonoid A) : InterventionWords s))
    (by
      rintro c d hcd ⟨a, rfl⟩ ⟨b, rfl⟩
      exact words_comm s fun h ↦ hcd (Quotient.sound h))
    (by
      rintro c ⟨a, rfl⟩ ⟨b, hb⟩
      have : s b a := Quotient.exact hb
      rw [← Con.coe_mul]
      exact words_annihilate s this)

/-- Theorem 20: reading a word as a hard intervention and back gives the word. -/
theorem hardToWords_wordsToHard (w : InterventionWords s) :
    hardToWords s (wordsToHard s w) = w := by
  classical
  induction w using Con.induction_on with
  | H w =>
    induction w using FreeMonoid.inductionOn with
    | one => simp
    | of x =>
      change hardToWords s (letterToHard s x) = _
      simp only [letterToHard, hardToWords]
      rw [HardIntervention.lift_atom]
    | mul x y hx hy =>
      rw [Con.coe_mul, map_mul, map_mul, hx, hy]

/-- Theorem 20: writing a hard intervention as a word and reading it back gives the hard
intervention. -/
theorem wordsToHard_hardToWords (i : HardIntervention (WordVal s)) :
    wordsToHard s (hardToWords s i) = i := by
  classical
  have : (wordsToHard s).comp (hardToWords s) = MonoidHom.id _ := by
    apply HardIntervention.hom_ext
    rintro c ⟨a, rfl⟩
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hardToWords]
    rw [HardIntervention.lift_atom]
    simp only [wordsToHard, Con.lift_coe, wordToHard, FreeMonoid.lift_eval_of, letterToHard]
  exact DFunLike.congr_fun this i

/-- **Lemma 19.** Two words are equivalent under `≈` exactly when they have the same normal form.
Our normal form is the partial setting that the word produces: for each variable, the value that
the last letter on that variable assigns. This carries the same information as the paper's
`Sort(Collapse(α))`, and it needs no choice of ordering of the variables. -/
theorem interventionCon_iff (α β : FreeMonoid A) :
    interventionCon s α β ↔ wordToHard s α = wordToHard s β := by
  constructor
  · intro h
    have hle : interventionCon s ≤ Con.ker (wordToHard s) := by
      rw [interventionCon, Con.conGen_le]; exact interchangeRel_le_ker s
    exact hle h
  · intro h
    rw [← Con.eq]
    have := congrArg (hardToWords s) h
    rwa [show wordToHard s α = wordsToHard s α from rfl,
      show wordToHard s β = wordsToHard s β from rfl,
      hardToWords_wordsToHard, hardToWords_wordsToHard] at this

/-- The isomorphism of Theorem 20 between words modulo `≈` and hard interventions. -/
noncomputable def wordsEquivHard : InterventionWords s ≃* HardIntervention (WordVal s) where
  toFun := wordsToHard s
  invFun := hardToWords s
  left_inv := hardToWords_wordsToHard s
  right_inv := wordsToHard_hardToWords s
  map_mul' := map_mul _

/-- **Theorem 20.** Words over any set `A` with an equivalence relation, taken modulo the two laws
of hard interventions, form an intervention algebra. The signature has one variable per class and
the members of a class as its values. -/
theorem isInterventionAlgebra_words : IsInterventionAlgebra (InterventionWords s) :=
  ⟨WordVar s, WordVal s, ⟨(wordsEquivHard s).symm⟩⟩

end Words

/-! ## Atomic soft interventions generate an intervention algebra (Theorem 21) -/

section Soft

variable {V : Type u} {Val : V → Type u}

/-- The variables targeted by some atomic soft intervention in `Ψ₀`. -/
abbrev SoftVar (Ψ₀ : Set (Σ X, TotalSetting Val → Val X)) := {X : V // ∃ f, ⟨X, f⟩ ∈ Ψ₀}

/-- The new mechanisms that `Ψ₀` offers for the variable `X`: these are the values of `X` in the
signature `Σ*` of Theorem 21. -/
abbrev SoftVal (Ψ₀ : Set (Σ X, TotalSetting Val → Val X)) (X : SoftVar Ψ₀) : Type u :=
  {f : TotalSetting Val → Val X.val // ⟨X.val, f⟩ ∈ Ψ₀}

/-- The atomic soft intervention that gives `X` the mechanism `f`. -/
def softAtom [DecidableEq V] (p : Σ X, TotalSetting Val → Val X) : Interventional Val :=
  soft (.single (Val := fun X ↦ TotalSetting Val → Val X) p.1 p.2)

/-- Atomic soft interventions on distinct variables commute. -/
theorem softAtom_comm [DecidableEq V] {X Y : V} (h : X ≠ Y) (f : TotalSetting Val → Val X)
    (g : TotalSetting Val → Val Y) : Commute (softAtom ⟨X, f⟩) (softAtom ⟨Y, g⟩) :=
  soft_single_comm h f g

/-- An atomic soft intervention annihilates an earlier one on the same variable. -/
theorem softAtom_annihilate [DecidableEq V] (X : V) (f g : TotalSetting Val → Val X) :
    softAtom ⟨X, f⟩ * softAtom ⟨X, g⟩ = softAtom ⟨X, g⟩ :=
  soft_single_annihilate X f g

open Classical in
/-- Read a hard intervention on `Σ*` as the composition of the soft interventions it names. -/
noncomputable def softRealize (Ψ₀ : Set (Σ X, TotalSetting Val → Val X)) :
    HardIntervention (SoftVal Ψ₀) →* Interventional Val :=
  HardIntervention.lift (g := fun X f ↦ softAtom ⟨X.val, f.val⟩)
    (fun _ _ hXY f g ↦ softAtom_comm (fun h ↦ hXY (Subtype.ext h)) f.val g.val)
    (fun X f g ↦ softAtom_annihilate X.val f.val g.val)

open Classical in
/-- Embed the syntax of a hard intervention on `Σ*` into soft-intervention syntax on `Σ`. -/
noncomputable def softEmbedFun (Ψ₀ : Set (Σ X, TotalSetting Val → Val X))
    (i : PartialSetting (SoftVal Ψ₀)) : SoftSyntax Val :=
  fun X ↦ if h : ∃ f, ⟨X, f⟩ ∈ Ψ₀ then (i ⟨X, h⟩).map Subtype.val else none

/-- On a variable that has atoms, the embedding reads the chosen atom's function. -/
theorem softEmbedFun_of_mem {Ψ₀ : Set (Σ X, TotalSetting Val → Val X)}
    (i : PartialSetting (SoftVal Ψ₀)) {X : V} (h : ∃ f, ⟨X, f⟩ ∈ Ψ₀) :
    softEmbedFun Ψ₀ i X = (i ⟨X, h⟩).map Subtype.val := by
  simp [softEmbedFun, h]

/-- On a variable without atoms, the embedding fixes nothing. -/
theorem softEmbedFun_of_not_mem {Ψ₀ : Set (Σ X, TotalSetting Val → Val X)}
    (i : PartialSetting (SoftVal Ψ₀)) {X : V} (h : ¬ ∃ f, ⟨X, f⟩ ∈ Ψ₀) :
    softEmbedFun Ψ₀ i X = none := by
  simp [softEmbedFun, h]

/-- The embedding into soft-intervention syntax preserves products. -/
theorem softEmbedFun_mul (Ψ₀ : Set (Σ X, TotalSetting Val → Val X))
    (i j : PartialSetting (SoftVal Ψ₀)) :
    softEmbedFun Ψ₀ (i * j) = softEmbedFun Ψ₀ i * softEmbedFun Ψ₀ j := by
  funext X
  rw [PartialSetting.mul_apply]
  by_cases h : ∃ f, ⟨X, f⟩ ∈ Ψ₀
  · rw [softEmbedFun_of_mem _ h, softEmbedFun_of_mem _ h, softEmbedFun_of_mem _ h,
      PartialSetting.mul_apply]
    cases j ⟨X, h⟩ <;> cases i ⟨X, h⟩ <;> rfl
  · rw [softEmbedFun_of_not_mem _ h, softEmbedFun_of_not_mem _ h, softEmbedFun_of_not_mem _ h]
    rfl

/-- The embedding into soft-intervention syntax is injective. -/
theorem softEmbedFun_injective (Ψ₀ : Set (Σ X, TotalSetting Val → Val X)) :
    Function.Injective (softEmbedFun Ψ₀) := by
  intro i j h
  funext ⟨X, hX⟩
  have := congrFun h X
  rw [softEmbedFun_of_mem _ hX, softEmbedFun_of_mem _ hX] at this
  exact Option.map_injective Subtype.val_injective this

/-- The soft intervention named by a hard intervention on `Σ*`, written directly. -/
noncomputable def softDirect (Ψ₀ : Set (Σ X, TotalSetting Val → Val X)) :
    HardIntervention (SoftVal Ψ₀) →* Interventional Val where
  toFun i := soft (softEmbedFun Ψ₀ i.val)
  map_one' := by
    ext F X v
    change (softEmbedFun Ψ₀ 1 X).getD (F X) v = F X v
    by_cases h : ∃ f, ⟨X, f⟩ ∈ Ψ₀
    · rw [softEmbedFun_of_mem _ h]; rfl
    · rw [softEmbedFun_of_not_mem _ h]; rfl
  map_mul' i j := by
    change soft (softEmbedFun Ψ₀ (i.val * j.val)) = _
    rw [softEmbedFun_mul, ← soft_mul]

/-- The realization of atomic soft interventions equals the direct soft intervention. -/
theorem softRealize_eq (Ψ₀ : Set (Σ X, TotalSetting Val → Val X)) :
    softRealize Ψ₀ = softDirect Ψ₀ := by
  classical
  apply HardIntervention.hom_ext
  rintro ⟨X, hX⟩ ⟨f, hf⟩
  rw [softRealize, HardIntervention.lift_atom]
  change soft _ = soft (softEmbedFun Ψ₀ (PartialSetting.single _ _))
  congr 1
  funext Y
  by_cases hY : Y = X
  · subst hY
    rw [softEmbedFun_of_mem _ hX]
    simp
  · rw [PartialSetting.single_ne _ hY]
    by_cases h : ∃ f, ⟨Y, f⟩ ∈ Ψ₀
    · rw [softEmbedFun_of_mem _ h,
        PartialSetting.single_ne _ (fun e ↦ hY (congrArg Subtype.val e))]
      rfl
    · rw [softEmbedFun_of_not_mem _ h]

/-- Theorem 21: when every variable has two values, distinct syntax gives distinct soft
interventions. -/
theorem softRealize_injective [∀ X, Nontrivial (Val X)] (Ψ₀ : Set (Σ X, TotalSetting Val → Val X)) :
    Function.Injective (softRealize Ψ₀) := by
  intro i j h
  rw [softRealize_eq] at h
  exact Subtype.ext (softEmbedFun_injective Ψ₀ (soft_injective h))

/-- The closure of the atoms of `Φ` is all of `Φ`. -/
theorem HardIntervention.closure_atoms_eq_top {W : Type u} {ValW : W → Type u} [DecidableEq W] :
    Submonoid.closure (Set.range fun p : Σ X, ValW X ↦ HardIntervention.atom p.1 p.2) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨i, hi⟩ -
  have hc := HardIntervention.mem_closure_atoms i hi
  induction hc using Submonoid.closure_induction with
  | mem j hj =>
    obtain ⟨⟨X, x⟩, rfl⟩ := hj
    exact Submonoid.subset_closure ⟨⟨X, x⟩, rfl⟩
  | one => exact Submonoid.one_mem _
  | mul j k hj hk ihj ihk =>
    exact Submonoid.mul_mem _ (ihj (HardIntervention.closure_atoms_le hj))
      (ihk (HardIntervention.closure_atoms_le hk))

open Classical in
/-- **Theorem 21.** Let `Ψ₀` be a set of atomic soft interventions and let `Ψ` be its closure
under composition. Then `(Ψ, ◦)` is an intervention algebra. The signature `Σ*` has one variable
for each targeted variable, and the new mechanisms offered for it as values.

We make two assumptions explicit.
* The closure includes the empty composition, that is, the identity (`Submonoid.closure`). The
  paper needs this: without it, two soft interventions on one variable already give a
  counterexample.
* Every variable has at least two values (`Nontrivial`). This is a convenience of our proof, which
  keeps every targeted variable in `Σ*`. A soft intervention on a one-valued variable is the
  identity, so the paper's statement should also hold without this assumption by dropping such
  variables from `Σ*`. We have not formalized that version. -/
theorem isInterventionAlgebra_soft [∀ X, Nontrivial (Val X)]
    (Ψ₀ : Set (Σ X, TotalSetting Val → Val X)) :
    IsInterventionAlgebra (Submonoid.closure (softAtom '' Ψ₀)) := by
  refine ⟨SoftVar Ψ₀, SoftVal Ψ₀, ⟨?_⟩⟩
  have hrange : MonoidHom.mrange (softRealize Ψ₀) = Submonoid.closure (softAtom '' Ψ₀) := by
    rw [MonoidHom.mrange_eq_map, ← HardIntervention.closure_atoms_eq_top, MonoidHom.map_mclosure]
    congr 1
    ext I
    constructor
    · rintro ⟨_, ⟨⟨X, f⟩, rfl⟩, rfl⟩
      rw [softRealize, HardIntervention.lift_atom]
      exact ⟨⟨X.val, f.val⟩, f.property, rfl⟩
    · rintro ⟨⟨X, f⟩, hf, rfl⟩
      refine ⟨HardIntervention.atom ⟨X, f, hf⟩ ⟨f, hf⟩, ⟨⟨⟨X, f, hf⟩, ⟨f, hf⟩⟩, rfl⟩, ?_⟩
      rw [softRealize, HardIntervention.lift_atom]
  exact (MulEquiv.ofBijective (softRealize Ψ₀).mrangeRestrict
    ⟨fun i j h ↦ softRealize_injective Ψ₀ (congrArg Subtype.val h),
      MonoidHom.mrangeRestrict_surjective _⟩).trans (MulEquiv.submonoidCongr hrange)

end Soft

end CausalAbstraction
