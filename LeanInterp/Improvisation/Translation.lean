import Mathlib

/-!
# Translation as a Galois connection, and its remainder

This file formalizes result M1 of the improvisation design. A self **translates** a rich set of
signals `Σ` into a coarser set of meanings `N` by a **narrative code** `f : Σ → N`. The idea
comes from Laplanche's theory of translation (our reading, not a theorem of his).

The code gives three monotone maps between subsets: the image `f_!`, the preimage `f^*` and the
"universal image" `f_*` (Mathlib's `Set.kernImage`). They form a chain of adjunctions
`f_! ⊣ f^* ⊣ f_*` (Fong and Spivak, Seven Sketches, Example 1.117).

* The round trip `f^* f_!` is a closure. It **merges**: it adds every signal that the code
  cannot tell apart from one already present.
* The round trip `f^* f_*` is an interior. It **loses**: it drops every signal whose fibre is
  not wholly inside.

The **remainder** of a set `A` is what the closure adds: `f⁻¹(f(A)) \ A`. The remainder is empty
exactly when `A` is a union of fibres. The global remainder is the kernel of `f`, the pairs of
signals that the code merges.

A code `f` **explains** a behavior `g` when `g` factors through `f`, that is when
`ker f ≤ ker g`. The pairs that `f` merges and `g` still separates form the **driving remainder**:
signals the narrative cannot distinguish that still move the behavior.

A **detranslation** passes to a finer code. Finer codes have smaller remainders, and the converse
holds when tested on single signals.

## Main declarations

* `Improvisation.translationClosure`, `Improvisation.translationClosure_apply`: the closure.
* `Improvisation.translationInterior_subset`, `Improvisation.subset_translationInterior_iff`.
* `Improvisation.remainder`, `Improvisation.remainder_eq_empty_iff`.
* `Improvisation.Explains`, `Improvisation.explains_iff_factors`.
* `Improvisation.drivingPairs`, `Improvisation.drivingPairs_eq_empty_iff`.
* `Improvisation.remainder_mono_of_refines`, `Improvisation.refines_iff_remainder_subset`.
* `Improvisation.ker_sediment`, `Improvisation.card_range_sediment_le`: a static stack of codes
  read at one moment is one code.
-/

namespace LeanInterp.Improvisation

open Set

variable {Sig N M : Type*}

/-! ## The adjunctions and the two round trips -/

/-- **Translation as a closure operator** (M1; Seven Sketches, Definition 1.93 and
Example 1.117). The image and preimage of a code form a Galois connection, so their round trip
`A ↦ f⁻¹(f(A))` is a closure operator on subsets of signals. -/
def translationClosure (f : Sig → N) : ClosureOperator (Set Sig) :=
  (Set.image_preimage (f := f)).closureOperator

/-- The closure sends a set of signals to every signal that shares a meaning with one of them. -/
theorem translationClosure_apply (f : Sig → N) (A : Set Sig) :
    translationClosure f A = f ⁻¹' (f '' A) := rfl

/-- **The interior loses.** The other round trip `f⁻¹(f_*(A))` keeps only the signals whose whole
fibre lies in `A`. It is contained in `A`. -/
theorem translationInterior_subset (f : Sig → N) (A : Set Sig) :
    f ⁻¹' kernImage f A ⊆ A :=
  Set.preimage_kernImage.l_u_le A

/-- A set equals its interior exactly when it is a union of fibres. -/
theorem subset_translationInterior_iff (f : Sig → N) (A : Set Sig) :
    A ⊆ f ⁻¹' kernImage f A ↔ ∃ B : Set N, A = f ⁻¹' B := by
  constructor
  · intro h
    exact ⟨kernImage f A, (h.antisymm (translationInterior_subset f A))⟩
  · rintro ⟨B, rfl⟩
    exact Set.preimage_mono (Set.preimage_kernImage.le_u_l B)

/-- **The image has no generative effect** (Seven Sketches, Proposition 1.111). It is a left
adjoint, so it preserves unions: translating two pieces separately and joining the meanings is the
same as translating the joined piece. -/
theorem image_union_eq (f : Sig → N) (A B : Set Sig) : f '' (A ∪ B) = f '' A ∪ f '' B :=
  Set.image_union f A B

/-! ## The remainder -/

/-- **The remainder** of a set of signals under a code (M1): the signals that the closure adds,
`f⁻¹(f(A)) \ A`. These are signals the narrative cannot distinguish from ones in `A`. -/
def remainder (f : Sig → N) (A : Set Sig) : Set Sig := f ⁻¹' (f '' A) \ A

/-- **The remainder is empty exactly on unions of fibres** (M1). A set leaves no remainder exactly
when the code can describe it, that is when it is the preimage of a set of meanings. -/
theorem remainder_eq_empty_iff (f : Sig → N) (A : Set Sig) :
    remainder f A = ∅ ↔ ∃ B : Set N, A = f ⁻¹' B := by
  rw [remainder, sdiff_eq_empty]
  constructor
  · intro h
    exact ⟨f '' A, (h.antisymm (subset_preimage_image f A)).symm⟩
  · rintro ⟨B, rfl⟩
    exact preimage_mono (image_preimage_subset f B)

/-- A signal lies in the remainder of a single signal `a` exactly when it differs from `a` and
the code merges the two. So the singleton remainders together are the kernel of the code, minus
the diagonal: the global remainder. -/
theorem mem_remainder_singleton_iff (f : Sig → N) (a x : Sig) :
    x ∈ remainder f {a} ↔ f x = f a ∧ x ≠ a := by
  simp only [remainder, image_singleton, mem_sdiff, mem_preimage, mem_singleton_iff]

/-! ## Explanation and the driving remainder -/

/-- **A code explains a behavior** (M1) when signals with the same meaning always give the same
behavior: the kernel of the code refines the kernel of the behavior. -/
def Explains (f : Sig → N) (g : Sig → M) : Prop := Setoid.ker f ≤ Setoid.ker g

/-- **Explaining is factoring** (M1). A code explains a behavior exactly when the behavior is a
function of the meaning. -/
theorem explains_iff_factors [Nonempty M] (f : Sig → N) (g : Sig → M) :
    Explains f g ↔ ∃ h : N → M, ∀ x, g x = h (f x) := by
  constructor
  · intro hfg
    classical
    refine ⟨fun n ↦ if hn : ∃ x, f x = n then g hn.choose else Classical.arbitrary M, ?_⟩
    intro x
    have hx : ∃ y, f y = f x := ⟨x, rfl⟩
    simp only [hx, dite_true]
    exact (hfg hx.choose_spec).symm
  · rintro ⟨h, hg⟩ x y hxy
    change g x = g y
    rw [hg x, hg y, show f x = f y from hxy]

/-- **The driving remainder** of a code for a behavior (M1): the pairs of signals that the code
merges and the behavior still separates. -/
def drivingPairs (f : Sig → N) (g : Sig → M) : Set (Sig × Sig) :=
  {p | f p.1 = f p.2 ∧ g p.1 ≠ g p.2}

/-- The driving remainder is empty exactly when the code explains the behavior. -/
theorem drivingPairs_eq_empty_iff (f : Sig → N) (g : Sig → M) :
    drivingPairs f g = ∅ ↔ Explains f g := by
  constructor
  · intro h x y hxy
    by_contra hne
    have hp : (x, y) ∈ drivingPairs f g := ⟨hxy, hne⟩
    rw [h] at hp
    exact hp
  · intro h
    ext ⟨x, y⟩
    simp only [drivingPairs, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
    exact fun hxy ↦ h hxy

/-! ## Detranslation: passing to a finer code -/

/-- **A finer code leaves a smaller remainder** (detranslation). If every pair that `f` merges is
also merged by `f'`, then the remainder of any set under `f` lies inside its remainder under
`f'`. -/
theorem remainder_mono_of_refines {N' : Type*} {f : Sig → N} {f' : Sig → N'}
    (h : Setoid.ker f ≤ Setoid.ker f') (A : Set Sig) : remainder f A ⊆ remainder f' A := by
  rintro x ⟨⟨a, ha, hfa⟩, hx⟩
  exact ⟨⟨a, ha, (h hfa :)⟩, hx⟩

/-- **The order between remainders is the order between codes.** One code leaves a smaller
remainder than another on every set exactly when it is finer. Single signals already detect the
order. -/
theorem refines_iff_remainder_subset {N' : Type*} (f : Sig → N) (f' : Sig → N') :
    Setoid.ker f ≤ Setoid.ker f' ↔ ∀ A, remainder f A ⊆ remainder f' A := by
  refine ⟨remainder_mono_of_refines, fun h x y hxy ↦ ?_⟩
  by_cases hne : x = y
  · rw [hne]
  · have hx : x ∈ remainder f {y} := (mem_remainder_singleton_iff f y x).2 ⟨hxy, hne⟩
    exact ((mem_remainder_singleton_iff f' y x).1 (h {y} hx)).1

/-! ## A stack of codes read at one moment is one code -/

/-- **A static sediment is one code** (critique of design 2, A4). Reading `T` codes at the same
moment is the single code `x ↦ (f_1 x, ..., f_T x)`. Its kernel is the meet of the kernels. -/
theorem ker_sediment {T : Type*} (f : T → Sig → N) :
    Setoid.ker (fun x t ↦ f t x) = ⨅ t, Setoid.ker (f t) := by
  ext x y
  rw [iInf, Setoid.sInf_iff, Set.forall_mem_range, Setoid.ker_def, funext_iff]
  simp only [Setoid.ker_def]

/-- The stacked code has at most `k ^ T` meanings, where `k` is the number of meanings of each
layer. So a sediment of `T` codes of capacity `k` is one code of capacity `k ^ T`. -/
theorem card_range_sediment_le {T : Type*} [Finite T] [Finite N] (f : T → Sig → N) :
    Nat.card (Set.range (fun x t ↦ f t x)) ≤ Nat.card N ^ Nat.card T :=
  (Nat.card_le_card_of_injective _ Subtype.val_injective).trans Nat.card_fun.le

/-! ## Sanity: a non-degenerate code -/

/-- **Sanity check.** The parity code on three signals leaves a nonempty remainder on `{0}`: the
signal `2` has the same parity. It does not explain the identity behavior. -/
theorem parity_remainder_nonempty :
    (2 : Fin 3) ∈ remainder (fun x : Fin 3 ↦ decide (x.val % 2 = 0)) {0} ∧
      ¬ Explains (fun x : Fin 3 ↦ decide (x.val % 2 = 0)) id := by
  refine ⟨(mem_remainder_singleton_iff _ _ _).2 ⟨rfl, by decide⟩, fun h ↦ ?_⟩
  have h02 : ((0 : Fin 3) : Fin 3) = 2 := h (rfl : decide ((0 : Fin 3).val % 2 = 0) = _)
  exact absurd h02 (by decide)

end LeanInterp.Improvisation
