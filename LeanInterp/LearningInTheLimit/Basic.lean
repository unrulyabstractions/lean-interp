import Mathlib

/-!
# Languages, presentations and generation in the limit

Paper: Li, Han, Jiang, Gao, "Contrastive Identification and Generation in the Limit"
(arXiv 2605.06211), Section 3, and Kleinberg and Mullainathan, "Language generation in the limit"
(NeurIPS 2024).

**Plain intuition.** A language is a set of strings, here a subset `K` of a domain `X`
(usually countable). An adversary picks one language and shows it to us, one element at a time,
forever. Every element of the language must eventually appear, and nothing outside it may appear.
This stream is a **presentation** (also called a text or an enumeration). After each prefix, a
**generator** must name one element. The generator **generates in the limit** if, from some time
on, every output is a member of the true language that has not appeared in the stream yet.

## Main declarations

* `Language X`: a language is a set of elements of `X`.
* `IsPresentation K e`: the stream `e : ℕ → X` is a presentation (a text) of `K`.
* `streamPrefix e n`, `seenAt e n`: the first `n` elements of the stream, and their set.
* `Generator X`: a map from finite prefixes to one output.
* `Generator.Generates G K`: `G` generates `K` in the limit on every presentation of `K`.
* `GeneratableInTheLimit C`: one generator works for every language in the class `C`.

Nothing here needs countability of `X`. Countability enters only when classes are assumed to be
countable, which the later files do.
-/

namespace LeanInterp.LearningInTheLimit

variable {X : Type*}

/-- A **language** over the domain `X` is a set of elements of `X`. -/
abbrev Language (X : Type*) := Set X

/-- A stream `e : ℕ → X` is a **presentation** (text, enumeration) of the language `K` if its
values are exactly the elements of `K`: each element of `K` occurs, and nothing outside `K`
occurs. Repetitions are allowed. -/
def IsPresentation (K : Language X) (e : ℕ → X) : Prop :=
  Set.range e = K

/-- The first `n` elements of the stream `e`, as a list. This is what a learner has seen after
`n` rounds. -/
def streamPrefix (e : ℕ → X) (n : ℕ) : List X :=
  List.ofFn fun i : Fin n => e i

/-- The set of elements that have appeared among the first `n` elements of `e`. -/
def seenAt (e : ℕ → X) (n : ℕ) : Set X :=
  {x | x ∈ streamPrefix e n}

/-- A **generator** reads a finite prefix of a stream and outputs one element of the domain. -/
def Generator (X : Type*) := List X → X

/-- The generator `G` **generates** the language `K` in the limit, in the sense of Kleinberg and
Mullainathan: on every presentation of `K`, from some round on, every output lies in `K` and has
not appeared in the stream yet. -/
def Generator.Generates (G : Generator X) (K : Language X) : Prop :=
  ∀ e : ℕ → X, IsPresentation K e →
    ∃ N, ∀ n ≥ N, G (streamPrefix e n) ∈ K \ seenAt e n

/-- A class `C` of languages is **generatable in the limit** if one generator generates every
member of `C` (Kleinberg and Mullainathan, Definition of generation in the limit; Li et al.,
Definition 3.4 of the contrastive paper for the text case). -/
def GeneratableInTheLimit (C : Set (Language X)) : Prop :=
  ∃ G : Generator X, ∀ K ∈ C, G.Generates K

/-- The prefix of length `n` has length `n`. -/
@[simp] theorem length_streamPrefix (e : ℕ → X) (n : ℕ) : (streamPrefix e n).length = n := by
  simp [streamPrefix]

/-- An element is in the first `n` elements exactly when it equals `e i` for some `i < n`. -/
theorem mem_seenAt_iff (e : ℕ → X) (n : ℕ) (x : X) :
    x ∈ seenAt e n ↔ ∃ i < n, e i = x := by
  simp only [seenAt, streamPrefix, Set.mem_ofPred_eq, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.isLt, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩

/-- The seen sets only grow. -/
theorem seenAt_mono (e : ℕ → X) {m n : ℕ} (h : m ≤ n) : seenAt e m ⊆ seenAt e n := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := (mem_seenAt_iff e m x).1 hx
  exact (mem_seenAt_iff e n _).2 ⟨i, lt_of_lt_of_le hi h, rfl⟩

/-- Everything seen on a presentation of `K` lies in `K`. -/
theorem seenAt_subset {K : Language X} {e : ℕ → X} (he : IsPresentation K e) (n : ℕ) :
    seenAt e n ⊆ K := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := (mem_seenAt_iff e n x).1 hx
  exact he ▸ Set.mem_range_self i

/-- Every element of `K` is seen eventually on a presentation of `K`. -/
theorem exists_mem_seenAt {K : Language X} {e : ℕ → X} (he : IsPresentation K e) {x : X}
    (hx : x ∈ K) : ∃ n, x ∈ seenAt e n := by
  obtain ⟨i, rfl⟩ := he ▸ hx
  exact ⟨i + 1, (mem_seenAt_iff e _ _).2 ⟨i, Nat.lt_succ_self i, rfl⟩⟩

/-- Generation in the limit passes to subclasses. -/
theorem GeneratableInTheLimit.mono {C D : Set (Language X)} (h : GeneratableInTheLimit C)
    (hD : D ⊆ C) : GeneratableInTheLimit D := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, fun K hK => hG K (hD hK)⟩

/-- Every element of a list of naturals is at most the list's maximum. -/
theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

/-- Sanity check: on the domain `ℕ`, the class whose only member is the even numbers is
generatable. The generator outputs the least even number larger than every element seen. -/
theorem generatable_evens :
    GeneratableInTheLimit ({{n : ℕ | Even n}} : Set (Language ℕ)) := by
  refine ⟨fun l => 2 * (l.foldr max 0 + 1), ?_⟩
  intro K hK e _
  rw [Set.mem_singleton_iff] at hK
  subst hK
  refine ⟨0, fun n _ => ⟨⟨_, two_mul _⟩, ?_⟩⟩
  rw [mem_seenAt_iff]
  rintro ⟨i, hi, hie⟩
  have hmem : e i ∈ streamPrefix e n := (mem_seenAt_iff e n _).2 ⟨i, hi, rfl⟩
  have := le_foldr_max hmem
  change False
  simp only at hie
  omega

end LeanInterp.LearningInTheLimit
