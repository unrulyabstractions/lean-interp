import LeanInterp.LearningInTheLimit.Contrastive

/-!
# The four learning criteria

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Definitions 3.3 and 3.4.

**Plain intuition.** A learner reads a stream and answers after every prefix. An **identifier**
answers with a hypothesis and succeeds if, from some round on, it always names the target. A
**generator** answers with a point and succeeds if, from some round on, it always names a
positive of the target that has not appeared yet. The stream is either a **text** (the positive
points themselves) or a **contrastive presentation** (unordered pairs that disagree under the
target). Streams may be **corrupted**: at most `k` entries are wrong.

This gives the four clean criteria `TxtId`, `TxtGen`, `CtrId`, `CtrGen` of the paper's diamond
(Theorem 6.23), and the corrupted identification criteria `k`-`TxtId`, `k`-`CtrId` and
`Fin`-`CtrId`.

## Main declarations

* `IsCorruptedText k S e`: `e` is a `k`-corrupted text for `S` (Definition 3.3).
* `Identifier.Identifies`, `TxtIdentifiable k C`, `CtrIdentifiable k C`, `FinCtrIdentifiable C`.
* `CtrGenerator`, `CtrGenerator.Generates`, `CtrGeneratable C`, and
  `TxtGeneratable C` (the latter is `GeneratableInTheLimit` from `Basic`).
* `not_identifiable_of_shared`: a stream that is a presentation of two members defeats every
  identifier.
-/

namespace LeanInterp.LearningInTheLimit

variable {X O : Type*}

/-! ### Corrupted texts -/

/-- `e` is a **`k`-corrupted text** for `S` (Definition 3.3): at most `k` indices carry a point
outside `S`, and every point of `S` occurs. -/
structure IsCorruptedText (k : ℕ) (S : Set X) (e : ℕ → X) : Prop where
  /-- At most `k` examples are wrong. -/
  wrong_le : {t | e t ∉ S}.encard ≤ k
  /-- Every positive occurs. -/
  covers : S ⊆ Set.range e

/-- A `0`-corrupted text is a text in the sense of `IsPresentation`. -/
theorem isCorruptedText_zero_iff {S : Set X} {e : ℕ → X} :
    IsCorruptedText 0 S e ↔ IsPresentation S e := by
  constructor
  · rintro ⟨h1, h2⟩
    refine Set.Subset.antisymm ?_ h2
    rintro _ ⟨t, rfl⟩
    by_contra ht
    have := Set.encard_le_encard (Set.singleton_subset_iff.2 (show t ∈ {t | e t ∉ S} from ht))
    simp only [Set.encard_singleton] at this
    exact absurd (this.trans h1) (by norm_num)
  · intro h
    refine ⟨?_, h.ge⟩
    have : {t | e t ∉ S} = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => ht (h ▸ Set.mem_range_self t)
    simp [this]

/-! ### Identification -/

/-- An **identifier** reads a finite prefix of observations of type `O` and outputs a hypothesis,
written as its support. (The paper has the output range over the class; allowing any set is
equivalent for nonempty classes, by replacing outputs outside the class with a fixed member.) -/
def Identifier (O X : Type*) := List O → Set X

/-- The identifier `I` **identifies** `S` from the presentations `Pres S`: on every such stream,
from some round on, it outputs `S` forever (Definition 3.4). -/
def Identifier.Identifies (I : Identifier O X) (Pres : Set X → (ℕ → O) → Prop) (S : Set X) :
    Prop :=
  ∀ e, Pres S e → ∃ N, ∀ n ≥ N, I (streamPrefix e n) = S

/-- One identifier identifies every member of `C` from the presentations `Pres`. -/
def IdentifiableIn (Pres : Set X → (ℕ → O) → Prop) (C : Set (Set X)) : Prop :=
  ∃ I : Identifier O X, ∀ S ∈ C, I.Identifies Pres S

/-- `C ∈ k`-`TxtId`: identifiable from `k`-corrupted texts (Definition 3.4). `k = 0` is
`TxtId`. -/
def TxtIdentifiable (k : ℕ) (C : Set (Set X)) : Prop :=
  IdentifiableIn (O := X) (IsCorruptedText k) C

/-- `C ∈ k`-`CtrId`: identifiable from `k`-corrupted contrastive presentations when the learner
knows `k` (Definition 3.4). `k = 0` is `CtrId`. -/
def CtrIdentifiable (k : ℕ) (C : Set (Set X)) : Prop :=
  IdentifiableIn (O := Sym2 X) (IsCtrPresentation k) C

/-- `C ∈ Fin`-`CtrId`: one identifier works for every finite corruption budget `k` without
knowing `k` (Definition 3.4). -/
def FinCtrIdentifiable (C : Set (Set X)) : Prop :=
  IdentifiableIn (O := Sym2 X) (fun S P => ∃ k, IsCtrPresentation k S P) C

/-- If one stream is a presentation of two different members of `C`, no identifier succeeds on
`C`. The identifier would name both members from some round on. -/
theorem not_identifiable_of_shared {Pres : Set X → (ℕ → O) → Prop} {C : Set (Set X)}
    {S T : Set X} (hS : S ∈ C) (hT : T ∈ C) (hne : S ≠ T) (e : ℕ → O) (heS : Pres S e)
    (heT : Pres T e) : ¬ IdentifiableIn Pres C := by
  rintro ⟨I, hI⟩
  obtain ⟨N₁, h₁⟩ := hI S hS e heS
  obtain ⟨N₂, h₂⟩ := hI T hT e heT
  exact hne ((h₁ (max N₁ N₂) (le_max_left _ _)).symm.trans (h₂ (max N₁ N₂) (le_max_right _ _)))

/-! ### Generation -/

/-- A **contrastive generator** reads a finite prefix of pairs and outputs one point. -/
def CtrGenerator (X : Type*) := List (Sym2 X) → X

/-- The points that appear among the first `n` pairs of the stream `P`: the paper's
`Seen_n(P)` (Definition 3.3). -/
def seenPoints (P : ℕ → Sym2 X) (n : ℕ) : Set X :=
  {x | ∃ t < n, x ∈ P t}

/-- The contrastive generator `G` **generates** `S`: on every clean contrastive presentation of
`S`, from some round on, every output is a positive of `S` not yet seen (Definition 3.4). -/
def CtrGenerator.Generates (G : CtrGenerator X) (S : Set X) : Prop :=
  ∀ P : ℕ → Sym2 X, IsCtrPresentation 0 S P →
    ∃ N, ∀ n ≥ N, G (streamPrefix P n) ∈ S \ seenPoints P n

/-- `C ∈ CtrGen`: one contrastive generator generates every member of `C` from clean contrastive
presentations (Definition 3.4). -/
def CtrGeneratable (C : Set (Set X)) : Prop :=
  ∃ G : CtrGenerator X, ∀ S ∈ C, G.Generates S

/-- `C ∈ TxtGen`: one generator generates every member of `C` from clean texts (Kleinberg and
Mullainathan; this is `GeneratableInTheLimit`). -/
abbrev TxtGeneratable (C : Set (Set X)) : Prop := GeneratableInTheLimit C

/-- A subclass of an identifiable class is identifiable. -/
theorem IdentifiableIn.mono {Pres : Set X → (ℕ → O) → Prop} {C D : Set (Set X)}
    (h : IdentifiableIn Pres C) (hD : D ⊆ C) : IdentifiableIn Pres D :=
  h.imp fun _ hI S hS => hI S (hD hS)

/-- A subclass of a contrastively generatable class is contrastively generatable. -/
theorem CtrGeneratable.mono {C D : Set (Set X)} (h : CtrGeneratable C) (hD : D ⊆ C) :
    CtrGeneratable D :=
  h.imp fun _ hG S hS => hG S (hD hS)

end LeanInterp.LearningInTheLimit
