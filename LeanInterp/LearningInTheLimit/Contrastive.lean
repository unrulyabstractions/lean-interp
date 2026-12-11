import LeanInterp.LearningInTheLimit.Basic

/-!
# Contrastive presentations and antipodal cells

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Sections 3 and 4.

**Plain intuition.** A hypothesis is a set `S` of "positive" points. A **pair** `{x, y}` is
**valid** (we say it **crosses** `S`) when exactly one of `x`, `y` lies in `S`. A **contrastive
presentation** of `S` is a stream of pairs that all cross `S` and together touch every point of
`S`. The learner never learns which end of a pair is positive. In a **`k`-corrupted**
presentation, at most `k` of the pairs may fail to cross `S`.

We write a pair as `Sym2 X`, Mathlib's type of unordered pairs `s(x, y)`. `Crosses S` is the
paper's crossing set `Δ(S)`.

For a family `F` of hypotheses, the **membership pattern** of a point `x` has one coordinate per
member: coordinate `i` says whether `x` lies in the `i`-th member. A **cell** is the set of
points with one given pattern, and it is **occupied** if it is nonempty. The **zero pattern** is
the all-false pattern, the cell of points in no member. A pair is valid for every member of `F`
exactly when the two patterns are **antipodal**, that is, differ in every coordinate. This is
the paper's central object
(Lemma 4.2). Everything else in the paper reads this one fact at the scale of two hypotheses
(defects), of whole classes (identification) and of families (generation).

## Main declarations

* `Crosses S p`: the pair `p` is valid for `S`.
* `IsCtrPresentation k S P`: `P` is a `k`-corrupted contrastive presentation of `S`
  (Definition 3.3).
* `memPattern F x`, `Antipodal`: the membership map and antipodal patterns (Definition 4.1).
* `commonCrossing F`, `pointsOf E`: the common crossing graph `Γ(F)` (the graph on points whose
  edges are the pairs valid for every member) and `V(E)`, the points touched by the edges `E`.
* `crosses_all_iff_antipodal`: Lemma 4.2(a).
* `exists_sharedPresentation_iff`: Lemma 4.2(b) and Corollary 4.3.
-/

namespace LeanInterp.LearningInTheLimit

variable {X : Type*}

/-- The pair `{x, y}` is **valid for** `S` (it **crosses** `S`) when exactly one of its two
points lies in `S`. This is the paper's `Δ(h)` (Section 3), with the hypothesis written as its
support. -/
def Crosses (S : Set X) : Sym2 X → Prop :=
  Sym2.lift ⟨fun x y => (x ∈ S ↔ y ∉ S), fun x y => propext (by tauto)⟩

/-- Unfolding `Crosses` on an explicit pair. -/
@[simp] theorem crosses_mk (S : Set X) (x y : X) : Crosses S s(x, y) ↔ (x ∈ S ↔ y ∉ S) :=
  Iff.rfl

/-- A pair that crosses `S` has two distinct points, so it is a genuine two-element set. -/
theorem Crosses.not_isDiag {S : Set X} {p : Sym2 X} (h : Crosses S p) : ¬ p.IsDiag := by
  induction p using Sym2.ind with
  | _ x y =>
    rintro (hd : x = y)
    subst hd
    simp only [crosses_mk] at h
    tauto

/-- The stream of pairs `P` **covers** `S` if every point of `S` lies in some pair of `P`. -/
def Covers (P : ℕ → Sym2 X) (S : Set X) : Prop :=
  ∀ x ∈ S, ∃ t, x ∈ P t

/-- The indices of the pairs of `P` that are **corrupt** for `S`, that is, do not cross `S`. -/
def corruptTimes (S : Set X) (P : ℕ → Sym2 X) : Set ℕ :=
  {t | ¬ Crosses S (P t)}

/-- `P` is a **`k`-corrupted contrastive presentation** of `S` (Definition 3.3): at most `k`
indices carry a pair that does not cross `S`, and every point of `S` lies in some pair. The
count is over indices, so repeated corrupt pairs count each time. For `k = 0` the presentation is
**clean**. -/
structure IsCtrPresentation (k : ℕ) (S : Set X) (P : ℕ → Sym2 X) : Prop where
  /-- At most `k` pairs are corrupt. -/
  corrupt_le : (corruptTimes S P).encard ≤ k
  /-- Every positive point appears in some pair. -/
  covers : Covers P S

/-- A clean contrastive presentation has only valid pairs. -/
theorem isCtrPresentation_zero_iff {S : Set X} {P : ℕ → Sym2 X} :
    IsCtrPresentation 0 S P ↔ (∀ t, Crosses S (P t)) ∧ Covers P S := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t => ?_, h2⟩
    by_contra ht
    have : t ∈ corruptTimes S P := ht
    have := Set.encard_le_encard (Set.singleton_subset_iff.2 this)
    simp only [Set.encard_singleton] at this
    exact absurd (this.trans h1) (by norm_num)
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have : corruptTimes S P = ∅ := Set.eq_empty_of_forall_notMem fun t ht => ht (h1 t)
    simp [this]

/-- A presentation with fewer corrupt pairs is a presentation at any larger budget. -/
theorem IsCtrPresentation.mono {S : Set X} {P : ℕ → Sym2 X} {k l : ℕ}
    (h : IsCtrPresentation k S P) (hkl : k ≤ l) : IsCtrPresentation l S P :=
  ⟨h.corrupt_le.trans (by exact_mod_cast hkl), h.covers⟩

/-! ### The membership map and antipodal cells -/

section Family

variable {ι : Type*}

/-- The **membership pattern** `Φ_F(x)` of a point `x` for the family `F`: coordinate `i` says
whether `x` lies in the `i`-th support (Definition 4.1). -/
def memPattern (F : ι → Set X) (x : X) : ι → Prop := fun i => x ∈ F i

/-- Two patterns are **antipodal** when they differ in every coordinate (Definition 4.1). -/
def Antipodal (a b : ι → Prop) : Prop := ∀ i, a i ↔ ¬ b i

/-- The **cell** of a pattern `α` is the set of points whose membership pattern is `α`
(Definition 4.1). -/
def cell (F : ι → Set X) (α : ι → Prop) : Set X := {x | memPattern F x = α}

/-- The **common crossing graph** `Γ(F)`: the pairs that are valid for every member of `F`
(Definition 4.1). -/
def commonCrossing (F : ι → Set X) : Set (Sym2 X) := {p | ∀ i, Crosses (F i) p}

/-- `V(E)`: the points that lie in some pair of the set `E` (Definition 4.1). -/
def pointsOf (E : Set (Sym2 X)) : Set X := {x | ∃ p ∈ E, x ∈ p}

/-- **Lemma 4.2(a), the central lemma.** A pair `{x, y}` is valid for every member of `F` exactly
when the membership patterns of `x` and `y` are antipodal, that is, `x` and `y` lie in antipodal
cells. -/
theorem crosses_all_iff_antipodal (F : ι → Set X) (x y : X) :
    s(x, y) ∈ commonCrossing F ↔ Antipodal (memPattern F x) (memPattern F y) :=
  Iff.rfl

/-- **Lemma 4.2(a), second half.** A point is covered by some common crossing exactly when its
antipodal cell is not empty. -/
theorem mem_pointsOf_commonCrossing_iff (F : ι → Set X) (x : X) :
    x ∈ pointsOf (commonCrossing F) ↔
      (cell F (fun i => ¬ memPattern F x i)).Nonempty := by
  constructor
  · rintro ⟨p, hp, hx⟩
    induction p using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · refine ⟨b, funext fun i => propext ?_⟩
        have := hp i
        simp only [crosses_mk] at this
        simp only [memPattern]
        tauto
      · refine ⟨a, funext fun i => propext ?_⟩
        have := hp i
        simp only [crosses_mk] at this
        simp only [memPattern]
        tauto
  · rintro ⟨y, hy⟩
    refine ⟨s(x, y), fun i => ?_, Sym2.mem_mk_left x y⟩
    have := congrFun hy i
    simp only [memPattern] at this
    simp only [crosses_mk]
    rw [this]
    tauto

/-- **Lemma 4.2(b).** A countable nonempty set `S` is covered by some stream of pairs of `E`
exactly when `S ⊆ V(E)`. -/
theorem exists_covering_stream_iff {E : Set (Sym2 X)} {S : Set X} (hS : S.Countable)
    (hne : S.Nonempty) :
    (∃ P : ℕ → Sym2 X, (∀ t, P t ∈ E) ∧ Covers P S) ↔ S ⊆ pointsOf E := by
  constructor
  · rintro ⟨P, hP, hc⟩ x hx
    obtain ⟨t, ht⟩ := hc x hx
    exact ⟨P t, hP t, ht⟩
  · intro h
    obtain ⟨f, hf⟩ := hS.exists_eq_range hne
    have hsub : ∀ n, ∃ p ∈ E, f n ∈ p := fun n => h (hf ▸ Set.mem_range_self n)
    choose P hP hmem using hsub
    refine ⟨P, hP, fun x hx => ?_⟩
    obtain ⟨n, rfl⟩ := hf ▸ hx
    exact ⟨n, hmem n⟩

/-- **Corollary 4.3 (shared presentations).** Let `F` be a nonempty family of nonempty sets over a
countable domain. Some stream is a contrastive presentation of every member of `F` at once
exactly when every occupied cell outside the zero pattern has an occupied antipode. -/
theorem exists_sharedPresentation_iff [Countable X] [Nonempty ι] (F : ι → Set X)
    (hF : ∀ i, (F i).Nonempty) :
    (∃ P : ℕ → Sym2 X, (∀ t, P t ∈ commonCrossing F) ∧ Covers P (⋃ i, F i)) ↔
      ∀ α : ι → Prop, α ≠ (fun _ => False) → (cell F α).Nonempty →
        (cell F (fun i => ¬ α i)).Nonempty := by
  have hne : (⋃ i, F i).Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (hF i).mono (Set.subset_iUnion F i)
  rw [exists_covering_stream_iff (Set.to_countable _) hne]
  constructor
  · intro h α hα ⟨x, hx⟩
    have hx' : x ∈ ⋃ i, F i := by
      by_contra hn
      apply hα
      funext i
      have : x ∉ F i := fun hi => hn (Set.mem_iUnion.2 ⟨i, hi⟩)
      have := congrFun hx i
      simp only [memPattern] at this
      rw [← this]
      exact propext ⟨fun h => absurd h ‹x ∉ F i›, False.elim⟩
    have := (mem_pointsOf_commonCrossing_iff F x).1 (h hx')
    rwa [show memPattern F x = α from hx] at this
  · intro h x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    rw [mem_pointsOf_commonCrossing_iff]
    refine h (memPattern F x) ?_ ⟨x, rfl⟩
    intro h0
    exact congrFun h0 i ▸ hi

end Family

end LeanInterp.LearningInTheLimit
