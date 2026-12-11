import LeanInterp.LearningInTheLimit.Criteria

/-!
# Two hypotheses: cells, trichotomy and defects

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Sections 4.2 and 4.3.

**Plain intuition.** Two hypotheses `h` and `g` split the domain into four cells by membership:
`R11` (in both), `R10` (only `h`), `R01` (only `g`), `R00` (neither). A pair is valid for both
exactly when it joins `R11` to `R00` or `R10` to `R01`. A positive point with no such partner
is a **defect**: every contrastive presentation must cover it with a pair that the other
hypothesis rejects. Which points are defects depends on which cell is empty, and at most one of
`R10`, `R01`, `R00` is empty. That last fact needs `h ≠ g` and both sets proper (not empty and
not the whole domain). Below, "`h ∪ g` is the whole domain" is the paper's "`h` and `g` cover
`X`". The lemmas `mem_V_*` say when a point of a given cell lies in `V(Γ(h, g))`, one lemma
per cell, with the cell named in the suffix.

## Main declarations

* `jointCrossing h g`: the pairs valid for both (the paper's `Γ(h, g)`).
* `defect h g`, `jointDefect h g`: Definition 4.5 as sets.
* `defect_formula_cover`, `defect_formula_sub`, `defect_formula_sup`, `defect_formula_none`:
  Proposition 4.6, one lemma per row of its table.
* `pair_trichotomy`: Lemma 4.4(b).
* `not_eliminable_iff`, `sharedClean_iff`: Corollary 4.7.
-/

namespace LeanInterp.LearningInTheLimit

variable {X : Type*}

/-- `Γ(h, g)`: the pairs that are valid for both `h` and `g` (Definition 4.1). -/
def jointCrossing (h g : Set X) : Set (Sym2 X) := {p | Crosses h p ∧ Crosses g p}

/-- **Defect of `h` against `g`** (Definition 4.5): the positives of `h` that no common
crossing covers. -/
def defect (h g : Set X) : Set X := h \ pointsOf (jointCrossing h g)

/-- **Joint defect** (Definition 4.5): the points of `h ∪ g` that no common crossing covers. -/
def jointDefect (h g : Set X) : Set X := (h ∪ g) \ pointsOf (jointCrossing h g)

/-- A point lies in `V(Γ(h, g))` exactly when it has a partner that disagrees with it under both
`h` and `g`. -/
theorem mem_pointsOf_jointCrossing_iff (h g : Set X) (x : X) :
    x ∈ pointsOf (jointCrossing h g) ↔
      ∃ y, (x ∈ h ↔ y ∉ h) ∧ (x ∈ g ↔ y ∉ g) := by
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, hx⟩
    induction p using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact ⟨b, h1, h2⟩
      · exact ⟨a, by simp only [crosses_mk] at h1; tauto, by simp only [crosses_mk] at h2; tauto⟩
  · rintro ⟨y, h1, h2⟩
    exact ⟨s(x, y), ⟨h1, h2⟩, Sym2.mem_mk_left x y⟩

/-- A point in both supports is covered iff the supports do not cover the domain. -/
theorem mem_V_of_mem_mem {h g : Set X} {x : X} (hh : x ∈ h) (hg : x ∈ g) :
    x ∈ pointsOf (jointCrossing h g) ↔ h ∪ g ≠ Set.univ := by
  rw [mem_pointsOf_jointCrossing_iff, Ne, Set.eq_univ_iff_forall]
  push Not
  constructor
  · rintro ⟨y, h1, h2⟩
    exact ⟨y, fun hy => hy.elim (fun a => (h1.1 hh) a) (fun a => (h2.1 hg) a)⟩
  · rintro ⟨y, hy⟩
    simp only [Set.mem_union, not_or] at hy
    exact ⟨y, by tauto, by tauto⟩

/-- A point only in `h` is covered iff `g` is not contained in `h`. -/
theorem mem_V_of_mem_not {h g : Set X} {x : X} (hh : x ∈ h) (hg : x ∉ g) :
    x ∈ pointsOf (jointCrossing h g) ↔ ¬ g ⊆ h := by
  rw [mem_pointsOf_jointCrossing_iff, Set.not_subset]
  constructor
  · rintro ⟨y, h1, h2⟩
    exact ⟨y, by tauto, by tauto⟩
  · rintro ⟨y, hy, hyh⟩
    exact ⟨y, by tauto, by tauto⟩

/-- A point only in `g` is covered iff `h` is not contained in `g`. -/
theorem mem_V_of_not_mem {h g : Set X} {x : X} (hh : x ∉ h) (hg : x ∈ g) :
    x ∈ pointsOf (jointCrossing h g) ↔ ¬ h ⊆ g := by
  rw [mem_pointsOf_jointCrossing_iff, Set.not_subset]
  constructor
  · rintro ⟨y, h1, h2⟩
    exact ⟨y, by tauto, by tauto⟩
  · rintro ⟨y, hy, hyg⟩
    exact ⟨y, by tauto, by tauto⟩

/-- A point in neither support is covered iff the supports intersect. -/
theorem mem_V_of_not_mem_not {h g : Set X} {x : X} (hh : x ∉ h) (hg : x ∉ g) :
    x ∈ pointsOf (jointCrossing h g) ↔ (h ∩ g).Nonempty := by
  rw [mem_pointsOf_jointCrossing_iff]
  constructor
  · rintro ⟨y, h1, h2⟩
    exact ⟨y, by tauto, by tauto⟩
  · rintro ⟨y, hy1, hy2⟩
    exact ⟨y, by tauto, by tauto⟩

/-! ### Lemma 4.4 and Proposition 4.6 -/

/-- **Lemma 4.4(b), pair trichotomy.** For distinct hypotheses that are not the whole domain,
no two of the three cells `R10 = h \ g`, `R01 = g \ h`, `R00 = (h ∪ g)ᶜ` are empty together.
(Nontriviality `h, g ≠ ∅` is not needed for this half.) -/
theorem pair_trichotomy {h g : Set X} (hne : h ≠ g) (h1 : h ≠ Set.univ) (g1 : g ≠ Set.univ) :
    ¬ (h \ g = ∅ ∧ g \ h = ∅) ∧ ¬ (h \ g = ∅ ∧ h ∪ g = Set.univ) ∧
      ¬ (g \ h = ∅ ∧ h ∪ g = Set.univ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩
    exact hne (Set.Subset.antisymm (Set.sdiff_eq_empty.1 a) (Set.sdiff_eq_empty.1 b))
  · rintro ⟨a, b⟩
    refine g1 (Set.eq_univ_of_forall fun x => ?_)
    rcases Set.eq_univ_iff_forall.1 b x with hx | hx
    · exact Set.sdiff_eq_empty.1 a hx
    · exact hx
  · rintro ⟨a, b⟩
    refine h1 (Set.eq_univ_of_forall fun x => ?_)
    rcases Set.eq_univ_iff_forall.1 b x with hx | hx
    · exact hx
    · exact Set.sdiff_eq_empty.1 a hx

/-- Membership in the defect, in terms of the cells: a positive of `h` is a defect point
exactly when it lies in `R11` and `R00` is empty, or lies in `R10` and `R01` is empty. -/
theorem mem_defect_iff (h g : Set X) (x : X) :
    x ∈ defect h g ↔ (x ∈ h ∧ x ∈ g ∧ h ∪ g = Set.univ) ∨ (x ∈ h ∧ x ∉ g ∧ g ⊆ h) := by
  unfold defect
  simp only [Set.mem_sdiff]
  by_cases hx : x ∈ h
  · by_cases hy : x ∈ g
    · rw [mem_V_of_mem_mem hx hy]
      simp [hx, hy]
    · rw [mem_V_of_mem_not hx hy]
      simp [hx, hy]
  · simp [hx]

/-- **Proposition 4.6, row 1.** If `h` and `g` cover the domain, both defects are the
intersection `h ∩ g`. -/
theorem defect_formula_cover {h g : Set X} (hc : h ∪ g = Set.univ) (h1 : h ≠ Set.univ)
    (g1 : g ≠ Set.univ) : defect h g = h ∩ g ∧ defect g h = h ∩ g := by
  have hsub : ∀ a b : Set X, a ∪ b = Set.univ → a ≠ Set.univ → ¬ b ⊆ a := by
    intro a b hab ha hba
    apply ha
    refine Set.eq_univ_of_forall fun z => ?_
    exact (Set.eq_univ_iff_forall.1 hab z).elim id fun hz => hba hz
  constructor
  · ext x
    rw [mem_defect_iff]
    have := hsub h g hc h1
    simp only [Set.mem_inter_iff]
    constructor
    · rintro (⟨a, b, _⟩ | ⟨_, _, c⟩)
      · exact ⟨a, b⟩
      · exact absurd c this
    · rintro ⟨a, b⟩
      exact Or.inl ⟨a, b, hc⟩
  · ext x
    rw [mem_defect_iff]
    have := hsub g h (by rwa [Set.union_comm]) g1
    simp only [Set.mem_inter_iff]
    constructor
    · rintro (⟨a, b, _⟩ | ⟨_, _, c⟩)
      · exact ⟨b, a⟩
      · exact absurd c this
    · rintro ⟨a, b⟩
      exact Or.inl ⟨b, a, by rwa [Set.union_comm]⟩

/-- **Proposition 4.6, row 2.** If `g ⊆ h` (the paper has `g ⊊ h`; equality is excluded there
only because the hypotheses are distinct), the defect of `h` against `g` is `h \ g` and the
defect of `g` against `h` is empty. -/
theorem defect_formula_sub {h g : Set X} (hg : g ⊆ h) (h1 : h ≠ Set.univ) :
    defect h g = h \ g ∧ defect g h = ∅ := by
  have hu : h ∪ g ≠ Set.univ := by rwa [Set.union_eq_self_of_subset_right hg]
  constructor
  · ext x
    rw [mem_defect_iff]
    simp only [Set.mem_sdiff]
    constructor
    · rintro (⟨_, _, c⟩ | ⟨a, b, _⟩)
      · exact absurd c hu
      · exact ⟨a, b⟩
    · rintro ⟨a, b⟩
      exact Or.inr ⟨a, b, hg⟩
  · refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    rw [mem_defect_iff] at hx
    rcases hx with ⟨_, _, c⟩ | ⟨a, b, _⟩
    · exact hu (by rwa [Set.union_comm])
    · exact b (hg a)

/-- **Proposition 4.6, row 3.** If `h ⊆ g`, the defect of `g` against `h` is `g \ h` and the
defect of `h` against `g` is empty. -/
theorem defect_formula_sup {h g : Set X} (hg : h ⊆ g) (g1 : g ≠ Set.univ) :
    defect h g = ∅ ∧ defect g h = g \ h :=
  (defect_formula_sub hg g1).symm

/-- **Proposition 4.6, row 4.** If the supports are incomparable and do not cover the domain,
both defects are empty. -/
theorem defect_formula_none {h g : Set X} (h1 : ¬ h ⊆ g) (h2 : ¬ g ⊆ h)
    (h3 : h ∪ g ≠ Set.univ) : defect h g = ∅ ∧ defect g h = ∅ := by
  have hu : g ∪ h ≠ Set.univ := by rwa [Set.union_comm]
  constructor
  · refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    rcases (mem_defect_iff h g x).1 hx with ⟨_, _, c⟩ | ⟨_, _, c⟩
    · exact h3 c
    · exact h2 c
  · refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    rcases (mem_defect_iff g h x).1 hx with ⟨_, _, c⟩ | ⟨_, _, c⟩
    · exact hu c
    · exact h1 c

/-- The joint defect is the union of the two defects. -/
theorem jointDefect_eq_union (h g : Set X) : jointDefect h g = defect h g ∪ defect g h := by
  ext x
  have : (jointCrossing g h) = jointCrossing h g := by
    ext p
    exact and_comm
  simp only [jointDefect, defect, Set.mem_sdiff, Set.mem_union, this]
  tauto

/-- One of the two defects contains the other, so the joint defect (their union) equals the
larger one and lies inside one cell (Proposition 4.6, "in particular" part). Here
`κ(h → g)` is the size of `defect h g` and `κ̄(h, g)` the size of `jointDefect h g`. -/
theorem defect_nested {h g : Set X} (h1 : h ≠ Set.univ) (g1 : g ≠ Set.univ) :
    defect g h ⊆ defect h g ∨ defect h g ⊆ defect g h := by
  by_cases hc : h ∪ g = Set.univ
  · left
    rw [(defect_formula_cover hc h1 g1).1, (defect_formula_cover hc h1 g1).2]
  · by_cases hgh : g ⊆ h
    · left
      rw [(defect_formula_sub hgh h1).2]
      exact Set.empty_subset _
    · by_cases hhg : h ⊆ g
      · right
        rw [(defect_formula_sup hhg g1).1]
        exact Set.empty_subset _
      · left
        rw [(defect_formula_none hhg hgh hc).1, (defect_formula_none hhg hgh hc).2]

/-- **Proposition 4.6, last sentence.** The joint defect has `max` of the two sizes:
`κ̄(h, g) = max (κ(h → g)) (κ(g → h))`, with sizes counted in `ℕ ∪ {∞}` by `encard`. -/
theorem jointDefect_encard {h g : Set X} (h1 : h ≠ Set.univ) (g1 : g ≠ Set.univ) :
    (jointDefect h g).encard = max (defect h g).encard (defect g h).encard := by
  rw [jointDefect_eq_union]
  rcases defect_nested h1 g1 with h' | h'
  · rw [Set.union_eq_self_of_subset_right h', max_eq_left (Set.encard_le_encard h')]
  · rw [Set.union_eq_self_of_subset_left h', max_eq_right (Set.encard_le_encard h')]

/-! ### Corollary 4.7: eliminability -/

/-- `g` is **eliminable from** `h` if every clean contrastive presentation of `h` contains a
pair that `g` rejects. -/
def Eliminable (g h : Set X) : Prop :=
  ∀ P : ℕ → Sym2 X, IsCtrPresentation 0 h P → ∃ t, ¬ Crosses g (P t)

/-- **Corollary 4.7(a), first half.** `g` is not eliminable from `h` exactly when `h ⊆ V(Γ(h, g))`,
that is, when the defect of `h` against `g` is empty. Needs `h` countable and nonempty. -/
theorem not_eliminable_iff {h g : Set X} (hc : h.Countable) (hne : h.Nonempty) :
    ¬ Eliminable g h ↔ defect h g = ∅ := by
  rw [defect, Set.sdiff_eq_empty]
  unfold Eliminable
  push Not
  constructor
  · rintro ⟨P, hP, hall⟩ x hx
    obtain ⟨hcl, hcov⟩ := isCtrPresentation_zero_iff.1 hP
    obtain ⟨t, ht⟩ := hcov x hx
    exact ⟨P t, ⟨hcl t, hall t⟩, ht⟩
  · intro hsub
    obtain ⟨P, hP, hcov⟩ := (exists_covering_stream_iff (E := jointCrossing h g) hc hne).2 hsub
    exact ⟨P, isCtrPresentation_zero_iff.2 ⟨fun t => (hP t).1, hcov⟩, fun t => (hP t).2⟩

/-- **Corollary 4.7(a), second half.** The defect of `h` against `g` is empty in exactly three
cases: `h ⊆ g`, the supports are disjoint, or the supports are incomparable, intersect, and do
not cover the domain. Here `g` is nonempty and not the whole domain. -/
theorem defect_eq_empty_iff {h g : Set X} (g0 : g.Nonempty) (g1 : g ≠ Set.univ) :
    defect h g = ∅ ↔
      h ⊆ g ∨ Disjoint h g ∨ (¬ h ⊆ g ∧ ¬ g ⊆ h ∧ (h ∩ g).Nonempty ∧ h ∪ g ≠ Set.univ) := by
  rw [Set.eq_empty_iff_forall_notMem]
  simp only [mem_defect_iff, not_or, not_and]
  constructor
  · intro H
    by_cases hhg : h ⊆ g
    · exact Or.inl hhg
    right
    by_cases hd : Disjoint h g
    · exact Or.inl hd
    right
    have hi : (h ∩ g).Nonempty := Set.not_disjoint_iff_nonempty_inter.1 hd
    obtain ⟨x, hx, hxg⟩ := hi
    have hu : h ∪ g ≠ Set.univ := fun hu => (H x).1 hx hxg hu
    have hgh : ¬ g ⊆ h := fun hgh => by
      obtain ⟨y, hy, hyg⟩ := Set.not_subset.1 hhg
      exact (H y).2 hy hyg hgh
    exact ⟨hhg, hgh, ⟨x, hx, hxg⟩, hu⟩
  · rintro (hsub | hd | ⟨hhg, hgh, ⟨x0, hx0⟩, hu⟩) x
    · refine ⟨fun hx hxg hc => g1 ?_, fun hx hxg _ => hxg (hsub hx)⟩
      rwa [Set.union_eq_self_of_subset_left hsub] at hc
    · refine ⟨fun hx hxg _ => Set.disjoint_left.1 hd hx hxg, fun hx hxg hgh => ?_⟩
      obtain ⟨y, hy⟩ := g0
      exact Set.disjoint_left.1 hd (hgh hy) hy
    · exact ⟨fun _ _ hc => hu hc, fun _ _ hc => hgh hc⟩

/-- **Corollary 4.7(b), combinatorial form.** For distinct hypotheses, the joint
defect is empty exactly when the supports are incomparable and do not form an overlapping cover
(a cover with a common point). -/
theorem jointDefect_eq_empty_iff {h g : Set X} (hne : h ≠ g) :
    jointDefect h g = ∅ ↔
      ¬ h ⊆ g ∧ ¬ g ⊆ h ∧ ¬ (h ∪ g = Set.univ ∧ (h ∩ g).Nonempty) := by
  rw [jointDefect_eq_union, Set.union_empty_iff, Set.eq_empty_iff_forall_notMem,
    Set.eq_empty_iff_forall_notMem]
  constructor
  · rintro ⟨H1, H2⟩
    refine ⟨fun hsub => ?_, fun hsub => ?_, fun ⟨hc, x, hx, hxg⟩ => ?_⟩
    · obtain ⟨y, hy, hyh⟩ : ∃ y, y ∈ g ∧ y ∉ h := by
        by_contra hcon
        push Not at hcon
        exact hne (Set.Subset.antisymm hsub hcon)
      exact H2 y ((mem_defect_iff g h y).2 (Or.inr ⟨hy, hyh, hsub⟩))
    · obtain ⟨y, hy, hyg⟩ : ∃ y, y ∈ h ∧ y ∉ g := by
        by_contra hcon
        push Not at hcon
        exact hne (Set.Subset.antisymm hcon hsub)
      exact H1 y ((mem_defect_iff h g y).2 (Or.inr ⟨hy, hyg, hsub⟩))
    · exact H1 x ((mem_defect_iff h g x).2 (Or.inl ⟨hx, hxg, hc⟩))
  · rintro ⟨n1, n2, n3⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rcases (mem_defect_iff h g x).1 hx with ⟨a, b, c⟩ | ⟨_, _, c⟩
      · exact n3 ⟨c, x, a, b⟩
      · exact n2 c
    · rcases (mem_defect_iff g h x).1 hx with ⟨a, b, c⟩ | ⟨_, _, c⟩
      · exact n3 ⟨by rwa [Set.union_comm], x, b, a⟩
      · exact n1 c

/-- **Corollary 4.7(b).** For nonempty hypotheses `h`, `g` over a countable domain (distinctness is
not needed), a stream
that is a clean contrastive presentation of both exists exactly when the joint defect is
empty. -/
theorem sharedClean_iff [Countable X] {h g : Set X} (h0 : h.Nonempty) :
    (∃ P : ℕ → Sym2 X, IsCtrPresentation 0 h P ∧ IsCtrPresentation 0 g P) ↔
      jointDefect h g = ∅ := by
  have hne : (h ∪ g).Nonempty := h0.mono Set.subset_union_left
  rw [jointDefect, Set.sdiff_eq_empty,
    ← exists_covering_stream_iff (E := jointCrossing h g) (Set.to_countable _) hne]
  constructor
  · rintro ⟨P, hh, hg⟩
    obtain ⟨c1, v1⟩ := isCtrPresentation_zero_iff.1 hh
    obtain ⟨c2, v2⟩ := isCtrPresentation_zero_iff.1 hg
    exact ⟨P, fun t => ⟨c1 t, c2 t⟩, fun x hx => hx.elim (v1 x) (v2 x)⟩
  · rintro ⟨P, hP, hcov⟩
    exact ⟨P, isCtrPresentation_zero_iff.2 ⟨fun t => (hP t).1, fun x hx => hcov x (Or.inl hx)⟩,
      isCtrPresentation_zero_iff.2 ⟨fun t => (hP t).2, fun x hx => hcov x (Or.inr hx)⟩⟩

/-- Sanity check for Proposition 4.6, row 3, on the paper's example after Theorem 5.1: the evens
lie inside `ℕ \ {1}`, so the defect of `ℕ \ {1}` against the evens is the infinite set of odd
numbers other than `1`, and the defect of the evens is empty. -/
example : defect {n : ℕ | Even n} {n | n ≠ 1} = ∅ ∧
    defect {n : ℕ | n ≠ 1} {n | Even n} = {n | n ≠ 1} \ {n | Even n} := by
  refine defect_formula_sup (fun n hn => ?_) ?_
  · rintro rfl
    exact absurd hn (by decide)
  · intro h
    have : (1 : ℕ) ∈ {n : ℕ | n ≠ 1} := h ▸ Set.mem_univ 1
    exact this rfl

end LeanInterp.LearningInTheLimit
