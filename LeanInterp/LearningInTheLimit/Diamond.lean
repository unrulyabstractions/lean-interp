import LeanInterp.LearningInTheLimit.TheoremFive2
import LeanInterp.LearningInTheLimit.Examples

/-!
# The strict diamond of the four clean criteria

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Theorem 6.23 and Table 1.

**Plain intuition.** On clean data there are four ways to learn: name the target from texts
(`TxtId`), name it from contrastive pairs (`CtrId`), produce new positives from texts (`TxtGen`),
and produce new positives from pairs (`CtrGen`). The paper shows that they form a diamond.
`CtrId` is the smallest class. `TxtId` and `CtrGen` sit above it and neither contains the other.
`TxtGen` is the largest.

We work with **UUS classes** over `ℕ`: countable classes of proper nontrivial languages that all
have infinite support. Three small classes separate the criteria.

* The **disjoint pair** `{evens, odds}` is in `TxtId` and `TxtGen`, but not in `CtrId` or `CtrGen`.
* The **punctured supports** `{A} ∪ {A ∖ {m}}` are in `CtrGen` and `TxtGen`, but not in `TxtId`.
* The **augmented supports** `{A} ∪ {A ∪ {b_m}}` are in `CtrGen`, but not in `CtrId`.

## Main declarations

* `UUSClass`, `CtrIdClasses`, `TxtIdClasses`, `CtrGenClasses`, `TxtGenClasses`.
* `ctrIdClasses_subset_ctrGenClasses`, `ctrIdClasses_subset_txtIdClasses`,
  `txtIdClasses_subset_txtGenClasses`: the unconditional inclusions.
* `KleinbergMullainathanTheorem`: the cited theorem that every UUS class is in `TxtGen`, stated
  as a `Prop`. It is proved in `Bridges/LearningInTheLimitKM.lean` from the theorem of
  `HallucinationRates`.
* `ctrGenClasses_subset_txtGenClasses`: `CtrGen ⊆ TxtGen`, conditional on that theorem.
* `diamond`: Theorem 6.23, conditional on that theorem for the single inclusion
  `CtrGen ⊆ TxtGen`. All strictness and incomparability claims are proved outright.
-/

namespace LeanInterp.LearningInTheLimit

/-- A **UUS class** over `ℕ`: a countable class of proper nontrivial languages, each with
infinite support (uniformly unbounded support, Definition 3.1). -/
def UUSClass (C : Set (Set ℕ)) : Prop :=
  C.Countable ∧ ProperClass C ∧ ∀ S ∈ C, S.Infinite

/-- The UUS classes in `CtrId`: identifiable from clean contrastive presentations. -/
def CtrIdClasses : Set (Set (Set ℕ)) := {C | UUSClass C ∧ CtrIdentifiable 0 C}

/-- The UUS classes in `TxtId`: identifiable from clean texts. -/
def TxtIdClasses : Set (Set (Set ℕ)) := {C | UUSClass C ∧ TxtIdentifiable 0 C}

/-- The UUS classes in `CtrGen`: generatable from clean contrastive presentations. -/
def CtrGenClasses : Set (Set (Set ℕ)) := {C | UUSClass C ∧ CtrGeneratable C}

/-- The UUS classes in `TxtGen`: generatable from clean texts. -/
def TxtGenClasses : Set (Set (Set ℕ)) := {C | UUSClass C ∧ TxtGeneratable C}

/-- **Kleinberg and Mullainathan (2024), Theorem 3.7 of the paper.** Every countable class with
uniformly unbounded support is generatable from texts. This file takes it as a
hypothesis. `Bridges/LearningInTheLimitKM.lean` proves it
(`kleinbergMullainathanTheorem`). -/
def KleinbergMullainathanTheorem : Prop := ∀ C : Set (Set ℕ), UUSClass C → TxtGeneratable C

/-! ### Inclusions -/

/-- Identification from texts gives generation from texts when every support is infinite: output
a point of the current guess that has not appeared. -/
theorem txtGeneratable_of_txtIdentifiable {X : Type*} [Nonempty X] {C : Set (Set X)}
    (hinf : ∀ S ∈ C, S.Infinite) (h : TxtIdentifiable 0 C) : TxtGeneratable C := by
  classical
  obtain ⟨I, hI⟩ := h
  refine ⟨fun l => if hx : ∃ x, x ∈ I l ∧ x ∉ l then Classical.choose hx
    else Classical.arbitrary X, fun S hS e he => ?_⟩
  obtain ⟨N, hN⟩ := hI S hS e (isCorruptedText_zero_iff.2 he)
  refine ⟨N, fun n hn => ?_⟩
  have hIn : I (streamPrefix e n) = S := hN n hn
  have hex : ∃ x, x ∈ I (streamPrefix e n) ∧ x ∉ streamPrefix e n := by
    rw [hIn]
    obtain ⟨x, hx⟩ := ((hinf S hS).sdiff (List.finite_toSet (streamPrefix e n))).nonempty
    exact ⟨x, hx.1, hx.2⟩
  simp only [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  generalize Classical.choose hex = c at hspec ⊢
  rw [hIn] at hspec
  exact ⟨hspec.1, hspec.2⟩

/-- Identification from contrastive pairs gives contrastive generation when every support is
infinite: output a point of the current guess that has not appeared in any pair. -/
theorem ctrGeneratable_of_ctrIdentifiable {X : Type*} [Nonempty X] {C : Set (Set X)}
    (hinf : ∀ S ∈ C, S.Infinite) (h : CtrIdentifiable 0 C) : CtrGeneratable C := by
  classical
  obtain ⟨I, hI⟩ := h
  refine ⟨fun l => if hx : ∃ x, x ∈ I l ∧ x ∉ listPoints l then Classical.choose hx
    else Classical.arbitrary X, fun S hS P hP => ?_⟩
  obtain ⟨N, hN⟩ := hI S hS P hP
  refine ⟨N, fun n hn => ?_⟩
  have hIn : I (streamPrefix P n) = S := hN n hn
  have hex : ∃ x, x ∈ I (streamPrefix P n) ∧ x ∉ listPoints (streamPrefix P n) := by
    rw [hIn]
    obtain ⟨x, hx⟩ := ((hinf S hS).sdiff (listPoints_finite (streamPrefix P n))).nonempty
    exact ⟨x, hx.1, hx.2⟩
  simp only [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  generalize Classical.choose hex = c at hspec ⊢
  rw [hIn] at hspec
  rw [seenPoints_eq_listPoints]
  exact ⟨hspec.1, hspec.2⟩

/-- `CtrId ⊆ CtrGen` on UUS classes. -/
theorem ctrIdClasses_subset_ctrGenClasses : CtrIdClasses ⊆ CtrGenClasses :=
  fun _ hC => ⟨hC.1, ctrGeneratable_of_ctrIdentifiable hC.1.2.2 hC.2⟩

/-- `CtrId ⊆ TxtId` on UUS classes (Corollary 5.5). -/
theorem ctrIdClasses_subset_txtIdClasses : CtrIdClasses ⊆ TxtIdClasses :=
  fun _ hC => ⟨hC.1, ctrIdentifiable_subset_txtIdentifiable hC.1.1 hC.1.2.1 hC.2⟩

/-- `TxtId ⊆ TxtGen` on UUS classes. -/
theorem txtIdClasses_subset_txtGenClasses : TxtIdClasses ⊆ TxtGenClasses :=
  fun _ hC => ⟨hC.1, txtGeneratable_of_txtIdentifiable hC.1.2.2 hC.2⟩

/-- `CtrGen ⊆ TxtGen` on UUS classes, assuming the Kleinberg and Mullainathan theorem. -/
theorem ctrGenClasses_subset_txtGenClasses (hKM : KleinbergMullainathanTheorem) :
    CtrGenClasses ⊆ TxtGenClasses :=
  fun _ hC => ⟨hC.1, hKM _ hC.1⟩

/-! ### The disjoint pair -/

/-- The odd numbers form an infinite set. -/
theorem infinite_odds : {n : ℕ | Odd n}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n + 1)
    (fun a b h => by simpa using h) fun n => ⟨n, rfl⟩

/-- The disjoint pair is a UUS class. -/
theorem uusClass_disjointPair : UUSClass disjointPair := by
  refine ⟨?_, ?_, ?_⟩
  · unfold disjointPair
    exact (Set.toFinite _).countable
  · intro S hS
    rcases hS with rfl | hS
    · exact ⟨⟨0, by decide⟩, fun h => by
        have : (1 : ℕ) ∈ {n : ℕ | Even n} := h ▸ Set.mem_univ 1
        exact absurd this (by decide)⟩
    · rw [Set.mem_singleton_iff] at hS
      subst hS
      exact ⟨⟨1, by decide⟩, fun h => by
        have : (0 : ℕ) ∈ {n : ℕ | Odd n} := h ▸ Set.mem_univ 0
        exact absurd this (by decide)⟩
  · intro S hS
    rcases hS with rfl | hS
    · exact evens_infinite
    · rw [Set.mem_singleton_iff] at hS
      subst hS
      exact infinite_odds

/-- **Table 1.** The disjoint pair is in `TxtId` and `TxtGen`, and in neither `CtrId` nor
`CtrGen`. -/
theorem disjointPair_separation :
    disjointPair ∈ TxtIdClasses ∧ disjointPair ∈ TxtGenClasses ∧
      disjointPair ∉ CtrIdClasses ∧ disjointPair ∉ CtrGenClasses :=
  ⟨⟨uusClass_disjointPair, evens_odds_separation.1⟩,
    ⟨uusClass_disjointPair, txtGeneratable_disjointPair⟩,
    fun h => evens_odds_separation.2 h.2, fun h => not_ctrGeneratable_disjointPair h.2⟩

/-! ### Punctured supports -/

/-- The positive numbers form an infinite set. -/
theorem infinite_positives : positives.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => n + 1)
    (fun a b h => by simpa using h) fun n => by simp [positives]

/-- The punctured class is a UUS class. -/
theorem uusClass_puncturedClass : UUSClass puncturedClass := by
  refine ⟨?_, ?_, ?_⟩
  · refine (Set.countable_singleton positives).union ?_
    refine (Set.countable_range (fun m : ℕ => positives \ {m})).mono ?_
    rintro S ⟨m, -, rfl⟩
    exact ⟨m, rfl⟩
  · rintro S (rfl | ⟨m, hm, rfl⟩)
    · exact ⟨⟨1, by simp [positives]⟩, fun h => by
        have : (0 : ℕ) ∈ positives := h ▸ Set.mem_univ 0
        simp [positives] at this⟩
    · refine ⟨⟨m + 1, by simp [positives]⟩, fun h => ?_⟩
      have : (0 : ℕ) ∈ positives \ {m} := h ▸ Set.mem_univ 0
      simp [positives] at this
  · rintro S (rfl | ⟨m, hm, rfl⟩)
    · exact infinite_positives
    · exact infinite_positives.sdiff (Set.finite_singleton m)

/-- The punctured class has no tell-tale set for `A`: every finite part of `A` lies in some
`A ∖ {m}`. -/
theorem not_txtIdentifiable_puncturedClass : ¬ TxtIdentifiable 0 puncturedClass := by
  intro h
  have hcount := uusClass_puncturedClass.1
  have htt := (txtIdentifiable_zero_iff_tellTale hcount).1 h positives (Or.inl rfl)
  obtain ⟨T, hTfin, hTsub, hT⟩ := htt
  obtain ⟨m, hm1, hmT⟩ : ∃ m, 1 ≤ m ∧ m ∉ T := by
    obtain ⟨b, hb⟩ := hTfin.bddAbove
    exact ⟨b + 1, by omega, fun hmem => by have := hb hmem; omega⟩
  refine hT (positives \ {m}) (Or.inr ⟨m, hm1, rfl⟩) (fun x hx => ⟨hTsub hx, fun hxm => hmT ?_⟩) ?_
  · rw [Set.mem_singleton_iff] at hxm
    exact hxm ▸ hx
  · refine ⟨Set.sdiff_subset, fun hsub => ?_⟩
    have : m ∈ positives \ {m} := hsub (by simpa [positives] using hm1)
    simp at this

/-- **Table 1.** The punctured class is in `CtrGen` and `TxtGen` but not in `TxtId`. -/
theorem puncturedClass_separation :
    puncturedClass ∈ CtrGenClasses ∧ puncturedClass ∈ TxtGenClasses ∧
      puncturedClass ∉ TxtIdClasses :=
  ⟨⟨uusClass_puncturedClass, ctrGeneratable_puncturedClass⟩,
    ⟨uusClass_puncturedClass, txtGeneratable_puncturedClass⟩,
    fun h => not_txtIdentifiable_puncturedClass h.2⟩

/-! ### Augmented supports -/

/-- The augmented class is a UUS class. -/
theorem uusClass_augmentedClass : UUSClass augmentedClass := by
  refine ⟨?_, ?_, fun S hS => evens_infinite.mono (evens_subset_of_mem_augmented hS)⟩
  · refine (Set.countable_singleton evens).union ?_
    refine (Set.countable_range (fun m : ℕ => evens ∪ {2 * m + 1})).mono ?_
    rintro S ⟨m, rfl⟩
    exact ⟨m, rfl⟩
  · rintro S (rfl | ⟨m, rfl⟩)
    · exact ⟨⟨0, by simp [evens]⟩, fun h => by
        have : (1 : ℕ) ∈ evens := h ▸ Set.mem_univ 1
        simp [evens] at this⟩
    · refine ⟨⟨0, Or.inl (by simp [evens])⟩, fun h => ?_⟩
      have : (2 * m + 3 : ℕ) ∈ evens ∪ {2 * m + 1} := h ▸ Set.mem_univ _
      rcases this with h | h
      · obtain ⟨r, hr⟩ : Even (2 * m + 3) := h
        omega
      · simp at h

/-- An odd number is not in `evens`. -/
theorem not_mem_evens_of_odd {n : ℕ} (h : Odd n) : n ∉ evens :=
  fun he => (Nat.not_even_iff_odd.2 h) he

/-- The augmented class is not in `CtrId`: `evens ∪ {1}` and `evens ∪ {3}` have incomparable
supports that do not cover `ℕ` (Corollary 5.4). -/
theorem not_ctrIdentifiable_augmentedClass : ¬ CtrIdentifiable 0 augmentedClass := by
  intro h
  have hiff := (ctrIdentifiable_zero_iff uusClass_augmentedClass.1 uusClass_augmentedClass.2.1).1 h
  have hcover := hiff.2 (evens ∪ {2 * 0 + 1}) (Or.inr ⟨0, rfl⟩) (evens ∪ {2 * 1 + 1})
    (Or.inr ⟨1, rfl⟩)
    (fun hs => by
      have h1 : (1 : ℕ) ∈ evens ∪ {2 * 1 + 1} :=
        hs (show (1 : ℕ) ∈ evens ∪ {2 * 0 + 1} from Or.inr (by simp))
      rcases h1 with h | h
      · exact absurd h (not_mem_evens_of_odd (by decide))
      · simp at h)
    (fun hs => by
      have h3 : (3 : ℕ) ∈ evens ∪ {2 * 0 + 1} :=
        hs (show (3 : ℕ) ∈ evens ∪ {2 * 1 + 1} from Or.inr (by simp))
      rcases h3 with h | h
      · exact absurd h (not_mem_evens_of_odd (by decide))
      · simp at h)
  have h5 : (5 : ℕ) ∈ (evens ∪ {2 * 0 + 1}) ∪ (evens ∪ {2 * 1 + 1}) := hcover.1 ▸ Set.mem_univ 5
  rcases h5 with h | h
  · rcases h with h | h
    · exact absurd h (not_mem_evens_of_odd (by decide))
    · simp at h
  · rcases h with h | h
    · exact absurd h (not_mem_evens_of_odd (by decide))
    · simp at h

/-- **Table 1.** The augmented class is in `CtrGen` but not in `CtrId`. -/
theorem augmentedClass_separation :
    augmentedClass ∈ CtrGenClasses ∧ augmentedClass ∉ CtrIdClasses :=
  ⟨⟨uusClass_augmentedClass, ctrGeneratable_augmentedClass⟩,
    fun h => not_ctrIdentifiable_augmentedClass h.2⟩

/-! ### Non-degeneracy -/

/-- Sanity check: `CtrId` contains a UUS class, so the inclusions above are not about empty
sets. The pair `{ {0} ∪ evens, {0} ∪ odds }` covers `ℕ` and overlaps in `{0}`. -/
theorem ctrIdClasses_nonempty : CtrIdClasses.Nonempty := by
  refine ⟨{hierH 0, hierG 0}, ⟨(Set.toFinite _).countable, ?_, ?_⟩, (hierarchy_example 0).1⟩
  · rintro S (rfl | hS)
    · exact ⟨⟨0, Or.inl (by omega)⟩, fun h => by
        have : (1 : ℕ) ∈ hierH 0 := h ▸ Set.mem_univ 1
        rcases this with h | ⟨r, hr⟩ <;> omega⟩
    · rw [Set.mem_singleton_iff] at hS
      subst hS
      exact ⟨⟨0, Or.inl (by omega)⟩, fun h => by
        have : (2 : ℕ) ∈ hierG 0 := h ▸ Set.mem_univ 2
        rcases this with h | ⟨r, hr⟩ <;> omega⟩
  · rintro S (rfl | hS)
    · exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n)
        (fun a b h => by simpa using h) fun n => Or.inr ⟨n, by ring⟩
    · rw [Set.mem_singleton_iff] at hS
      subst hS
      exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n + 1)
        (fun a b h => by simpa using h) fun n => Or.inr ⟨n, rfl⟩

/-! ### Theorem 6.23 -/

/-- **Theorem 6.23 (the diamond).** On UUS classes over `ℕ`,
`CtrId ⊊ CtrGen ⊊ TxtGen`, `CtrId ⊊ TxtId ⊊ TxtGen`, and `CtrGen` and `TxtId` are
incomparable. Only the inclusion `CtrGen ⊆ TxtGen` uses the Kleinberg and Mullainathan theorem;
every other inclusion, every strictness claim and both halves of the incomparability are proved
outright. -/
theorem diamond (hKM : KleinbergMullainathanTheorem) :
    CtrIdClasses ⊂ CtrGenClasses ∧ CtrGenClasses ⊂ TxtGenClasses ∧
      CtrIdClasses ⊂ TxtIdClasses ∧ TxtIdClasses ⊂ TxtGenClasses ∧
      ¬ CtrGenClasses ⊆ TxtIdClasses ∧ ¬ TxtIdClasses ⊆ CtrGenClasses := by
  obtain ⟨hdTxt, hdGen, hdCtr, hdCG⟩ := disjointPair_separation
  obtain ⟨hpCG, hpTG, hpTxt⟩ := puncturedClass_separation
  obtain ⟨haCG, haCtr⟩ := augmentedClass_separation
  refine ⟨⟨ctrIdClasses_subset_ctrGenClasses, fun h => haCtr (h haCG)⟩,
    ⟨ctrGenClasses_subset_txtGenClasses hKM, fun h => hdCG (h hdGen)⟩,
    ⟨ctrIdClasses_subset_txtIdClasses, fun h => hdCtr (h hdTxt)⟩,
    ⟨txtIdClasses_subset_txtGenClasses, fun h => hpTxt (h hpTG)⟩,
    fun h => hpTxt (h hpCG), fun h => hdCG (h hdTxt)⟩

end LeanInterp.LearningInTheLimit
