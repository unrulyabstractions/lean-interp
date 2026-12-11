import LeanInterp.LearningInTheLimit.Witnesses

/-!
# Concrete classes over the natural numbers

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Remark 6.5, Examples 6.8 and 6.10, and Table 1
(the separating classes of the diamond, Theorem 6.23).

**Plain intuition.** Three small classes over `ℕ` show how the four learning criteria differ.

* The **disjoint pair** `{evens, odds}`. One example names the target, so text generation is easy.
  But the pairs `{2i, 2i+1}` cross both targets, so no contrastive generator can serve both, and
  the contrastive closure dimension is infinite (Remark 6.5).
* The **punctured supports** `A` and `A ∖ {m}`. The sequence of elements of `A` is an eventual
  core, so generation is easy from texts and from pairs (Example 6.8).
* The **augmented supports** `A` and `A ∪ {b_m}`. Every member contains `A`, so `A` is a safe core
  and contrastive generation is easy (Example 6.10).

This file proves the generation memberships. The identification statements of Table 1 are in
`Diamond.lean`.

## Main declarations

* `disjointPair`: `not_ctrGeneratable_disjointPair`, `txtGeneratable_disjointPair`,
  `closureDim_disjointPair`.
* `puncturedClass`: `ctrGeneratable_puncturedClass`, `txtGeneratable_puncturedClass`.
* `augmentedClass`: `ctrGeneratable_augmentedClass`.
* `triple`: Example 6.14, an obstruction of order three: `not_ctrGeneratable_triple`.
-/

namespace LeanInterp.LearningInTheLimit

/-! ### The disjoint pair -/

/-- The disjoint pair: the even numbers and the odd numbers. -/
def disjointPair : Set (Set ℕ) := {{n | Even n}, {n | Odd n}}

/-- The pair `{2i, 2i+1}` crosses both the evens and the odds. -/
theorem pair_mem_gamma_disjointPair (i : ℕ) : s(2 * i, 2 * i + 1) ∈ Gamma disjointPair := by
  intro g hg
  rcases hg with rfl | rfl
  · simp [Crosses]
  · simp [Crosses]

/-- The family `{evens, odds}` is confusable: the pairs `{2i, 2i+1}` cover every number. -/
theorem confusable_disjointPair : Confusable disjointPair := by
  refine ⟨by simp [disjointPair], ⟨_, Or.inl rfl⟩,
    fun t => s(2 * t, 2 * t + 1), pair_mem_gamma_disjointPair, fun x _ => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, x = 2 * t ∨ x = 2 * t + 1 := ⟨x / 2, by omega⟩
  exact ⟨t, by rcases ht with rfl | rfl <;> simp⟩

/-- The evens and the odds have empty common support. -/
theorem sInter_disjointPair : ⋂₀ disjointPair = ∅ := by
  ext x
  simp only [disjointPair, Set.mem_sInter, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h h'
  exact (Nat.not_even_iff_odd.2 h') h

/-- **Table 1, first row.** The disjoint pair is not contrastively generatable
(Proposition 6.13). -/
theorem not_ctrGeneratable_disjointPair : ¬ CtrGeneratable disjointPair := fun h => by
  have := not_ctrGeneratable_of_confusable h subset_rfl confusable_disjointPair
  rw [sInter_disjointPair] at this
  exact this Set.finite_empty

/-- The generator for the disjoint pair from texts: copy the parity of the first example and go
beyond everything seen. -/
def disjointPairGenerator : Generator ℕ :=
  fun l => 2 * (l.foldr max 0 + 1) + (l.headD 0) % 2

/-- **Table 1.** The disjoint pair is generatable from texts: one example names the target. -/
theorem txtGeneratable_disjointPair : TxtGeneratable disjointPair := by
  refine ⟨disjointPairGenerator, fun S hS e he => ?_⟩
  refine ⟨1, fun n hn => ?_⟩
  have hhead : (streamPrefix e n).headD 0 = e 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp [streamPrefix, List.ofFn_succ]
  have h0 : e 0 ∈ S := he ▸ Set.mem_range_self 0
  refine ⟨?_, ?_⟩
  · simp only [disjointPairGenerator, hhead]
    rcases hS with rfl | rfl
    · simp only [Set.mem_ofPred_eq] at h0 ⊢
      rcases h0 with ⟨k, hk⟩
      exact ⟨(streamPrefix e n).foldr max 0 + 1, by omega⟩
    · simp only [Set.mem_ofPred_eq] at h0 ⊢
      rcases h0 with ⟨k, hk⟩
      exact ⟨(streamPrefix e n).foldr max 0 + 1, by omega⟩
  · rw [mem_seenAt_iff]
    rintro ⟨i, hi, hie⟩
    have hmem : e i ∈ streamPrefix e n := (mem_seenAt_iff e n _).2 ⟨i, hi, rfl⟩
    have := le_foldr_max hmem
    simp only [disjointPairGenerator, hhead] at hie
    omega

/-- The pairs `{2i, 2i+1}` for `i < n`. -/
def matchingPairs (n : ℕ) : Finset (Sym2 ℕ) :=
  (Finset.range n).image fun i => s(2 * i, 2 * i + 1)

/-- The matching has exactly `n` pairs. -/
theorem card_matchingPairs (n : ℕ) : (matchingPairs n).card = n := by
  rw [matchingPairs, Finset.card_image_of_injective _ _, Finset.card_range]
  intro i j hij
  simp only [Sym2.eq_iff] at hij
  omega

/-- Both targets cross every pair of the matching, so the version space is the whole class. -/
theorem versionSpace_matching (n : ℕ) :
    versionSpace disjointPair (matchingPairs n : Set (Sym2 ℕ)) = disjointPair := by
  ext g
  refine ⟨fun h => h.1, fun hg => ⟨hg, fun p hp => ?_⟩⟩
  simp only [matchingPairs, Finset.coe_image, Finset.coe_range, Set.mem_image,
    Set.mem_Iio] at hp
  obtain ⟨i, -, rfl⟩ := hp
  exact pair_mem_gamma_disjointPair i g hg

/-- Every matching is a hollow set for the disjoint pair: the closure `evens ∩ odds` is empty. -/
theorem hollow_matching (n : ℕ) : Hollow disjointPair (matchingPairs n) := by
  have hV := versionSpace_matching n
  refine ⟨by rw [hV]; exact ⟨_, Or.inl rfl⟩, ?_⟩
  rw [edgeClosure_eq (by rw [hV]; exact ⟨_, Or.inl rfl⟩), hV, sInter_disjointPair]
  exact Set.empty_subset _

/-- **Remark 6.5.** The disjoint pair has infinite contrastive closure dimension, although its
positive-data closure dimension is `0`. -/
theorem closureDim_disjointPair : closureDim disjointPair = ⊤ := by
  by_contra h
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 h
  have := card_le_closureDim (hollow_matching (d + 1))
  rw [card_matchingPairs, ← hd] at this
  have : d + 1 ≤ d := by exact_mod_cast this
  omega

/-- The disjoint pair is not uniformly contrastively generatable (Theorem 6.4 with
Remark 6.5). -/
theorem not_uniformlyCtrGeneratable_disjointPair : ¬ UniformlyCtrGeneratable disjointPair := by
  intro h
  have := closureDim_lt_top_iff.2 h
  rw [closureDim_disjointPair] at this
  exact lt_irrefl _ this

/-! ### Punctured supports (Example 6.8) -/

/-- The set `A` of positive numbers, which misses `0`. -/
def positives : Set ℕ := {n | 1 ≤ n}

/-- **Example 6.8, punctured supports**: `A = {1, 2, …}` together with each `A ∖ {m}`. -/
def puncturedClass : Set (Set ℕ) := {positives} ∪ {S | ∃ m, 1 ≤ m ∧ S = positives \ {m}}

/-- The sequence `m ↦ m + 1` is an eventual core of the punctured class. -/
theorem eventualCore_puncturedClass : IsEventualCore puncturedClass (fun m => m + 1) := by
  refine ⟨fun a b h => by simpa using h, ?_⟩
  rintro S (rfl | ⟨k, hk, rfl⟩)
  · simp [positives]
  · refine (Set.finite_singleton (k - 1)).subset fun m hm => ?_
    simp only [positives, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_and,
      not_not] at hm
    simp only [Set.mem_singleton_iff]
    have := hm (by omega)
    omega

/-- **Table 1.** The punctured class is contrastively generatable (Proposition 6.12). -/
theorem ctrGeneratable_puncturedClass : CtrGeneratable puncturedClass :=
  ctrGeneratable_of_eventualCore eventualCore_puncturedClass

/-- The punctured class is also generatable from texts. -/
theorem txtGeneratable_puncturedClass : TxtGeneratable puncturedClass :=
  txtGeneratable_of_eventualCore eventualCore_puncturedClass

/-! ### Augmented supports (Example 6.10) -/

/-- The even numbers, the common core of the augmented class. -/
def evens : Set ℕ := {n | Even n}

/-- **Example 6.10, augmented supports**: the evens together with `evens ∪ {2m+1}` for each `m`. -/
def augmentedClass : Set (Set ℕ) := {evens} ∪ {S | ∃ m, S = evens ∪ {2 * m + 1}}

/-- Every member of the augmented class contains the evens. -/
theorem evens_subset_of_mem_augmented {S : Set ℕ} (hS : S ∈ augmentedClass) : evens ⊆ S := by
  rcases hS with rfl | ⟨m, rfl⟩
  · exact subset_rfl
  · exact Set.subset_union_left

/-- The evens are infinite. -/
theorem evens_infinite : evens.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n) (fun a b h => by simpa using h)
    fun n => ⟨n, by ring⟩

/-- **Table 1.** The augmented class is contrastively generatable: the evens are a safe core
(Proposition 6.9). -/
theorem ctrGeneratable_augmentedClass : CtrGeneratable augmentedClass := by
  refine ctrGeneratable_of_safeCore fun S hS P hP => ⟨0, ?_⟩
  have hcross := (isCtrPresentation_zero_iff.1 hP).1
  have hSV : S ∈ versionSpace augmentedClass (listPairs (streamPrefix P 0)) :=
    ⟨hS, fun p hp => by
      obtain ⟨t, ht, _⟩ := (mem_listPairs_streamPrefix P 0 p).1 hp
      omega⟩
  unfold safeSet
  rw [edgeClosure_eq ⟨S, hSV⟩]
  refine evens_infinite.mono (Set.subset_sInter fun g hg => ?_)
  exact evens_subset_of_mem_augmented hg.1

/-! ### Example 6.14: an obstruction of order three -/

/-- Support of the first hypothesis of Example 6.14: residues `0, 3, 4` modulo `6`. The six
residues are the six cells with patterns `100, 010, 001, 110, 101, 011`. -/
def tri1 : Set ℕ := {n | n % 6 = 0 ∨ n % 6 = 3 ∨ n % 6 = 4}

/-- Support of the second hypothesis of Example 6.14: residues `1, 3, 5`. -/
def tri2 : Set ℕ := {n | n % 6 = 1 ∨ n % 6 = 3 ∨ n % 6 = 5}

/-- Support of the third hypothesis of Example 6.14: residues `2, 4, 5`. -/
def tri3 : Set ℕ := {n | n % 6 = 2 ∨ n % 6 = 4 ∨ n % 6 = 5}

/-- The three hypotheses of Example 6.14. Every pairwise intersection is infinite, but the triple
intersection is empty and the family is confusable. -/
def triple : Set (Set ℕ) := {tri1, tri2, tri3}

/-- The pair `{6j + r, 6j + 5 - r}` with `r < 3` joins antipodal cells, so it crosses all three
hypotheses. -/
def triplePair (t : ℕ) : Sym2 ℕ := s(6 * (t / 3) + t % 3, 6 * (t / 3) + 5 - t % 3)

/-- The three hypotheses of Example 6.14 are confusable. -/
theorem confusable_triple : Confusable triple := by
  refine ⟨by simp [triple], ⟨_, Or.inl rfl⟩, triplePair, fun t g hg => ?_, fun x _ => ?_⟩
  · rcases hg with rfl | rfl | rfl <;> simp only [triplePair, crosses_mk, tri1, tri2, tri3,
      Set.mem_ofPred_eq] <;> omega
  · refine ⟨3 * (x / 6) + min (x % 6) (5 - x % 6), ?_⟩
    simp only [triplePair, Sym2.mem_iff]
    omega

/-- The triple intersection of the supports is empty. -/
theorem sInter_triple : ⋂₀ triple = ∅ := by
  ext x
  simp only [triple, Set.mem_sInter, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, tri1, tri2, tri3, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false]
  omega

/-- **Example 6.14.** The triple is not contrastively generatable (Proposition 6.13). -/
theorem not_ctrGeneratable_triple : ¬ CtrGeneratable triple := fun h => by
  have := not_ctrGeneratable_of_confusable h subset_rfl confusable_triple
  rw [sInter_triple] at this
  exact this Set.finite_empty

/-- Every pairwise intersection of the three supports is infinite, so pairwise analysis does not
detect the obstruction. -/
theorem triple_pairwise_infinite :
    (tri1 ∩ tri2).Infinite ∧ (tri1 ∩ tri3).Infinite ∧ (tri2 ∩ tri3).Infinite := by
  refine ⟨?_, ?_, ?_⟩
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 6 * n + 3)
      (fun a b h => by simpa using h) fun n => ⟨?_, ?_⟩
    · change (6 * n + 3) % 6 = 0 ∨ (6 * n + 3) % 6 = 3 ∨ (6 * n + 3) % 6 = 4
      omega
    · change (6 * n + 3) % 6 = 1 ∨ (6 * n + 3) % 6 = 3 ∨ (6 * n + 3) % 6 = 5
      omega
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 6 * n + 4)
      (fun a b h => by simpa using h) fun n => ⟨?_, ?_⟩
    · change (6 * n + 4) % 6 = 0 ∨ (6 * n + 4) % 6 = 3 ∨ (6 * n + 4) % 6 = 4
      omega
    · change (6 * n + 4) % 6 = 2 ∨ (6 * n + 4) % 6 = 4 ∨ (6 * n + 4) % 6 = 5
      omega
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 6 * n + 5)
      (fun a b h => by simpa using h) fun n => ⟨?_, ?_⟩
    · change (6 * n + 5) % 6 = 1 ∨ (6 * n + 5) % 6 = 3 ∨ (6 * n + 5) % 6 = 5
      omega
    · change (6 * n + 5) % 6 = 2 ∨ (6 * n + 5) % 6 = 4 ∨ (6 * n + 5) % 6 = 5
      omega

end LeanInterp.LearningInTheLimit
