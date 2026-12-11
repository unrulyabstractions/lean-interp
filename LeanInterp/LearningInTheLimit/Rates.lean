import LeanInterp.LearningInTheLimit.Criteria

/-!
# Corruption at a rate: no unbounded budget

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Section 7.4 (Definition 7.9, Proposition 7.10).

**Plain intuition.** Allow infinitely many corrupt pairs, as long as the number among the first `n`
pairs is at most `φ n`, where the **rate** `φ` is nondecreasing. If `φ` is unbounded, however
slowly it grows, an adversary can hide a presentation of one hypothesis among the corrupt pairs of
a presentation of another. It spends almost every round on one uninformative pair that is valid for
both, and places the informative pairs of the two hypotheses at ever sparser positions. Any two
distinct hypotheses then share a presentation, and no learner can separate them.

## Main declarations

* `IsRateCorrupted φ S P`: Definition 7.9.
* `exists_commonCrossing`: two distinct proper nontrivial sets have a pair valid for both
  (Lemma 4.4(a)).
* `exists_rateCorrupted_shared`: Proposition 7.10, the shared presentation.
* `not_identifiable_of_unbounded_rate`: no class with two members is identifiable at an unbounded
  rate.
-/

namespace LeanInterp.LearningInTheLimit

variable {X : Type*}

/-- **Definition 7.9.** `P` is a **`φ`-corrupted contrastive presentation** of `S`: among the
first `n` pairs at most `φ n` do not cross `S`, and the honest pairs alone cover `S`. -/
structure IsRateCorrupted (φ : ℕ → ℕ) (S : Set X) (P : ℕ → Sym2 X) : Prop where
  /-- At most `φ n` of the first `n` pairs are corrupt. -/
  corrupt_le : ∀ n, {t | t < n ∧ ¬ Crosses S (P t)}.encard ≤ φ n
  /-- Every positive lies in some honest pair. -/
  honest_covers : ∀ x ∈ S, ∃ t, Crosses S (P t) ∧ x ∈ P t

/-- **Lemma 4.4(a).** Two nonempty proper subsets of the domain have a pair of points that crosses
both. (The paper states it for distinct sets, but distinctness is not used.) -/
theorem exists_commonCrossing {h g : Set X} (h0 : h.Nonempty) (h1 : h ≠ Set.univ)
    (g0 : g.Nonempty) (g1 : g ≠ Set.univ) :
    ∃ x y, (x ∈ h ↔ y ∉ h) ∧ (x ∈ g ↔ y ∉ g) := by
  by_contra H
  have key : ∀ x y, (x ∈ h ↔ y ∉ h) → (x ∈ g ↔ y ∉ g) → False := fun x y a b => H ⟨x, y, a, b⟩
  by_cases hc : ∃ x, x ∈ h ∧ x ∈ g
  · obtain ⟨x, hxh, hxg⟩ := hc
    have hcover : ∀ y, y ∈ h ∨ y ∈ g := fun y => by
      by_contra hy
      exact key x y (by tauto) (by tauto)
    by_cases hr : ∃ y, y ∈ h ∧ y ∉ g
    · obtain ⟨y, hyh, hyg⟩ := hr
      have hgh : ∀ z, z ∈ g → z ∈ h := fun z hz => by
        by_contra hzh
        exact key y z (by tauto) (by tauto)
      exact h1 (Set.eq_univ_of_forall fun w => (hcover w).elim id (hgh w))
    · push Not at hr
      exact g1 (Set.eq_univ_of_forall fun w => (hcover w).elim (hr w) id)
  · obtain ⟨a, ha⟩ := h0
    obtain ⟨b, hb⟩ := g0
    have hag : a ∉ g := fun h' => hc ⟨a, ha, h'⟩
    have hbh : b ∉ h := fun h' => hc ⟨b, h', hb⟩
    exact key a b (by tauto) (by tauto)

/-- A clean contrastive presentation of a nonempty proper subset `S` of a countable domain
exists: pair each positive with one fixed negative. -/
theorem exists_cleanPresentation [Countable X] {S : Set X} (h0 : S.Nonempty)
    (h1 : S ≠ Set.univ) : ∃ a : ℕ → Sym2 X, (∀ i, Crosses S (a i)) ∧ Covers a S := by
  obtain ⟨y, hy⟩ : ∃ y, y ∉ S := by
    by_contra hn
    push Not at hn
    exact h1 (Set.eq_univ_of_forall hn)
  obtain ⟨f, hf⟩ := (Set.to_countable S).exists_eq_range h0
  refine ⟨fun i => s(f i, y), fun i => ?_, fun x hx => ?_⟩
  · have : f i ∈ S := hf ▸ Set.mem_range_self i
    simp [this, hy]
  · obtain ⟨i, rfl⟩ := hf ▸ hx
    exact ⟨i, Sym2.mem_mk_left _ _⟩

/-- Sparse positions for the informative pairs: a strictly increasing sequence `pos` such that
`pos j` has already allowed `j + 1` corrupt pairs. They exist exactly because `φ` is unbounded. -/
theorem exists_sparse_positions {φ : ℕ → ℕ} (hmono : Monotone φ) (hunb : ∀ M, ∃ n, M ≤ φ n) :
    ∃ pos : ℕ → ℕ, StrictMono pos ∧ ∀ j, j + 1 ≤ φ (pos j) := by
  have hex : ∀ m j, ∃ t, m < t ∧ j ≤ φ t := fun m j => by
    obtain ⟨n, hn⟩ := hunb j
    exact ⟨max n (m + 1), lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _),
      hn.trans (hmono (le_max_left _ _))⟩
  choose g hg1 hg2 using hex
  let pos : ℕ → ℕ := fun j => Nat.rec (g 0 1) (fun k p => g p (k + 2)) j
  have hs : ∀ k, pos (k + 1) = g (pos k) (k + 2) := fun k => rfl
  refine ⟨pos, strictMono_nat_of_lt_succ fun k => ?_, fun j => ?_⟩
  · rw [hs]
    exact hg1 _ _
  · cases j with
    | zero => exact hg2 0 1
    | succ k =>
      rw [hs]
      exact hg2 _ _

/-- If every pair outside the sparse positions crosses `S`, then at most `φ n` of the first `n`
pairs are corrupt. -/
theorem corrupt_count_le {φ : ℕ → ℕ} (hmono : Monotone φ) {pos : ℕ → ℕ}
    (hφ : ∀ j, j + 1 ≤ φ (pos j)) {S : Set X} {P : ℕ → Sym2 X}
    (hP : ∀ t, t ∉ Set.range pos → Crosses S (P t)) (n : ℕ) :
    {t | t < n ∧ ¬ Crosses S (P t)}.encard ≤ φ n := by
  have hsub : {t | t < n ∧ ¬ Crosses S (P t)} ⊆ pos '' Set.Iio (φ n) := by
    rintro t ⟨htn, hc⟩
    by_cases hr : t ∈ Set.range pos
    · obtain ⟨j, rfl⟩ := hr
      refine ⟨j, ?_, rfl⟩
      have h1 := hφ j
      have h2 := hmono htn.le
      exact lt_of_lt_of_le (Nat.lt_of_succ_le h1) h2
    · exact absurd (hP t hr) hc
  calc _ ≤ (pos '' Set.Iio (φ n)).encard := Set.encard_le_encard hsub
    _ ≤ (Set.Iio (φ n)).encard := Set.encard_image_le _ _
    _ = φ n := by
      rw [← Finset.coe_range, Set.encard_coe_eq_coe_finsetCard]
      simp

/-- **Proposition 7.10, shared presentation.** If the rate `φ` is nondecreasing and unbounded, any
two nonempty proper subsets of a countable domain have a common `φ`-corrupted presentation. The
stream repeats a pair valid for both, and interleaves the clean presentations of the two sets at
the sparse positions. -/
theorem exists_rateCorrupted_shared [Countable X] {φ : ℕ → ℕ} (hmono : Monotone φ)
    (hunb : ∀ M, ∃ n, M ≤ φ n) {h g : Set X} (h0 : h.Nonempty) (h1 : h ≠ Set.univ)
    (g0 : g.Nonempty) (g1 : g ≠ Set.univ) :
    ∃ P : ℕ → Sym2 X, IsRateCorrupted φ h P ∧ IsRateCorrupted φ g P := by
  classical
  obtain ⟨pos, hpos, hφ⟩ := exists_sparse_positions hmono hunb
  obtain ⟨x, y, hx, hy⟩ := exists_commonCrossing h0 h1 g0 g1
  obtain ⟨a, ha, hac⟩ := exists_cleanPresentation h0 h1
  obtain ⟨b, hb, hbc⟩ := exists_cleanPresentation g0 g1
  let Q : ℕ → Sym2 X := fun j => if Even j then a (j / 2) else b (j / 2)
  let P : ℕ → Sym2 X := fun t => if hj : ∃ j, pos j = t then Q hj.choose else s(x, y)
  have hP : ∀ j, P (pos j) = Q j := fun j => by
    have hj : ∃ j', pos j' = pos j := ⟨j, rfl⟩
    simp only [P, hj, ↓reduceDIte]
    rw [hpos.injective hj.choose_spec]
  have hP' : ∀ t, t ∉ Set.range pos → P t = s(x, y) := fun t ht => by
    have : ¬ ∃ j, pos j = t := fun ⟨j, hj⟩ => ht ⟨j, hj⟩
    simp [P, this]
  have hQe : ∀ i, Q (2 * i) = a i := fun i => by simp [Q]
  have hQo : ∀ i, Q (2 * i + 1) = b i := fun i => by simp [Q, Nat.add_div]
  refine ⟨P, ⟨corrupt_count_le hmono hφ fun t ht => ?_, fun z hz => ?_⟩,
    ⟨corrupt_count_le hmono hφ fun t ht => ?_, fun z hz => ?_⟩⟩
  · rw [hP' t ht]; exact hx
  · obtain ⟨i, hi⟩ := hac z hz
    exact ⟨pos (2 * i), by rw [hP, hQe]; exact ha i, by rw [hP, hQe]; exact hi⟩
  · rw [hP' t ht]; exact hy
  · obtain ⟨i, hi⟩ := hbc z hz
    exact ⟨pos (2 * i + 1), by rw [hP, hQo]; exact hb i, by rw [hP, hQo]; exact hi⟩

/-- **Proposition 7.10 (no unbounded budget).** Over a countable domain, no class containing two
distinct nonempty proper hypotheses is identifiable from `φ`-corrupted contrastive presentations
when `φ` is nondecreasing and unbounded. -/
theorem not_identifiable_of_unbounded_rate [Countable X] {φ : ℕ → ℕ} (hmono : Monotone φ)
    (hunb : ∀ M, ∃ n, M ≤ φ n) {C : Set (Set X)} {h g : Set X} (hC : h ∈ C) (gC : g ∈ C)
    (hne : h ≠ g) (h0 : h.Nonempty) (h1 : h ≠ Set.univ) (g0 : g.Nonempty) (g1 : g ≠ Set.univ) :
    ¬ IdentifiableIn (O := Sym2 X) (IsRateCorrupted φ) C := by
  obtain ⟨P, hPh, hPg⟩ := exists_rateCorrupted_shared hmono hunb h0 h1 g0 g1
  exact not_identifiable_of_shared hC gC hne P hPh hPg

/-- Sanity check: the rate `φ n = n` (a corrupt fraction that never shrinks) is covered, so on
`ℕ` the evens and the odds cannot be separated at that rate. -/
theorem evens_odds_not_identifiable_at_linear_rate :
    ¬ IdentifiableIn (O := Sym2 ℕ) (IsRateCorrupted id)
      ({{n : ℕ | Even n}, {n : ℕ | Odd n}} : Set (Set ℕ)) := by
  refine not_identifiable_of_unbounded_rate (φ := id) monotone_id (fun M => ⟨M, le_rfl⟩)
    (h := {n : ℕ | Even n}) (g := {n : ℕ | Odd n}) (Or.inl rfl) (Or.inr rfl) ?_ ⟨0, by simp⟩ ?_
    ⟨1, by simp⟩ ?_
  · intro h
    have := congrArg (fun U => (0 : ℕ) ∈ U) h
    simp at this
  · intro h
    have := congrArg (fun U => (1 : ℕ) ∈ U) h
    simp at this
  · intro h
    have := congrArg (fun U => (0 : ℕ) ∈ U) h
    simp at this

end LeanInterp.LearningInTheLimit
