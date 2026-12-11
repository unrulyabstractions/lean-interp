import LeanInterp.LearningInTheLimit.NecessityTellTale

/-!
# Theorem 5.2 and its corollaries

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Section 5.2 (Theorem 5.2, Corollaries 5.4, 5.5, 5.7).

**Plain intuition.** A countable class of proper nontrivial hypotheses is identifiable from
`k`-corrupted contrastive presentations exactly when (I) incomparable members cover the domain
and share at least `2k + 1` points, and (II) every member has a finite set of points that every
member strictly below it misses at least `2k + 1` times. For an unknown finite budget the two
conditions become: incomparable members cover the domain and share infinitely many points, and
no support contains another. For `k = 0` condition (II) is Angluin's tell-tale condition, so
contrastive identification is text identification plus an overlap condition.

## Main declarations

* `ctrIdentifiable_iff_robust`: Theorem 5.2 for every finite `k`.
* `finCtrIdentifiable_iff`: Theorem 5.2 for `k = Fin`.
* `ctrIdentifiable_zero_iff`: Corollary 5.4, (i) iff (iii).
* `ctrIdentifiable_subset_txtIdentifiable`, `evens_odds_separation`: Corollary 5.5.
* `hierarchy_example`: the strict budget hierarchy of Corollary 5.7, one class per budget.
-/

namespace LeanInterp.LearningInTheLimit

variable {X : Type*}

/-- **Theorem 5.2, finite budgets.** -/
theorem ctrIdentifiable_iff_robust [Countable X] {C : Set (Set X)} (hCc : C.Countable)
    (hC : ProperClass C) (k : ℕ) :
    CtrIdentifiable k C ↔ IncomparableOverlap k C ∧ RobustTellTale k C :=
  ⟨fun h => ⟨incomparableOverlap_of_ctrIdentifiable hC h,
      robustTellTale_of_ctrIdentifiable hC h⟩,
    fun h => ctrIdentifiable_of_robust hCc hC h.1 h.2⟩

/-- **Theorem 5.2, unknown finite budget (`k = Fin`).** -/
theorem finCtrIdentifiable_iff [Countable X] {C : Set (Set X)} (hCc : C.Countable)
    (hC : ProperClass C) :
    FinCtrIdentifiable C ↔ IncomparableOverlapFin C ∧ NoNesting C :=
  ⟨fun h => ⟨incomparableOverlapFin_of_fin hC h, noNesting_of_fin hC h⟩,
    fun h => finCtrIdentifiable_of_robust hCc h.1 h.2 hC⟩

/-! ### Budget zero: Angluin's condition -/

/-- At budget `0`, a robust tell-tale set is exactly an Angluin tell-tale set. -/
theorem robustTellTale_zero_iff {C : Set (Set X)} : RobustTellTale 0 C ↔ TellTale C := by
  constructor
  · intro h g hg
    obtain ⟨T, hT, hf⟩ := h g hg
    refine ⟨T, T.finite_toSet, hT, fun f hf' hTf hfg => ?_⟩
    have := hf f hf' hfg
    rw [Set.sdiff_eq_empty.2 hTf] at this
    simp at this
  · intro h g hg
    obtain ⟨T, hTfin, hTg, hTf⟩ := h g hg
    refine ⟨hTfin.toFinset, by simpa using hTg, fun f hf hfg => ?_⟩
    have hnot : ¬ (hTfin.toFinset : Set X) ⊆ f := fun hsub =>
      hTf f hf (by simpa using hsub) hfg
    have : ((hTfin.toFinset : Set X) \ f).Nonempty := by
      rw [← Set.ne_empty_iff_nonempty, Ne, Set.sdiff_eq_empty]
      exact hnot
    simpa using Set.one_le_encard_iff_nonempty.2 this

/-- At budget `0`, condition (I) says that incomparable members form an overlapping cover. -/
theorem incomparableOverlap_zero_iff {C : Set (Set X)} :
    IncomparableOverlap 0 C ↔ ∀ h ∈ C, ∀ g ∈ C, ¬ h ⊆ g → ¬ g ⊆ h →
      h ∪ g = Set.univ ∧ (h ∩ g).Nonempty := by
  unfold IncomparableOverlap
  refine forall₄_congr fun h _ g _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [and_congr_right_iff]
  intro _
  simp

/-- **Corollary 5.4, (i) iff (iii).** A countable class of proper nontrivial hypotheses is
identifiable from clean contrastive presentations exactly when it is identifiable from texts and
any two members with incomparable supports form an overlapping cover. -/
theorem ctrIdentifiable_zero_iff [Countable X] {C : Set (Set X)} (hCc : C.Countable)
    (hC : ProperClass C) :
    CtrIdentifiable 0 C ↔ TxtIdentifiable 0 C ∧ ∀ h ∈ C, ∀ g ∈ C, ¬ h ⊆ g → ¬ g ⊆ h →
      h ∪ g = Set.univ ∧ (h ∩ g).Nonempty := by
  rw [ctrIdentifiable_iff_robust hCc hC, incomparableOverlap_zero_iff, robustTellTale_zero_iff,
    txtIdentifiable_zero_iff_tellTale hCc]
  exact and_comm

/-- **Corollary 5.5, inclusion.** `CtrId ⊆ TxtId` on countable classes of proper nontrivial
hypotheses. -/
theorem ctrIdentifiable_subset_txtIdentifiable [Countable X] {C : Set (Set X)}
    (hCc : C.Countable) (hC : ProperClass C) (h : CtrIdentifiable 0 C) : TxtIdentifiable 0 C :=
  ((ctrIdentifiable_zero_iff hCc hC).1 h).1

/-- **Corollary 5.5, strictness.** The evens and the odds are identifiable from texts, but not
from contrastive presentations: their supports are disjoint, so the pairs `{2i, 2i + 1}` present
both. -/
theorem evens_odds_separation :
    TxtIdentifiable 0 ({{n : ℕ | Even n}, {n : ℕ | Odd n}} : Set (Set ℕ)) ∧
      ¬ CtrIdentifiable 0 ({{n : ℕ | Even n}, {n : ℕ | Odd n}} : Set (Set ℕ)) := by
  have hproper : ProperClass ({{n : ℕ | Even n}, {n : ℕ | Odd n}} : Set (Set ℕ)) := by
    intro S hS
    rcases hS with rfl | hS
    · exact ⟨⟨0, by decide⟩, fun h => by
        have : (1 : ℕ) ∈ {n : ℕ | Even n} := h ▸ Set.mem_univ 1
        exact absurd this (by decide)⟩
    · rw [Set.mem_singleton_iff] at hS
      subst hS
      exact ⟨⟨1, by decide⟩, fun h => by
        have : (0 : ℕ) ∈ {n : ℕ | Odd n} := h ▸ Set.mem_univ 0
        exact absurd this (by decide)⟩
  refine ⟨(txtIdentifiable_zero_iff_tellTale (Set.toFinite _).countable).2 tellTale_evens_odds,
    fun h => ?_⟩
  have hI := (incomparableOverlap_of_ctrIdentifiable hproper h) {n | Even n} (Set.mem_insert _ _)
    {n | Odd n} (Set.mem_insert_of_mem _ rfl)
    (fun hs => by
      have : (0 : ℕ) ∈ {n : ℕ | Odd n} := hs (by decide : (0 : ℕ) ∈ {n : ℕ | Even n})
      exact absurd this (by decide))
    (fun hs => by
      have : (1 : ℕ) ∈ {n : ℕ | Even n} := hs (by decide : (1 : ℕ) ∈ {n : ℕ | Odd n})
      exact absurd this (by decide))
  have hempty : ({n : ℕ | Even n} ∩ {n | Odd n}) = ∅ := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun he ho => (Nat.not_even_iff_odd.2 ho) he
  rw [hempty, Set.encard_empty] at hI
  have := hI.2
  simp at this

/-! ### The budget hierarchy (Corollary 5.7) -/

/-- The first of two hypotheses over `ℕ` that cover `ℕ` and share exactly the first `2k + 1`
numbers: the first `2k + 1` numbers together with the even numbers. -/
def hierH (k : ℕ) : Set ℕ := {n | n < 2 * k + 1 ∨ Even n}

/-- The second hypothesis: the first `2k + 1` numbers together with the odd numbers. -/
def hierG (k : ℕ) : Set ℕ := {n | n < 2 * k + 1 ∨ Odd n}

/-- The two hierarchy supports cover the whole domain. -/
theorem hierH_union_hierG (k : ℕ) : hierH k ∪ hierG k = Set.univ := by
  ext n
  simp only [hierH, hierG, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rcases Nat.even_or_odd n with h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inr h)

/-- The two hierarchy supports share exactly the first `2k + 1` points. -/
theorem hierH_inter_hierG (k : ℕ) : hierH k ∩ hierG k = ↑(Finset.range (2 * k + 1)) := by
  ext n
  simp only [hierH, hierG, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact h1
    · exact h1
    · exact h2
    · exact absurd h1 (Nat.not_even_iff_odd.2 h2)
  · intro h
    exact ⟨Or.inl h, Or.inl h⟩

/-- **Corollary 5.7, one class per budget.** The pair `{hierH k, hierG k}` is identifiable at
budget `k` but not at budget `k + 1`, so `(k + 1)-CtrId ⊊ k-CtrId`. -/
theorem hierarchy_example (k : ℕ) :
    CtrIdentifiable k ({hierH k, hierG k} : Set (Set ℕ)) ∧
      ¬ CtrIdentifiable (k + 1) ({hierH k, hierG k} : Set (Set ℕ)) := by
  have hne : hierH k ≠ hierG k := fun e => by
    have : (2 * k + 2 : ℕ) ∈ hierH k := Or.inr ⟨k + 1, by ring⟩
    rw [e] at this
    rcases this with h | h
    · omega
    · obtain ⟨r, hr⟩ := h
      omega
  have h0 : (hierH k).Nonempty := ⟨0, Or.inl (by omega)⟩
  have g0 : (hierG k).Nonempty := ⟨0, Or.inl (by omega)⟩
  have h1 : hierH k ≠ Set.univ := fun e => by
    have : (2 * k + 1 : ℕ) ∈ hierH k := e ▸ Set.mem_univ _
    rcases this with h | ⟨r, hr⟩
    · omega
    · omega
  have g1 : hierG k ≠ Set.univ := fun e => by
    have : (2 * k + 2 : ℕ) ∈ hierG k := e ▸ Set.mem_univ _
    rcases this with h | ⟨r, hr⟩
    · omega
    · omega
  have hjd : (jointDefect (hierH k) (hierG k)).encard = ((2 * k + 1 : ℕ) : ℕ∞) := by
    have hdef := defect_formula_cover (hierH_union_hierG k) h1 g1
    rw [jointDefect_eq_union, hdef.1, hdef.2, Set.union_self, hierH_inter_hierG,
      Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  constructor
  · rw [ctrIdentifiable_pair_iff hne h0 h1 g0 g1, hjd]
  · rw [ctrIdentifiable_pair_iff hne h0 h1 g0 g1, hjd]
    intro h
    have : 2 * (k + 1) + 1 ≤ 2 * k + 1 := by exact_mod_cast h
    omega

end LeanInterp.LearningInTheLimit
