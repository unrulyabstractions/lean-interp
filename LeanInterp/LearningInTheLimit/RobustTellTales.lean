import LeanInterp.LearningInTheLimit.Closure
import LeanInterp.LearningInTheLimit.TwoHypotheses

/-!
# Identification of classes under corruption (Theorem 5.2)

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Section 5.2.

**Plain intuition.** A class is identifiable at budget `k` exactly when two conditions hold.
(I) Any two members with incomparable supports cover the domain and share at least `2k + 1`
points. (II) Every member `g` has a finite **robust tell-tale set**: every member strictly below
`g` misses at least `2k + 1` of its points. For `k = 0` condition (II) is Angluin's tell-tale
condition. The learner outputs the first member in a fixed enumeration whose tell-tale set has
appeared and that has at most `k` violations.

## What is proved here

* Necessity of (I) at every finite budget, and necessity of (I) and (II) at the unknown budget
  `Fin` (`incomparableOverlap_of_ctrIdentifiable`, `incomparableOverlapFin_of_fin`,
  `noNesting_of_fin`).
* Sufficiency of (I) and (II) at every finite budget (`ctrIdentifiable_of_robust`).

The two necessity directions are in `NecessityTellTale.lean` and `FinIdentification.lean`.
-/

namespace LeanInterp.LearningInTheLimit

variable {X : Type*}

/-- Every member of the class is nonempty and not the whole domain (proper nontrivial). -/
def ProperClass (C : Set (Set X)) : Prop := ∀ S ∈ C, S.Nonempty ∧ S ≠ Set.univ

/-- **Condition (I) of Theorem 5.2, finite budget `k`.** Any two members with incomparable
supports cover the domain and share at least `2k + 1` points. -/
def IncomparableOverlap (k : ℕ) (C : Set (Set X)) : Prop :=
  ∀ h ∈ C, ∀ g ∈ C, ¬ h ⊆ g → ¬ g ⊆ h →
    h ∪ g = Set.univ ∧ ((2 * k + 1 : ℕ) : ℕ∞) ≤ (h ∩ g).encard

/-- **Condition (II) of Theorem 5.2, finite budget `k`.** Every member `g` has a finite
tell-tale set `T ⊆ g` such that every member strictly below `g` misses at least `2k + 1` points
of `T`. -/
def RobustTellTale (k : ℕ) (C : Set (Set X)) : Prop :=
  ∀ g ∈ C, ∃ T : Finset X, (T : Set X) ⊆ g ∧
    ∀ f ∈ C, f ⊂ g → ((2 * k + 1 : ℕ) : ℕ∞) ≤ ((T : Set X) \ f).encard

/-- **Condition (I) of Theorem 5.2, unknown budget `Fin`.** Any two members with incomparable
supports cover the domain and share infinitely many points. -/
def IncomparableOverlapFin (C : Set (Set X)) : Prop :=
  ∀ h ∈ C, ∀ g ∈ C, ¬ h ⊆ g → ¬ g ⊆ h → h ∪ g = Set.univ ∧ (h ∩ g).Infinite

/-- **Condition (II) of Theorem 5.2, unknown budget `Fin`.** No support strictly contains
another. -/
def NoNesting (C : Set (Set X)) : Prop := ∀ f ∈ C, ∀ g ∈ C, ¬ f ⊂ g

/-- The class `{h, g}` lies inside `C`. -/
theorem pair_subset {C : Set (Set X)} {h g : Set X} (hh : h ∈ C) (hg : g ∈ C) :
    ({h, g} : Set (Set X)) ⊆ C := by
  intro S hS
  rcases hS with rfl | hS
  · exact hh
  · exact (Set.mem_singleton_iff.1 hS) ▸ hg

/-! ### Necessity -/

/-- **Theorem 5.2, necessity of (I) for finite `k`.** -/
theorem incomparableOverlap_of_ctrIdentifiable [Countable X] {C : Set (Set X)} {k : ℕ}
    (hC : ProperClass C) (hid : CtrIdentifiable k C) : IncomparableOverlap k C := by
  intro h hh g hg n1 n2
  have hne : h ≠ g := fun e => n1 (e ▸ subset_rfl)
  have hpair := IdentifiableIn.mono hid (pair_subset hh hg)
  have hjd := (ctrIdentifiable_pair_iff hne (hC h hh).1 (hC h hh).2 (hC g hg).1 (hC g hg).2 k).1
    hpair
  by_cases hc : h ∪ g = Set.univ
  · refine ⟨hc, ?_⟩
    have hdef := defect_formula_cover hc (hC h hh).2 (hC g hg).2
    rwa [jointDefect_eq_union, hdef.1, hdef.2, Set.union_self] at hjd
  · exfalso
    have hdef := defect_formula_none n1 n2 hc
    rw [jointDefect_eq_union, hdef.1, hdef.2, Set.union_self, Set.encard_empty] at hjd
    simp at hjd

/-- **Theorem 5.2, necessity of (II) for `k = Fin`.** No support contains another. -/
theorem noNesting_of_fin [Countable X] {C : Set (Set X)} (hC : ProperClass C)
    (hid : FinCtrIdentifiable C) : NoNesting C := by
  intro f hf g hg hfg
  have hpair := IdentifiableIn.mono hid (pair_subset hg hf)
  exact not_finCtrIdentifiable_of_ssubset hfg.subset hfg.ne (hC f hf).1 (hC g hg).2 hpair

/-- **Theorem 5.2, necessity of (I) for `k = Fin`.** -/
theorem incomparableOverlapFin_of_fin [Countable X] {C : Set (Set X)} (hC : ProperClass C)
    (hid : FinCtrIdentifiable C) : IncomparableOverlapFin C := by
  intro h hh g hg n1 n2
  have hne : h ≠ g := fun e => n1 (e ▸ subset_rfl)
  have hpair := IdentifiableIn.mono hid (pair_subset hh hg)
  have hinf := (finCtrIdentifiable_pair_iff hne (hC h hh).1 (hC h hh).2 (hC g hg).1
    (hC g hg).2).1 hpair
  by_cases hc : h ∪ g = Set.univ
  · refine ⟨hc, ?_⟩
    have hdef := defect_formula_cover hc (hC h hh).2 (hC g hg).2
    rw [hdef.1] at hinf
    exact hinf.1
  · exfalso
    have hdef := defect_formula_none n1 n2 hc
    rw [hdef.1] at hinf
    exact hinf.1 Set.finite_empty

/-! ### Sufficiency for finite budgets -/

/-- A rival `g` that lies strictly above the target `S` is never eligible at any time. Its
tell-tale set has at least `2k + 1` points outside `S`, but a `k`-corrupted presentation of `S`
cannot show all of them while `g` has at most `k` violations (`charging_above`). -/
theorem not_eligible_above {S g : Set X} {k : ℕ} {P : ℕ → Sym2 X} (hP : IsCtrPresentation k S P)
    (hSg : S ⊆ g) (T : Finset X) (hT : (T : Set X) ⊆ g)
    (hcard : ((2 * k + 1 : ℕ) : ℕ∞) ≤ ((T : Set X) \ S).encard) (n : ℕ) :
    ¬ ((T : Set X) ⊆ listPoints (streamPrefix P n) ∧ violList g (streamPrefix P n) ≤ k) := by
  classical
  rintro ⟨hseen, hviol⟩
  set W := T.filter (fun x => x ∉ S) with hW
  have hWc : (W : Set X) = (T : Set X) \ S := by
    ext x
    simp [hW]
  have hcard' : 2 * k + 1 ≤ W.card := by
    rw [← hWc, Set.encard_coe_eq_coe_finsetCard] at hcard
    exact_mod_cast hcard
  have hbound := charging_above hSg hP W (by rw [hWc]; exact Set.sdiff_subset_sdiff_left hT)
    (by
      rw [seenPoints_eq_listPoints, hWc]
      exact Set.sdiff_subset.trans hseen)
  rw [violList_streamPrefix] at hviol
  omega

/-- A rival `g` whose defect against the target `S` has at least `2k + 1` points is eventually
never eligible: its violation count exceeds `k` from some round on. -/
theorem eventually_not_eligible_of_defect {S g : Set X} (hS : S ≠ Set.univ) {k : ℕ}
    {P : ℕ → Sym2 X} (hP : IsCtrPresentation k S P)
    (hdef : ((2 * k + 1 : ℕ) : ℕ∞) ≤ (defect S g).encard) :
    ∃ N, ∀ n ≥ N, k < violList g (streamPrefix P n) := by
  obtain ⟨N, hN⟩ := exists_forall_le_viol hS hP (k + 1) (by
    have : 2 * k + 1 = k + 1 + k := by omega
    rw [← this]
    exact hdef)
  exact ⟨N, fun n hn => by rw [violList_streamPrefix]; exact hN n hn⟩

/-- The defect of the target `S` against a rival `g` with `g ≠ S`, under conditions (I) and
(II): if `g` is not above `S`, the defect has at least `2k + 1` points. -/
theorem defect_card_of_not_above {C : Set (Set X)} {k : ℕ} (hC : ProperClass C)
    (hI : IncomparableOverlap k C) (hII : RobustTellTale k C) {S g : Set X} (hS : S ∈ C)
    (hg : g ∈ C) (hSg : ¬ S ⊆ g) : ((2 * k + 1 : ℕ) : ℕ∞) ≤ (defect S g).encard := by
  by_cases hgS : g ⊆ S
  · obtain ⟨T, hT, hTf⟩ := hII S hS
    have hss : g ⊂ S := lt_of_le_of_ne hgS (fun e => hSg (e ▸ subset_rfl))
    rw [(defect_formula_sub hgS (hC S hS).2).1]
    exact (hTf g hg hss).trans (Set.encard_le_encard (Set.sdiff_subset_sdiff_left hT))
  · obtain ⟨hcov, hcard⟩ := hI S hS g hg hSg hgS
    rw [(defect_formula_cover hcov (hC S hS).2 (hC g hg).2).1]
    exact hcard

/-- **Theorem 5.2, sufficiency for finite `k`.** If a countable class of proper nontrivial
hypotheses satisfies (I) and (II), it is identifiable from `k`-corrupted contrastive
presentations. The learner outputs the first member of a fixed enumeration whose tell-tale set
has appeared and that has at most `k` violations. -/
theorem ctrIdentifiable_of_robust {C : Set (Set X)} {k : ℕ} (hCc : C.Countable)
    (hC : ProperClass C) (hI : IncomparableOverlap k C) (hII : RobustTellTale k C) :
    CtrIdentifiable k C := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, fun S hS => absurd hS (Set.notMem_empty _)⟩
  obtain ⟨idx, hidx⟩ := hCc.exists_eq_range hne
  choose! T hT1 hT2 using hII
  let Elig : ℕ → List (Sym2 X) → Prop := fun j l =>
    (T (idx j) : Set X) ⊆ listPoints l ∧ violList (idx j) l ≤ k
  let I : Identifier (Sym2 X) X := fun l => if h : ∃ j, Elig j l then idx (Nat.find h) else ∅
  refine ⟨I, fun S hS P hP => ?_⟩
  have hex : ∃ j, idx j = S := by simpa [hidx] using hS
  set m := Nat.find hex with hm
  have hmS : idx m = S := Nat.find_spec hex
  -- the target is eventually eligible
  have hS1 : ∃ N0, ∀ n ≥ N0, Elig m (streamPrefix P n) := by
    refine ⟨(T S).sup fun x => firstIndex P x + 1, fun n hn => ⟨?_, ?_⟩⟩
    · intro x hx
      rw [hmS] at hx
      rw [← seenPoints_eq_listPoints]
      have hxS : x ∈ S := hT1 S hS hx
      obtain ⟨t, ht⟩ := hP.covers x hxS
      refine ⟨firstIndex P x, ?_, mem_firstIndex ⟨t, ht⟩⟩
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (Finset.le_sup (f := fun x =>
        firstIndex P x + 1) (by simpa using hx)) hn)
    · rw [hmS, violList_streamPrefix]
      exact viol_le_of_presentation hP n
  -- every earlier rival is eventually ineligible
  have hS2 : ∀ j < m, ∃ Nj, ∀ n ≥ Nj, ¬ Elig j (streamPrefix P n) := by
    intro j hj
    have hgC : idx j ∈ C := hidx ▸ Set.mem_range_self j
    have hgS : idx j ≠ S := fun e => Nat.find_min hex hj e
    by_cases hSg : S ⊆ idx j
    · refine ⟨0, fun n _ hel => ?_⟩
      have hss : S ⊂ idx j := lt_of_le_of_ne hSg (Ne.symm hgS)
      exact not_eligible_above hP hSg (T (idx j)) (hT1 _ hgC)
        (hT2 _ hgC S hS hss) n hel
    · obtain ⟨N, hN⟩ := eventually_not_eligible_of_defect (hC S hS).2 hP
        (defect_card_of_not_above hC hI (fun g hg => by exact ⟨T g, hT1 g hg, hT2 g hg⟩) hS hgC hSg)
      exact ⟨N, fun n hn hel => absurd (hN n hn) (not_lt.2 hel.2)⟩
  choose! Nf hNf using hS2
  obtain ⟨N0, hN0⟩ := hS1
  refine ⟨max N0 ((Finset.range m).sup Nf), fun n hn => ?_⟩
  have hel : Elig m (streamPrefix P n) := hN0 n (le_trans (le_max_left _ _) hn)
  have hex' : ∃ j, Elig j (streamPrefix P n) := ⟨m, hel⟩
  have hfind : Nat.find hex' = m := by
    rw [Nat.find_eq_iff]
    refine ⟨hel, fun j hj => hNf j hj n ?_⟩
    exact le_trans (Finset.le_sup (f := Nf) (Finset.mem_range.2 hj))
      (le_trans (le_max_right _ _) hn)
  simp only [I, dite_eq_left hex', hfind, hmS]

end LeanInterp.LearningInTheLimit
