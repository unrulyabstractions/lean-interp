import LeanInterp.LearningInTheLimit.RobustTellTales
import LeanInterp.LearningInTheLimit.Robust

/-!
# Identification at an unknown finite budget (Theorem 5.2, `k = Fin`)

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Theorem 5.2 for `k = Fin` and Remark 5.8.

**Plain intuition.** Let the class have no nested supports, and let any two members cover the
domain and share infinitely many points. Then the holes (complements of supports) are pairwise
disjoint. The learner does not know the number `k₀` of corrupt pairs. It outputs, among the
first `n` hypotheses of a fixed enumeration, the least index with the fewest violations.

Why it works. Fix a set `Z` of `2k₀ + 1` positives of the target that appear in honest pairs.
An honest pair with a positive endpoint `p ∈ g` forces a violation for a rival `g`
(`charging_disjoint_holes`). Two rivals cannot both have many holes inside `Z`, since the holes
are disjoint. So all rivals but at most one pick up `k₀ + 1` violations as soon as `Z` has
appeared. The one exceptional rival shares infinitely many positives with the target, so it too
collects `k₀ + 1` violations later.

## Main declarations

* `disjoint_holes_of_fin`: under the two conditions, distinct members have disjoint holes.
* `finCtrIdentifiable_of_robust`: sufficiency for `k = Fin`.
-/

namespace LeanInterp.LearningInTheLimit

variable {X : Type*}

/-- Under the conditions for `Fin`, two distinct members of the class cover the domain, that is,
their holes are disjoint, and they share infinitely many points. -/
theorem cover_and_overlap_of_fin {C : Set (Set X)} (hI : IncomparableOverlapFin C)
    (hN : NoNesting C) {g g' : Set X} (hg : g ∈ C) (hg' : g' ∈ C) (hne : g ≠ g') :
    g ∪ g' = Set.univ ∧ (g ∩ g').Infinite :=
  hI g hg g' hg' (fun h => hN g hg g' hg' (lt_of_le_of_ne h hne))
    (fun h => hN g' hg' g hg (lt_of_le_of_ne h hne.symm))

/-- Distinct members have disjoint holes. -/
theorem disjoint_holes_of_fin {C : Set (Set X)} (hI : IncomparableOverlapFin C)
    (hN : NoNesting C) {g g' : Set X} (hg : g ∈ C) (hg' : g' ∈ C) (hne : g ≠ g') :
    Disjoint gᶜ g'ᶜ := by
  have := (cover_and_overlap_of_fin hI hN hg hg' hne).1
  rw [Set.disjoint_left]
  intro x hx hx'
  have hx2 : x ∈ g ∪ g' := this ▸ Set.mem_univ x
  rcases hx2 with h | h
  · exact hx h
  · exact hx' h

/-- The positives of `S` that lie in some honest pair of `P`. -/
def allHonestPositives (S : Set X) (P : ℕ → Sym2 X) : Set X :=
  {x | x ∈ S ∧ ∃ t, Crosses S (P t) ∧ x ∈ P t}

/-- All but finitely many positives of `S` lie in an honest pair, since only finitely many pairs
are corrupt. -/
theorem finite_sdiff_allHonestPositives {S : Set X} {k : ℕ} {P : ℕ → Sym2 X}
    (hP : IsCtrPresentation k S P) : (S \ allHonestPositives S P).Finite := by
  have hfin : (corruptTimes S P).Finite :=
    Set.finite_of_encard_le_coe hP.corrupt_le
  refine (hfin.biUnion fun t _ => finite_mem_sym2 (P t)).subset ?_
  intro x ⟨hxS, hxH⟩
  obtain ⟨t, ht⟩ := hP.covers x hxS
  refine Set.mem_biUnion (x := t) ?_ ht
  by_contra hnot
  exact hxH ⟨hxS, t, not_not.1 hnot, ht⟩

/-- **Theorem 5.2, sufficiency for `k = Fin`.** A countable class of proper nontrivial hypotheses
with no nested supports, in which incomparable (equivalently distinct) members cover the domain
and share infinitely many points, is identifiable at an unknown finite budget. -/
theorem finCtrIdentifiable_of_robust {C : Set (Set X)} (hCc : C.Countable)
    (hI : IncomparableOverlapFin C) (hN : NoNesting C) (hC : ProperClass C) :
    FinCtrIdentifiable C := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, fun S hS => absurd hS (Set.notMem_empty _)⟩
  obtain ⟨idx, hidx⟩ := hCc.exists_eq_range hne
  let Mn : ℕ → List (Sym2 X) → Prop := fun j l =>
    j < l.length ∧ ∀ i < l.length, violList (idx j) l ≤ violList (idx i) l
  let I : Identifier (Sym2 X) X := fun l => if h : ∃ j, Mn j l then idx (Nat.find h) else ∅
  refine ⟨I, fun S hS P ⟨k₀, hP⟩ => ?_⟩
  have hex : ∃ j, idx j = S := by simpa [hidx] using hS
  set m := Nat.find hex with hm
  have hmS : idx m = S := Nat.find_spec hex
  -- every rival eventually has more than `k₀` violations
  have key : ∃ N, ∀ n ≥ N, ∀ g ∈ C, g ≠ S → k₀ < viol g P n := by
    by_cases hrival : ∃ g ∈ C, g ≠ S
    swap
    · exact ⟨0, fun n _ g hg hgS => absurd ⟨g, hg, hgS⟩ hrival⟩
    obtain ⟨g₀, hg₀, hg₀S⟩ := hrival
    have hSinf : (S ∩ g₀).Infinite := (cover_and_overlap_of_fin hI hN hS hg₀ (Ne.symm hg₀S)).2
    have hHinf : (allHonestPositives S P).Infinite := by
      intro hfin
      refine hSinf ((hfin.union (finite_sdiff_allHonestPositives hP)).subset ?_)
      intro x hx
      by_cases hxH : x ∈ allHonestPositives S P
      · exact Or.inl hxH
      · exact Or.inr ⟨hx.1, hxH⟩
    obtain ⟨Z, hZsub, hZcard⟩ := hHinf.exists_subset_card_eq (2 * k₀ + 1)
    -- `Z` has appeared in honest pairs from round `N1` on
    have hhon : ∀ x ∈ allHonestPositives S P, ∃ t, Crosses S (P t) ∧ x ∈ P t := fun x hx => hx.2
    choose! tt htt using hhon
    let N1 := Z.sup fun x => tt x + 1
    have hZn : ∀ n ≥ N1, ∀ x ∈ Z, ∃ t < n, Crosses S (P t) ∧ x ∈ P t := by
      intro n hn x hx
      refine ⟨tt x, ?_, (htt x (hZsub hx)).1, (htt x (hZsub hx)).2⟩
      exact lt_of_lt_of_le (Nat.lt_succ_self _)
        (le_trans (Finset.le_sup (f := fun x => tt x + 1) hx) hn)
    have hviol : ∀ n ≥ N1, ∀ g ∈ C, g ≠ S → (Z.filter (· ∈ g)).card ≤ viol g P n := by
      intro n hn g hg hgS
      refine charging_disjoint_holes (disjoint_holes_of_fin hI hN hS hg (Ne.symm hgS)) P n _ ?_
      intro x hx
      obtain ⟨hxZ, hxg⟩ := Finset.mem_filter.1 hx
      exact ⟨(hZsub hxZ).1, hxg, hZn n hn x hxZ⟩
    by_cases hbad : ∃ g ∈ C, g ≠ S ∧ (Z.filter (· ∈ g)).card ≤ k₀
    · obtain ⟨gs, hgs, hgsS, hgsc⟩ := hbad
      -- the exceptional rival `gs` is the only one
      have huniq : ∀ g ∈ C, g ≠ S → g ≠ gs → k₀ < (Z.filter (· ∈ g)).card := by
        intro g hg hgS hggs
        by_contra hle
        push Not at hle
        have hd := disjoint_holes_of_fin hI hN hg hgs hggs
        have h1 : k₀ + 1 ≤ (Z.filter (· ∉ g)).card := by
          have := Finset.card_filter_add_card_filter_not (s := Z) (fun x => x ∈ g)
          omega
        have h2 : k₀ + 1 ≤ (Z.filter (· ∉ gs)).card := by
          have := Finset.card_filter_add_card_filter_not (s := Z) (fun x => x ∈ gs)
          omega
        have hdis : Disjoint (Z.filter (· ∉ g)) (Z.filter (· ∉ gs)) := by
          rw [Finset.disjoint_left]
          intro x hx hx'
          exact Set.disjoint_left.1 hd (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx').2
        have := Finset.card_union_of_disjoint hdis
        have hsub : Z.filter (· ∉ g) ∪ Z.filter (· ∉ gs) ⊆ Z :=
          Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have := Finset.card_le_card hsub
        omega
      -- the exceptional rival shares infinitely many honest positives with the target
      have hinf2 : (allHonestPositives S P ∩ gs).Infinite := by
        intro hfin
        have hSg := (cover_and_overlap_of_fin hI hN hS hgs (Ne.symm hgsS)).2
        refine hSg ((hfin.union (finite_sdiff_allHonestPositives hP)).subset ?_)
        intro x hx
        by_cases hxH : x ∈ allHonestPositives S P
        · exact Or.inl ⟨hxH, hx.2⟩
        · exact Or.inr ⟨hx.1, hxH⟩
      obtain ⟨Z2, hZ2sub, hZ2card⟩ := hinf2.exists_subset_card_eq (k₀ + 1)
      let N2 := Z2.sup fun x => tt x + 1
      refine ⟨max N1 N2, fun n hn g hg hgS => ?_⟩
      by_cases hgg : g = gs
      · subst hgg
        have hle : (Z2 : Finset X) ⊆ Z2.filter (· ∈ g) := fun x hx =>
          Finset.mem_filter.2 ⟨hx, (hZ2sub hx).2⟩
        have hcard : k₀ + 1 ≤ (Z2.filter (· ∈ g)).card := by
          have := Finset.card_le_card hle
          omega
        have hn2 : ∀ x ∈ Z2, ∃ t < n, Crosses S (P t) ∧ x ∈ P t := by
          intro x hx
          refine ⟨tt x, ?_, (htt x (hZ2sub hx).1).1, (htt x (hZ2sub hx).1).2⟩
          exact lt_of_lt_of_le (Nat.lt_succ_self _)
            (le_trans (Finset.le_sup (f := fun x => tt x + 1) hx) (le_trans (le_max_right _ _) hn))
        have := charging_disjoint_holes (disjoint_holes_of_fin hI hN hS hg (Ne.symm hgS)) P n
          (Z2.filter (· ∈ g)) (fun x hx => by
            obtain ⟨hxZ, hxg⟩ := Finset.mem_filter.1 hx
            exact ⟨(hZ2sub hxZ).1.1, hxg, hn2 x hxZ⟩)
        omega
      · have := huniq g hg hgS hgg
        have := hviol n (le_trans (le_max_left _ _) hn) g hg hgS
        omega
    · push Not at hbad
      refine ⟨N1, fun n hn g hg hgS => ?_⟩
      have := hbad g hg hgS
      have := hviol n hn g hg hgS
      omega
  obtain ⟨N, hN'⟩ := key
  refine ⟨max N (m + 1), fun n hn => ?_⟩
  have hbound : ∀ j, idx j ≠ S → k₀ < viol (idx j) P n := fun j hj =>
    hN' n (le_trans (le_max_left _ _) hn) _ (hidx ▸ Set.mem_range_self j) hj
  have hSle : viol S P n ≤ k₀ := viol_le_of_presentation hP n
  have hmn : m < n := lt_of_lt_of_le (Nat.lt_succ_self m) (le_trans (le_max_right _ _) hn)
  have hMm : Mn m (streamPrefix P n) := by
    refine ⟨by simpa using hmn, fun i hi => ?_⟩
    rw [violList_streamPrefix, violList_streamPrefix, hmS]
    by_cases hiS : idx i = S
    · rw [hiS]
    · have := hbound i hiS
      omega
  have hex' : ∃ j, Mn j (streamPrefix P n) := ⟨m, hMm⟩
  have hfind : Nat.find hex' = m := by
    apply le_antisymm (Nat.find_min' hex' hMm)
    by_contra hlt
    push Not at hlt
    have hj : Mn (Nat.find hex') (streamPrefix P n) := Nat.find_spec hex'
    have hjS : idx (Nat.find hex') ≠ S := fun e => Nat.find_min hex hlt e
    have h1 := hj.2 m (by simpa using hmn)
    rw [violList_streamPrefix, violList_streamPrefix, hmS] at h1
    have := hbound _ hjS
    omega
  change (if h : ∃ j, Mn j (streamPrefix P n) then idx (Nat.find h) else ∅) = S
  simp only [hex', dite_true, hfind, hmS]

end LeanInterp.LearningInTheLimit
