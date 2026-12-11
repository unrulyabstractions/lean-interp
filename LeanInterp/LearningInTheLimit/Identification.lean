import LeanInterp.LearningInTheLimit.Charging

/-!
# Identification of two hypotheses at a known budget

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Section 5.1 (Theorem 5.1(a)).

**Plain intuition.** Two hypotheses `h` and `g` can be told apart under `k` corrupt pairs
exactly when their joint defect has at least `2k + 1` points. If it has fewer, an adversary
spends `k` corrupt pairs on `h` and `k` on `g` to show every defect point and produces one stream
that is a `k`-corrupted presentation of both. If it has at least `2k + 1`, one direction carries
the whole defect. The learner counts how often the pairs disagree with `g`. The count stays at
most `k` when `g` is the target. It exceeds `k` eventually when `h` is the target.

A **learner** (identifier) maps a finite list of observed pairs to a hypothesis. A **budget** `k`
is the number of corrupt pairs the adversary may insert. A class is **identifiable at budget
`k`** if one learner names the target from some round on, on every `k`-corrupted presentation.

Theorem 5.1(a) states, for distinct proper `h`, `g`, that the following are equivalent: (i) the
pair is identifiable at budget `k`; (ii) no stream is a `k`-corrupted presentation of both;
(iii) the joint defect has at least `2k + 1` points. The threshold `2k + 1` arises because the
adversary can charge each defect point to either hypothesis, and `k` corrupt pairs per
hypothesis absorb `2k` points. The hypothesis `h ≠ univ` is needed because the whole domain has
no contrastive presentation. This file proves only the direction (iii) implies (i) and the
obstruction (ii) implies not (i). The converse, building a shared presentation from a small
defect, is in `SharedCorrupted.lean`, and the packaged equivalence is `ctrIdentifiable_pair_iff`
in `TwoHypotheses.lean`.

`violList g l` counts violations on a list of pairs, while `viol g P n` counts them on the first
`n` pairs of a stream. `violList_streamPrefix` says they agree.

## Main declarations

* `violList g l`: the violation count of `g` on a list of pairs, and `violList_streamPrefix`.
* `ctrIdentifiable_pair_of_defect`: a defect of `2k + 1` points in one direction suffices.
* `not_ctrIdentifiable_pair_of_shared`: a shared `k`-corrupted presentation defeats every learner.
-/

namespace LeanInterp.LearningInTheLimit

variable {X : Type*}

open Classical in
/-- The **violation count** of `g` on a list of pairs: how many of the pairs do not cross `g`. -/
noncomputable def violList (g : Set X) (l : List (Sym2 X)) : ℕ :=
  l.countP fun p => decide (¬ Crosses g p)

/-- The violation count of the prefix of length `n` is `viol`. -/
theorem violList_streamPrefix (g : Set X) (P : ℕ → Sym2 X) (n : ℕ) :
    violList g (streamPrefix P n) = viol g P n := by
  classical
  induction n with
  | zero => simp [violList, streamPrefix, viol]
  | succ n ih =>
    have h : streamPrefix P (n + 1) = streamPrefix P n ++ [P n] := by
      rw [streamPrefix, List.ofFn_succ']
      simp [streamPrefix]
    rw [h, violList, List.countP_append, ← violList, ih]
    unfold viol
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hx : Crosses g (P n) <;> simp [hx]

/-- On a `k`-corrupted presentation of `g`, the violation count of `g` never exceeds `k`. -/
theorem viol_le_of_presentation {g : Set X} {k : ℕ} {P : ℕ → Sym2 X}
    (hP : IsCtrPresentation k g P) (n : ℕ) : viol g P n ≤ k := by
  classical
  have hsub : (((Finset.range n).filter fun t => ¬ Crosses g (P t) : Finset ℕ) : Set ℕ) ⊆
      corruptTimes g P := fun t ht => (Finset.mem_filter.1 ht).2
  have h2 := (Set.encard_le_encard hsub).trans hP.corrupt_le
  rw [Set.encard_coe_eq_coe_finsetCard] at h2
  exact_mod_cast h2

open Classical in
/-- **Theorem 5.1(a), (iii) implies (i), one direction.** If the defect of `h` against `g` has at
least `2k + 1` points and `h` is not the whole domain, then `{h, g}` is identifiable from
`k`-corrupted contrastive presentations by the learner that outputs `h` once `g` has more than
`k` violations and `g` otherwise. -/
theorem ctrIdentifiable_pair_of_defect {h g : Set X} (h1 : h ≠ Set.univ) {k : ℕ}
    (hdef : ((2 * k + 1 : ℕ) : ℕ∞) ≤ (defect h g).encard) :
    CtrIdentifiable k ({h, g} : Set (Set X)) := by
  refine ⟨fun l => if k < violList g l then h else g, ?_⟩
  intro S hS P hP
  have hg : S = g → ∃ N, ∀ n ≥ N, (if k < violList g (streamPrefix P n) then h else g) = S := by
    rintro rfl
    refine ⟨0, fun n _ => ?_⟩
    rw [violList_streamPrefix]
    simp [not_lt.2 (viol_le_of_presentation hP n)]
  rcases hS with rfl | hS
  · by_cases hhg : S = g
    · exact hg hhg
    · obtain ⟨N, hN⟩ := exists_forall_le_viol h1 hP (k + 1) (by
        have : 2 * k + 1 = k + 1 + k := by omega
        rw [← this]; exact hdef)
      refine ⟨N, fun n hn => ?_⟩
      change (if k < violList g (streamPrefix P n) then S else g) = S
      rw [violList_streamPrefix]
      simp [Nat.lt_of_succ_le (hN n hn)]
  · exact hg (Set.mem_singleton_iff.1 hS)

/-- **Theorem 5.1(a), (iii) implies (i).** If the joint defect has at least `2k + 1` points, the
pair `{h, g}` is identifiable from `k`-corrupted contrastive presentations. One of the two defects
carries the whole joint defect (Proposition 4.6). -/
theorem ctrIdentifiable_pair_of_jointDefect {h g : Set X} (h1 : h ≠ Set.univ) (g1 : g ≠ Set.univ)
    {k : ℕ} (hdef : ((2 * k + 1 : ℕ) : ℕ∞) ≤ (jointDefect h g).encard) :
    CtrIdentifiable k ({h, g} : Set (Set X)) := by
  rw [jointDefect_encard h1 g1] at hdef
  rcases le_max_iff.1 hdef with hd | hd
  · exact ctrIdentifiable_pair_of_defect h1 hd
  · rw [Set.pair_comm]
    exact ctrIdentifiable_pair_of_defect g1 hd

/-- **Theorem 5.1(a), (i) implies (ii), stated as its
contrapositive.** If one stream is a `k`-corrupted presentation of both `h` and `g`, with `h ≠ g`,
then `{h, g}` is not identifiable at budget `k`. -/
theorem not_ctrIdentifiable_pair_of_shared {h g : Set X} (hne : h ≠ g) {k : ℕ} {P : ℕ → Sym2 X}
    (hh : IsCtrPresentation k h P) (hg : IsCtrPresentation k g P) :
    ¬ CtrIdentifiable k ({h, g} : Set (Set X)) :=
  not_identifiable_of_shared (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl) hne P hh hg

end LeanInterp.LearningInTheLimit
