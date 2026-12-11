import LeanInterp.LearningInTheLimit.UnknownBudget

/-!
# Identification of two hypotheses (Theorem 5.1)

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Section 5.1.

**Plain intuition.** Two hypotheses can be told apart under `k` corrupt pairs exactly when their
joint defect has at least `2k + 1` points (part (a)). A learner that does not know the budget
needs both defects to be infinite (part (b)): the supports must cover the domain and share
infinitely many points.

## Main declarations

* `ctrIdentifiable_pair_iff`: Theorem 5.1(a), (i) iff (iii).
* `exists_shared_iff`: Theorem 5.1(a), (ii) iff the negation of (iii).
* `finCtrIdentifiable_pair_iff`: Theorem 5.1(b).
* `evens_nonSingleton_pair`: the example after Theorem 5.1.
-/

namespace LeanInterp.LearningInTheLimit

variable {X : Type*}

/-- For an extended natural `e`, `e < n + 1` exactly when `e ≤ n`. -/
theorem enat_lt_succ_iff (e : ℕ∞) (n : ℕ) : e < ((n + 1 : ℕ) : ℕ∞) ↔ e ≤ (n : ℕ∞) := by
  induction e using ENat.recTopCoe with
  | top => simp
  | coe m => exact_mod_cast Nat.lt_succ_iff

/-- `{h, g}` is identifiable from `k`-corrupted contrastive presentations exactly when the joint
defect has at least `2k + 1` points. This is **Theorem 5.1(a)**, (i) iff (iii). -/
theorem ctrIdentifiable_pair_iff [Countable X] {h g : Set X} (hne : h ≠ g) (h0 : h.Nonempty)
    (h1 : h ≠ Set.univ) (g0 : g.Nonempty) (g1 : g ≠ Set.univ) (k : ℕ) :
    CtrIdentifiable k ({h, g} : Set (Set X)) ↔
      ((2 * k + 1 : ℕ) : ℕ∞) ≤ (jointDefect h g).encard := by
  constructor
  · intro hid
    by_contra hlt
    rw [not_le] at hlt
    have hle : (jointDefect h g).encard ≤ ((2 * k : ℕ) : ℕ∞) := (enat_lt_succ_iff _ _).1 hlt
    obtain ⟨P, hP1, hP2⟩ := exists_shared_presentation h0 h1 g0 g1 hle
    exact not_ctrIdentifiable_pair_of_shared hne hP1 hP2 hid
  · exact ctrIdentifiable_pair_of_jointDefect h1 g1

/-- A `k`-corrupted presentation of both `h` and `g` exists exactly when the joint defect has at
most `2k` points. The least budget at which `h` and `g` share a presentation is therefore
`⌈κ̄ / 2⌉` (Theorem 5.1(a), (ii) iff not (iii)). -/
theorem exists_shared_iff [Countable X] {h g : Set X} (hne : h ≠ g) (h0 : h.Nonempty)
    (h1 : h ≠ Set.univ) (g0 : g.Nonempty) (g1 : g ≠ Set.univ) (k : ℕ) :
    (∃ P : ℕ → Sym2 X, IsCtrPresentation k h P ∧ IsCtrPresentation k g P) ↔
      (jointDefect h g).encard ≤ ((2 * k : ℕ) : ℕ∞) := by
  constructor
  · rintro ⟨P, hP1, hP2⟩
    by_contra hlt
    rw [not_le] at hlt
    have : ((2 * k + 1 : ℕ) : ℕ∞) ≤ (jointDefect h g).encard := by
      generalize (jointDefect h g).encard = e at hlt ⊢
      induction e using ENat.recTopCoe with
      | top => exact le_top
      | coe m => exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hlt)
    exact not_ctrIdentifiable_pair_of_shared hne hP1 hP2
      ((ctrIdentifiable_pair_iff hne h0 h1 g0 g1 k).2 this)
  · exact exists_shared_presentation h0 h1 g0 g1

/-- **Theorem 5.1(b).** The pair `{h, g}` is identifiable by one learner for every finite
budget, without knowing it, exactly when both defects are infinite. -/
theorem finCtrIdentifiable_pair_iff [Countable X] {h g : Set X} (hne : h ≠ g) (h0 : h.Nonempty)
    (h1 : h ≠ Set.univ) (g0 : g.Nonempty) (g1 : g ≠ Set.univ) :
    FinCtrIdentifiable ({h, g} : Set (Set X)) ↔
      (defect h g).Infinite ∧ (defect g h).Infinite := by
  constructor
  · intro hid
    by_contra hnot
    by_cases hjd : (jointDefect h g).Finite
    · obtain ⟨P, hP1, hP2⟩ := (exists_shared_iff hne h0 h1 g0 g1 (jointDefect h g).ncard).2
        (by
          rw [hjd.encard_eq_coe_toFinset_card, ← Set.ncard_eq_toFinset_card _ hjd]
          exact_mod_cast Nat.le_mul_of_pos_left _ two_pos)
      exact not_identifiable_of_shared (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl) hne P
        ⟨_, hP1⟩ ⟨_, hP2⟩ hid
    · by_cases hc : h ∪ g = Set.univ
      · apply hnot
        have hdef := defect_formula_cover hc h1 g1
        have : (jointDefect h g) = h ∩ g := by
          rw [jointDefect_eq_union, hdef.1, hdef.2, Set.union_self]
        rw [this] at hjd
        rw [hdef.1, hdef.2]
        exact ⟨Set.not_finite.1 hjd |> id, Set.not_finite.1 hjd⟩
      · by_cases hgh : g ⊆ h
        · have hdef := defect_formula_sub hgh h1
          have : (jointDefect h g) = h \ g := by
            rw [jointDefect_eq_union, hdef.1, hdef.2, Set.union_empty]
          rw [this] at hjd
          have hne' : g ≠ h := fun e => hjd (by rw [e]; simp)
          exact not_finCtrIdentifiable_of_ssubset hgh hne' g0 h1 hid
        · by_cases hhg : h ⊆ g
          · have hdef := defect_formula_sup hhg g1
            have : (jointDefect h g) = g \ h := by
              rw [jointDefect_eq_union, hdef.1, hdef.2, Set.empty_union]
            rw [this] at hjd
            have hne' : h ≠ g := fun e => hjd (by rw [e]; simp)
            rw [Set.pair_comm] at hid
            exact not_finCtrIdentifiable_of_ssubset hhg hne' h0 g1 hid
          · have hdef := defect_formula_none hhg hgh hc
            apply hjd
            rw [jointDefect_eq_union, hdef.1, hdef.2]
            simp
  · rintro ⟨hinf1, hinf2⟩
    classical
    refine ⟨fun l => if violList h l ≤ violList g l then h else g, ?_⟩
    have hkey : ∀ {a b : Set X}, a ≠ Set.univ → (defect a b).Infinite →
        ∀ {k : ℕ} {P : ℕ → Sym2 X}, IsCtrPresentation k a P → ∃ N, ∀ n ≥ N, k < viol b P n := by
      intro a b ha hinf k P hP
      obtain ⟨N, hN⟩ := exists_forall_le_viol ha hP (k + 1) (by
        rw [Set.encard_eq_top_iff.2 hinf]
        exact le_top)
      exact ⟨N, fun n hn => hN n hn⟩
    intro S hS P ⟨k, hP⟩
    rcases hS with rfl | hS
    · obtain ⟨N, hN⟩ := hkey h1 hinf1 hP
      refine ⟨N, fun n hn => ?_⟩
      change (if violList S (streamPrefix P n) ≤ violList g (streamPrefix P n) then S else g) = S
      rw [violList_streamPrefix, violList_streamPrefix]
      have h1' := viol_le_of_isCtrPresentation hP n
      have h2' := hN n hn
      have hc : viol S P n ≤ viol g P n := by omega
      simp [hc]
    · rcases Set.mem_singleton_iff.1 hS with rfl
      obtain ⟨N, hN⟩ := hkey g1 hinf2 hP
      refine ⟨N, fun n hn => ?_⟩
      change (if violList h (streamPrefix P n) ≤ violList S (streamPrefix P n) then h else S) = S
      rw [violList_streamPrefix, violList_streamPrefix]
      have h1' := viol_le_of_isCtrPresentation hP n
      have h2' := hN n hn
      have hc : ¬ viol h P n ≤ viol S P n := by omega
      simp [hc]

/-- **The example after Theorem 5.1.** With `h` the even numbers and `g = ℕ \ {1}`, the pair
`{h, g}` is identifiable at every known budget `k`, but not by one learner that does not know
the budget. -/
theorem evens_notOne_pair :
    (∀ k : ℕ, CtrIdentifiable k ({{n : ℕ | Even n}, {n : ℕ | n ≠ 1}} : Set (Set ℕ))) ∧
      ¬ FinCtrIdentifiable ({{n : ℕ | Even n}, {n : ℕ | n ≠ 1}} : Set (Set ℕ)) := by
  set E : Set ℕ := {n | Even n} with hE
  set G : Set ℕ := {n | n ≠ 1} with hG
  have hEG : E ⊆ G := by
    rintro n hn rfl
    exact absurd hn (by decide)
  have hGu : G ≠ Set.univ := fun h => by
    have : (1 : ℕ) ∈ G := h ▸ Set.mem_univ 1
    exact this rfl
  have hEu : E ≠ Set.univ := fun h => by
    have : (1 : ℕ) ∈ E := h ▸ Set.mem_univ 1
    exact absurd this (by decide)
  have hdef := defect_formula_sup hEG hGu
  have hinf : (G \ E).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n + 3)
      (fun a b hab => by simpa using hab) fun n => ⟨?_, ?_⟩
    · show 2 * n + 3 ≠ 1
      omega
    · show ¬ Even (2 * n + 3)
      rw [Nat.not_even_iff_odd]
      exact ⟨n + 1, by ring⟩
  constructor
  · intro k
    rw [Set.pair_comm]
    refine ctrIdentifiable_pair_of_defect hGu ?_
    rw [hdef.2, Set.encard_eq_top_iff.2 hinf]
    exact le_top
  · intro hid
    have hne : E ≠ G := fun e => by
      have : (3 : ℕ) ∈ G \ E := ⟨by decide, by decide⟩
      exact this.2 (e ▸ this.1)
    have h1 : E.Nonempty := ⟨0, by decide⟩
    have g1 : G.Nonempty := ⟨0, by decide⟩
    have := ((finCtrIdentifiable_pair_iff hne h1 hEu g1 hGu).1 hid).1
    rw [hdef.1] at this
    exact this Set.finite_empty

end LeanInterp.LearningInTheLimit
