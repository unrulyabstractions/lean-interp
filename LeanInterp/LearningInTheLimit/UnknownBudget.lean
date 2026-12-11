import LeanInterp.LearningInTheLimit.SharedCorrupted

/-!
# Unknown budgets: nested hypotheses cannot be identified

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, proof of Theorem 5.1(b) (nested case).

**Plain intuition.** Let `g ⊊ h`. A learner that does not know the corruption budget must name
`h` on every clean presentation of `h`. We build one clean presentation of `h` on which the
learner names `g` infinitely often. At each stage we have a finite list of valid pairs for `h`.
We continue it with a clean presentation of `g` that uses only pairs valid for both `h` and `g`.
Seen as a presentation of `g`, this stream has as many corrupt pairs as the finite list is long,
which is a finite budget. So the learner eventually names `g`. We stop at that moment, add one
pair that covers the next positive of `h`, and repeat. The limit stream is a clean presentation
of `h` on which the learner names `g` at infinitely many times.

## Main declarations

* `exists_stream_of_chain`: a chain of finite lists, each a prefix of the next and growing,
  is the sequence of prefixes of one infinite stream.
* `not_finCtrIdentifiable_of_ssubset`: if `g ⊊ h` are nonempty and `h` is not the whole domain,
  then `{h, g}` is not in `Fin`-`CtrId`.
-/

namespace LeanInterp.LearningInTheLimit

variable {X : Type*}

/-- A chain of lists `L 0 <+: L 1 <+: …` with `k ≤ |L k|` is the sequence of prefixes of a single
stream `e`: every prefix of every `L k` is a prefix of `e`. -/
theorem exists_stream_of_chain {α : Type*} (L : ℕ → List α) (d : α)
    (hchain : ∀ a b, a ≤ b → L a <+: L b) (hlen : ∀ k, k ≤ (L k).length) :
    ∃ e : ℕ → α, ∀ k (p : List α), p <+: L k → streamPrefix e p.length = p := by
  have hlt : ∀ t, t < (L (t + 1)).length := fun t => hlen (t + 1)
  refine ⟨fun t => (L (t + 1)).getD t d, fun k p hp => ?_⟩
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [length_streamPrefix] at h1
    have hik : i < (L k).length := lt_of_lt_of_le h2 hp.length_le
    have e1 : (L (i + 1)).getD i d = (L k).getD i d := by
      have hmax := hchain (i + 1) (max (i + 1) k) (le_max_left _ _)
      have hmax' := hchain k (max (i + 1) k) (le_max_right _ _)
      rw [List.getD_eq_getElem _ _ (hlt i), List.getD_eq_getElem _ _ hik]
      have a := hmax.getElem (hlt i)
      have b := hmax'.getElem hik
      exact a.trans b.symm
    simp only [streamPrefix, List.getElem_ofFn]
    rw [e1, List.getD_eq_getElem _ _ hik]
    exact (hp.getElem h2).symm

/-- The prefix of `prefixThen σ Q` of length `|σ| + m` is `σ` followed by the prefix of `Q`. -/
theorem streamPrefix_prefixThen {α : Type*} (σ : List α) (Q : ℕ → α) (m : ℕ) :
    streamPrefix (prefixThen σ Q) (σ.length + m) = σ ++ streamPrefix Q m := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [streamPrefix, List.getElem_ofFn, List.getElem_append, prefixThen] at *

/-- **Theorem 5.1(b), nested case.** If `g ⊊ h` with `g` nonempty and `h` not the whole domain,
no identifier identifies both `h` and `g` without knowing the corruption budget. -/
theorem not_finCtrIdentifiable_of_ssubset [Countable X] {h g : Set X} (hgh : g ⊆ h)
    (hne : g ≠ h) (g0 : g.Nonempty) (h1 : h ≠ Set.univ) :
    ¬ FinCtrIdentifiable ({h, g} : Set (Set X)) := by
  classical
  rintro ⟨I, hI⟩
  have hh0 : h.Nonempty := g0.mono hgh
  obtain ⟨y0, hy0c⟩ : hᶜ.Nonempty := Set.nonempty_compl.2 h1
  have hy0 : y0 ∉ h := hy0c
  have hy0g : y0 ∉ g := fun hy => hy0 (hgh hy)
  have hsubV : g ⊆ pointsOf (jointCrossing h g) := fun x hx =>
    ⟨s(x, y0), ⟨by simp [hgh hx, hy0], by simp [hx, hy0g]⟩, Sym2.mem_mk_left _ _⟩
  obtain ⟨Q, hQ, hQcov⟩ :=
    (exists_covering_stream_iff (E := jointCrossing h g) (Set.to_countable g) g0).2 hsubV
  obtain ⟨f, hf⟩ := (Set.to_countable h).exists_eq_range hh0
  have step : ∀ (σ : List (Sym2 X)), ∃ τ : List (Sym2 X), (∀ p ∈ σ, Crosses h p) →
      (σ <+: τ ∧ (∀ p ∈ τ, Crosses h p) ∧ I τ = g ∧ σ.length < τ.length) := by
    intro σ
    by_cases hσ : ∀ p ∈ σ, Crosses h p
    · have hpres : IsCtrPresentation σ.length g (prefixThen σ Q) := by
        refine ⟨?_, fun x hx => ?_⟩
        · have hsub : corruptTimes g (prefixThen σ Q) ⊆ ↑(Finset.range σ.length) := by
            intro t ht
            simp only [Finset.coe_range, Set.mem_Iio]
            by_contra hno
            apply ht
            rw [prefixThen_of_ge (not_lt.1 hno)]
            exact (hQ _).2
          refine (Set.encard_le_encard hsub).trans ?_
          rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
        · obtain ⟨t, ht⟩ := hQcov x hx
          exact ⟨t + σ.length, by rw [prefixThen_of_ge (by omega), Nat.add_sub_cancel]; exact ht⟩
      obtain ⟨N, hN⟩ := hI g (Set.mem_insert_of_mem _ rfl) (prefixThen σ Q) ⟨σ.length, hpres⟩
      refine ⟨streamPrefix (prefixThen σ Q) (σ.length + (N + 1)), fun _ => ?_⟩
      rw [streamPrefix_prefixThen]
      refine ⟨List.prefix_append _ _, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact hσ p hp
        · obtain ⟨i, -, rfl⟩ := (mem_seenAt_iff Q _ p).1 hp
          exact (hQ i).1
      · have := hN (σ.length + (N + 1)) (by omega)
        rw [streamPrefix_prefixThen] at this
        exact this
      · simp
    · exact ⟨[], fun h => absurd h hσ⟩
  choose τ hτ using step
  let L : ℕ → List (Sym2 X) := fun n =>
    Nat.rec [] (fun j σ => τ σ ++ [s(f j, y0)]) n
  have hLs : ∀ j, L (j + 1) = τ (L j) ++ [s(f j, y0)] := fun _ => rfl
  have hL0 : L 0 = [] := rfl
  have hinv : ∀ j, ∀ p ∈ L j, Crosses h p := by
    intro j
    induction j with
    | zero => simp [hL0]
    | succ j ih =>
      intro p hp
      rw [hLs] at hp
      rcases List.mem_append.1 hp with hp | hp
      · exact (hτ (L j) ih).2.1 p hp
      · rw [List.mem_singleton.1 hp, crosses_mk]
        have : f j ∈ h := hf ▸ Set.mem_range_self j
        simp [this, hy0]
  have hstep : ∀ j, L j <+: L (j + 1) ∧ (L j).length + 2 ≤ (L (j + 1)).length := by
    intro j
    have := hτ (L j) (hinv j)
    rw [hLs]
    exact ⟨this.1.trans (List.prefix_append _ _), by simp; omega⟩
  have hchain : ∀ a b, a ≤ b → L a <+: L b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ b _ ih => exact ih.trans (hstep b).1
  have hlen : ∀ k, k ≤ (L k).length := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => have := (hstep k).2; omega
  obtain ⟨e, he⟩ := exists_stream_of_chain L (s(f 0, y0)) hchain hlen
  have hmemL : ∀ j, ∀ p ∈ L j, ∃ i, e i = p := by
    intro j p hp
    have := he j (L j) (List.prefix_refl _)
    rw [← this] at hp
    obtain ⟨i, -, hi⟩ := (mem_seenAt_iff e _ p).1 hp
    exact ⟨i, hi⟩
  have hclean : IsCtrPresentation 0 h e := by
    refine isCtrPresentation_zero_iff.2 ⟨fun t => ?_, fun x hx => ?_⟩
    · have := he (t + 1) (L (t + 1)) (List.prefix_refl _)
      have hmem : e t ∈ L (t + 1) := by
        rw [← this]
        exact (mem_seenAt_iff e _ _).2 ⟨t, hlen (t + 1), rfl⟩
      exact hinv (t + 1) _ hmem
    · obtain ⟨j, rfl⟩ := hf ▸ hx
      obtain ⟨i, hi⟩ := hmemL (j + 1) s(f j, y0) (by
        rw [hLs]; exact List.mem_append_right _ (List.mem_singleton_self _))
      exact ⟨i, hi ▸ Sym2.mem_mk_left _ _⟩
  obtain ⟨N, hN⟩ := hI h (Set.mem_insert _ _) e ⟨0, hclean⟩
  have hlt : N < (τ (L N)).length := lt_of_le_of_lt (hlen N) (hτ (L N) (hinv N)).2.2.2
  have hpre : τ (L N) <+: L (N + 1) := by
    rw [hLs]; exact List.prefix_append _ _
  have hcoh := he (N + 1) _ hpre
  have h1' := hN _ hlt.le
  rw [hcoh, (hτ (L N) (hinv N)).2.2.1] at h1'
  exact hne h1'

end LeanInterp.LearningInTheLimit
