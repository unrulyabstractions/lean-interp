import LeanInterp.LearningInTheLimit.Identification

/-!
# A shared corrupted presentation when the joint defect is small

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Theorem 5.1(a), (ii) implies (iii).

**Plain intuition.** Suppose two hypotheses `h` and `g` have at most `2k` joint defect points.
Every defect point `x` has two covering pairs: one that only `h` accepts and one that only `g`
accepts. We split the defect into two halves of size at most `k`. We cover the first half with
pairs that `h` accepts and `g` rejects, and the second half with pairs that `g` accepts and `h`
rejects. We cover every other point with a pair that both accept. Each pair appears once, so `g`
sees at most `k` corrupt pairs and so does `h`. The stream is a `k`-corrupted presentation of
both.

## Main declarations

* `exists_mem_jointCrossing`: two distinct proper nontrivial hypotheses have a common crossing.
* `exists_partners`: a defect point has a pair only `h` accepts and a pair only `g` accepts.
* `exists_shared_presentation`: the shared `k`-corrupted presentation.
-/

namespace LeanInterp.LearningInTheLimit

variable {X : Type*}

/-! ### Common crossings and partners -/

/-- **Lemma 4.4(a).** Two distinct hypotheses that are nonempty and not the whole domain have a
pair that crosses both. -/
theorem exists_mem_jointCrossing {h g : Set X} (h0 : h.Nonempty) (h1 : h ≠ Set.univ)
    (g0 : g.Nonempty) (g1 : g ≠ Set.univ) : ∃ x, x ∈ pointsOf (jointCrossing h g) := by
  by_contra hno
  push Not at hno
  obtain ⟨x, hx⟩ := h0
  by_cases hxg : x ∈ g
  · have hc : h ∪ g = Set.univ := by
      by_contra hc
      exact hno x ((mem_V_of_mem_mem hx hxg).2 hc)
    have hhg : ¬ h ⊆ g := fun hs => g1 (by rwa [Set.union_eq_self_of_subset_left hs] at hc)
    obtain ⟨y, hy, hyg⟩ := Set.not_subset.1 hhg
    refine hno y ((mem_V_of_mem_not hy hyg).2 fun hs => h1 ?_)
    rwa [Set.union_eq_self_of_subset_right hs] at hc
  · have hs : g ⊆ h := by
      by_contra hs
      exact hno x ((mem_V_of_mem_not hx hxg).2 hs)
    obtain ⟨z, hz⟩ := g0
    refine hno z ((mem_V_of_mem_mem (hs hz) hz).2 fun hc => h1 ?_)
    rwa [Set.union_eq_self_of_subset_right hs] at hc

/-- A defect point of `h` against `g` has a covering pair that only `h` accepts and a covering
pair that only `g` accepts. -/
theorem exists_partners_of_mem_defect {h g : Set X} (h1 : h ≠ Set.univ) (g0 : g.Nonempty)
    (g1 : g ≠ Set.univ) {x : X} (hx : x ∈ defect h g) :
    ∃ y₁ y₂, (Crosses h s(x, y₁) ∧ ¬ Crosses g s(x, y₁)) ∧
      (Crosses g s(x, y₂) ∧ ¬ Crosses h s(x, y₂)) := by
  rcases (mem_defect_iff h g x).1 hx with ⟨hxh, hxg, hc⟩ | ⟨hxh, hxg, hs⟩
  · have hgh : ¬ g ⊆ h := fun hs => h1 (by rwa [Set.union_eq_self_of_subset_right hs] at hc)
    have hhg : ¬ h ⊆ g := fun hs => g1 (by rwa [Set.union_eq_self_of_subset_left hs] at hc)
    obtain ⟨y₁, hy₁, hy₁h⟩ := Set.not_subset.1 hgh
    obtain ⟨y₂, hy₂, hy₂g⟩ := Set.not_subset.1 hhg
    exact ⟨y₁, y₂, ⟨by simp [hxh, hy₁h], by simp [hxg, hy₁]⟩,
      ⟨by simp [hxg, hy₂g], by simp [hxh, hy₂]⟩⟩
  · obtain ⟨y₁, hy₁⟩ : hᶜ.Nonempty := Set.nonempty_compl.2 h1
    obtain ⟨y₂, hy₂⟩ := g0
    refine ⟨y₁, y₂, ⟨by simp_all, fun hh => ?_⟩,
      ⟨by simp [hxg, hy₂], by simp [hxh, hs hy₂]⟩⟩
    simp only [crosses_mk] at hh
    exact hy₁ (hs (by tauto))

/-- Both defects' points have the two partners, for the joint defect. -/
theorem exists_partners {h g : Set X} (h1 : h ≠ Set.univ) (h0 : h.Nonempty) (g0 : g.Nonempty)
    (g1 : g ≠ Set.univ) {x : X} (hx : x ∈ jointDefect h g) :
    ∃ y₁ y₂, (Crosses h s(x, y₁) ∧ ¬ Crosses g s(x, y₁)) ∧
      (Crosses g s(x, y₂) ∧ ¬ Crosses h s(x, y₂)) := by
  rw [jointDefect_eq_union] at hx
  rcases hx with hx | hx
  · exact exists_partners_of_mem_defect h1 g0 g1 hx
  · obtain ⟨y₁, y₂, a, b⟩ := exists_partners_of_mem_defect g1 h0 h1 hx
    exact ⟨y₂, y₁, b, a⟩

/-! ### Streams that start with a finite list -/

/-- The stream that first lists `L` and then continues with `Q`. -/
def prefixThen {α : Type*} (L : List α) (Q : ℕ → α) : ℕ → α := fun t =>
  if h : t < L.length then L[t] else Q (t - L.length)

/-- Inside the prefix, the stream reads the list. -/
theorem prefixThen_of_lt {α : Type*} {L : List α} {Q : ℕ → α} {t : ℕ} (h : t < L.length) :
    prefixThen L Q t = L[t] := by
  simp [prefixThen, h]

/-- After the prefix, the stream reads the tail, shifted by the prefix length. -/
theorem prefixThen_of_ge {α : Type*} {L : List α} {Q : ℕ → α} {t : ℕ} (h : L.length ≤ t) :
    prefixThen L Q t = Q (t - L.length) := by
  simp [prefixThen, not_lt.2 h]

/-- Splitting a list into two parts: an index below the first part lands in the first part. -/
theorem prefixThen_append_left {α : Type*} {L₁ L₂ : List α} {Q : ℕ → α} {t : ℕ}
    (h : t < L₁.length) : prefixThen (L₁ ++ L₂) Q t ∈ L₁ := by
  rw [prefixThen_of_lt (by simp; omega), List.getElem_append_left h]
  exact List.getElem_mem _

/-- An index in the second part lands in the second part. -/
theorem prefixThen_append_right {α : Type*} {L₁ L₂ : List α} {Q : ℕ → α} {t : ℕ}
    (h : L₁.length ≤ t) (h' : t < L₁.length + L₂.length) :
    prefixThen (L₁ ++ L₂) Q t ∈ L₂ := by
  rw [prefixThen_of_lt (by simp; omega), List.getElem_append_right h]
  exact List.getElem_mem _

/-- A member of the list is some value of the stream. -/
theorem exists_prefixThen_eq {α : Type*} {L : List α} {Q : ℕ → α} {a : α} (h : a ∈ L) :
    ∃ t, prefixThen L Q t = a := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 h
  exact ⟨t, prefixThen_of_lt ht⟩

/-- **Theorem 5.1(a), (ii) implies (iii), contrapositive.** If the joint defect of two
nonempty proper hypotheses has at most `2k` points, one stream is a `k`-corrupted contrastive
presentation of both. -/
theorem exists_shared_presentation [Countable X] {h g : Set X} (h0 : h.Nonempty)
    (h1 : h ≠ Set.univ) (g0 : g.Nonempty) (g1 : g ≠ Set.univ) {k : ℕ}
    (hk : (jointDefect h g).encard ≤ ((2 * k : ℕ) : ℕ∞)) :
    ∃ P : ℕ → Sym2 X, IsCtrPresentation k h P ∧ IsCtrPresentation k g P := by
  classical
  set D := jointDefect h g with hD
  have hfin : D.Finite := Set.finite_of_encard_le_coe hk
  set Df := hfin.toFinset with hDf
  have hcard : Df.card ≤ 2 * k := by
    have := hfin.encard_eq_coe_toFinset_card
    rw [this] at hk
    exact_mod_cast hk
  obtain ⟨D₁, hD₁sub, hD₁card⟩ := Finset.exists_subset_card_eq (s := Df)
    (show Df.card / 2 ≤ Df.card from Nat.div_le_self _ _)
  set D₂ := Df \ D₁ with hD₂
  have hD₂card : D₂.card ≤ k := by
    rw [hD₂, Finset.card_sdiff_of_subset hD₁sub]
    omega
  have hD₁k : D₁.card ≤ k := by omega
  choose! y₁ y₂ hy using fun x (hx : x ∈ D) => exists_partners h1 h0 g0 g1 hx
  have hmemD : ∀ x, x ∈ Df → x ∈ D := fun x hx => hfin.mem_toFinset.1 hx
  set L₁ : List (Sym2 X) := D₁.toList.map fun x => s(x, y₁ x) with hL₁
  set L₂ : List (Sym2 X) := D₂.toList.map fun x => s(x, y₂ x) with hL₂
  have hL₁len : L₁.length = D₁.card := by simp [hL₁]
  have hL₂len : L₂.length = D₂.card := by simp [hL₂]
  have hL₁p : ∀ p ∈ L₁, Crosses h p ∧ ¬ Crosses g p := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact (hy x (hmemD x (hD₁sub (Finset.mem_toList.1 hx)))).1
  have hL₂p : ∀ p ∈ L₂, Crosses g p ∧ ¬ Crosses h p := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact (hy x (hmemD x (Finset.sdiff_subset (Finset.mem_toList.1 hx)))).2
  -- the continuation, which uses only common crossings
  obtain ⟨c, hc⟩ := exists_mem_jointCrossing h0 h1 g0 g1
  have hsub : ((h ∪ g) \ D) ∪ {c} ⊆ pointsOf (jointCrossing h g) := by
    rintro x (⟨hx, hxD⟩ | rfl)
    · by_contra hxV
      exact hxD ⟨hx, hxV⟩
    · exact hc
  obtain ⟨Q, hQ, hQcov⟩ := (exists_covering_stream_iff (E := jointCrossing h g)
    (Set.to_countable _) ⟨c, Or.inr rfl⟩).2 hsub
  set P := prefixThen (L₁ ++ L₂) Q with hP
  -- every point of `h ∪ g` is covered
  have hcov : ∀ x ∈ h ∪ g, ∃ t, x ∈ P t := by
    intro x hx
    by_cases hxD : x ∈ D
    · have hxDf : x ∈ Df := hfin.mem_toFinset.2 hxD
      by_cases hx1 : x ∈ D₁
      · obtain ⟨t, ht⟩ := exists_prefixThen_eq (L := L₁ ++ L₂) (Q := Q) (a := s(x, y₁ x))
          (List.mem_append_left _ (List.mem_map_of_mem (f := fun x => s(x, y₁ x))
            (Finset.mem_toList.2 hx1)))
        exact ⟨t, by rw [hP, ht]; exact Sym2.mem_mk_left _ _⟩
      · have hx2 : x ∈ D₂ := Finset.mem_sdiff.2 ⟨hxDf, hx1⟩
        obtain ⟨t, ht⟩ := exists_prefixThen_eq (L := L₁ ++ L₂) (Q := Q) (a := s(x, y₂ x))
          (List.mem_append_right _ (List.mem_map_of_mem (f := fun x => s(x, y₂ x))
            (Finset.mem_toList.2 hx2)))
        exact ⟨t, by rw [hP, ht]; exact Sym2.mem_mk_left _ _⟩
    · obtain ⟨t, ht⟩ := hQcov x (Or.inl ⟨hx, hxD⟩)
      refine ⟨t + (L₁ ++ L₂).length, ?_⟩
      rw [hP, prefixThen_of_ge (by omega), Nat.add_sub_cancel]
      exact ht
  have hQh : ∀ t, Crosses h (Q t) ∧ Crosses g (Q t) := hQ
  have hlen : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append
  refine ⟨P, ⟨?_, fun x hx => hcov x (Or.inl hx)⟩, ⟨?_, fun x hx => hcov x (Or.inr hx)⟩⟩
  · -- corrupt for `h`: only the second block
    have hsubset : corruptTimes h P ⊆ ↑(Finset.Ico L₁.length (L₁.length + L₂.length)) := by
      intro t ht
      simp only [Finset.coe_Ico, Set.mem_Ico]
      by_contra hno
      apply ht
      by_cases ht1 : t < L₁.length
      · exact (hL₁p _ (prefixThen_append_left ht1)).1
      · have : L₁.length + L₂.length ≤ t := by omega
        rw [hP, prefixThen_of_ge (by omega)]
        exact (hQh _).1
    refine (Set.encard_le_encard hsubset).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.card_Ico]
    norm_cast
    omega
  · -- corrupt for `g`: only the first block
    have hsubset : corruptTimes g P ⊆ ↑(Finset.range L₁.length) := by
      intro t ht
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hno
      apply ht
      by_cases ht2 : t < L₁.length + L₂.length
      · exact (hL₂p _ (prefixThen_append_right (by omega) ht2)).1
      · rw [hP, prefixThen_of_ge (by omega)]
        exact (hQh _).2
    refine (Set.encard_le_encard hsubset).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
    norm_cast
    omega

end LeanInterp.LearningInTheLimit
