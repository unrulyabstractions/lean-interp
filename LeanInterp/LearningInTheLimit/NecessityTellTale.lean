import LeanInterp.LearningInTheLimit.FinIdentification
import LeanInterp.LearningInTheLimit.Angluin

/-!
# Necessity of robust tell-tale sets (Theorem 5.2, condition (II))

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, proof of Theorem 5.2, necessity.

**Plain intuition.** Suppose `g` has no robust tell-tale set. Then for every finite set `T` of
points of `g` there is a member `f ⊊ g` that misses at most `2k` points of `T`. A compactness
argument fixes one set `L ⊆ g` of at most `2k` points such that members `f ⊊ g` that miss `L`
and contain more and more of `g \ L` exist.

The adversary first spends at most `k` pairs to cover `L`. Both `g` and each such `f` count
those pairs as corrupt, which is allowed. After that, every pair has the form `{x, y₀}` with
`x ∈ g \ L` and `y₀ ∉ g`. Such a pair is valid for `g` and for every `f` that contains `x`. The
rest of the stream is therefore a text of `g \ L` or of `f`. So the contrastive identifier gives
a **text** identifier for the class `{g \ L} ∪ {f}`, which would have no tell-tale set for
`g \ L`. That contradicts Angluin's theorem.

## Main declarations

* `exists_limit_set`: the compactness step.
* `false_of_approximants`: the reduction to Angluin's theorem.
* `robustTellTale_of_ctrIdentifiable`: necessity of (II) at every finite budget.
-/

namespace LeanInterp.LearningInTheLimit

variable {X : Type*}

/-! ### The compactness step -/

/-- Pointwise limits of subsets with at most `2k` points. If `g` has no robust tell-tale set
there is one set `L ⊆ g` of at most `2k` points and, for every finite `T ⊆ g`, a member
`f ⊊ g` that misses `L` and contains `T \ L`. -/
theorem exists_limit_set [Countable X] {C : Set (Set X)} {g : Set X} (g0 : g.Nonempty) {k : ℕ}
    (hneg : ∀ T : Finset X, (T : Set X) ⊆ g →
      ∃ f ∈ C, f ⊂ g ∧ ((T : Set X) \ f).encard ≤ ((2 * k : ℕ) : ℕ∞)) :
    ∃ L : Finset X, (L : Set X) ⊆ g ∧ L.card ≤ 2 * k ∧ ∀ T : Set X, T.Finite → T ⊆ g →
      ∃ f ∈ C, f ⊂ g ∧ Disjoint f L ∧ T \ L ⊆ f := by
  classical
  obtain ⟨e, he⟩ := (Set.to_countable g).exists_eq_range g0
  let Tn : ℕ → Finset X := fun n => (Finset.range n).image e
  have hTn : ∀ n, (Tn n : Set X) ⊆ g := fun n x hx => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact he ▸ Set.mem_range_self i
  choose f hfC hfg hfcard using fun n => hneg (Tn n) (hTn n)
  let M : ℕ → Set X := fun n => (Tn n : Set X) \ f n
  let χ : ℕ → X → Bool := fun n x => decide (x ∈ M n)
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_univ (X := X → Bool)).tendsto_subseq
    (x := χ) (fun n => Set.mem_univ _)
  have hev : ∀ x, ∀ᶠ n in Filter.atTop, χ (φ n) x = a x := by
    intro x
    have h1 := (tendsto_pi_nhds.1 hlim x).eventually
      ((isOpen_discrete ({a x} : Set Bool)).mem_nhds rfl)
    exact h1.mono fun n hn => hn
  let Ls : Set X := {x | a x = true}
  have hLM : ∀ x ∈ Ls, ∀ᶠ n in Filter.atTop, x ∈ M (φ n) := by
    intro x hx
    refine (hev x).mono fun n hn => ?_
    have : χ (φ n) x = true := hn.trans hx
    simpa [χ] using this
  have hLg : Ls ⊆ g := by
    intro x hx
    obtain ⟨n, hn⟩ := (hLM x hx).exists
    exact hTn _ hn.1
  have hLcard : Ls.encard ≤ ((2 * k : ℕ) : ℕ∞) := by
    by_contra hgt
    rw [not_le] at hgt
    have hle : ((2 * k + 1 : ℕ) : ℕ∞) ≤ Ls.encard := by
      generalize Ls.encard = e at hgt ⊢
      induction e using ENat.recTopCoe with
      | top => exact le_top
      | coe m => exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hgt)
    obtain ⟨Z, hZ, hZc⟩ := Set.exists_subset_encard_eq hle
    have hZfin : Z.Finite := Set.finite_of_encard_eq_coe hZc
    have hall : ∀ᶠ n in Filter.atTop, ∀ x ∈ hZfin.toFinset, x ∈ M (φ n) :=
      (Filter.eventually_all_finset _).2 fun x hx => hLM x (hZ (hZfin.mem_toFinset.1 hx))
    obtain ⟨n, hn⟩ := hall.exists
    have hsub : Z ⊆ M (φ n) := fun x hx => hn x (hZfin.mem_toFinset.2 hx)
    have h1 := (Set.encard_le_encard hsub).trans (hfcard (φ n))
    rw [hZc] at h1
    have : ((2 * k + 1 : ℕ) : ℕ∞) ≤ ((2 * k : ℕ) : ℕ∞) := h1
    exact absurd (by exact_mod_cast this) (by omega)
  have hLfin : Ls.Finite := Set.finite_of_encard_le_coe hLcard
  refine ⟨hLfin.toFinset, by simpa using hLg, ?_, ?_⟩
  · have := hLfin.encard_eq_coe_toFinset_card
    rw [this] at hLcard
    exact_mod_cast hLcard
  · intro T hT hTg
    have hU : (T ∪ Ls).Finite := hT.union hLfin
    have h1 : ∀ᶠ n in Filter.atTop, ∀ x ∈ hU.toFinset, χ (φ n) x = a x :=
      (Filter.eventually_all_finset _).2 fun x _ => hev x
    have h2 : ∀ᶠ n in Filter.atTop, T ⊆ (Tn (φ n) : Set X) := by
      have : ∀ x ∈ hT.toFinset, ∀ᶠ n in Filter.atTop, x ∈ (Tn (φ n) : Set X) := by
        intro x hx
        obtain ⟨i, hi⟩ : x ∈ Set.range e := he ▸ hTg (hT.mem_toFinset.1 hx)
        refine (Filter.eventually_ge_atTop (i + 1)).mono fun n hn => ?_
        refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_range.2 ?_, hi⟩)
        exact lt_of_lt_of_le hn (hφ.id_le n)
      have := (Filter.eventually_all_finset _).2 this
      exact this.mono fun n hn x hx => hn x (hT.mem_toFinset.2 hx)
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    refine ⟨f (φ n), hfC _, hfg _, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro x hxf hxL
      have hxL' : x ∈ Ls := by simpa using hxL
      have hx := hn1 x (hU.mem_toFinset.2 (Or.inr hxL'))
      have : χ (φ n) x = true := hx.trans hxL'
      have hxM : x ∈ M (φ n) := by simpa [χ] using this
      exact hxM.2 hxf
    · intro x ⟨hxT, hxL⟩
      have hxL' : x ∉ Ls := by simpa using hxL
      have hx := hn1 x (hU.mem_toFinset.2 (Or.inl hxT))
      have hxa : a x = false := by simpa [Ls] using hxL'
      have : χ (φ n) x = false := hx.trans hxa
      have hxM : x ∉ M (φ n) := by simpa [χ] using this
      by_contra hxf
      exact hxM ⟨hn2 hxT, hxf⟩

/-! ### The reduction to Angluin's theorem -/

/-- Pairs that together mention every point of `L`: slot `i` holds the `2i`-th and `(2i+1)`-th
points of `L`, and the last slot of an odd-sized `L` is completed with `y₀`. There are
`⌈|L|/2⌉` pairs, so at most `k` when `|L| ≤ 2k`. No slot is empty, so no pair repeats one point
(see `coverPairs_not_isDiag`). -/
noncomputable def coverPairs (L : Finset X) (y₀ : X) : List (Sym2 X) :=
  (List.range ((L.card + 1) / 2)).map fun i =>
    s(L.toList.getD (2 * i) y₀, L.toList.getD (2 * i + 1) y₀)

/-- The number of covering pairs is at most `k` when `L` has at most `2k` points. -/
theorem length_coverPairs_le {L : Finset X} {k : ℕ} (hL : L.card ≤ 2 * k) (y₀ : X) :
    (coverPairs L y₀).length ≤ k := by
  simp only [coverPairs, List.length_map, List.length_range]
  omega

/-- Every point of `L` appears in a pair of `coverPairs`. -/
theorem subset_listPoints_coverPairs (L : Finset X) (y₀ : X) :
    (L : Set X) ⊆ listPoints (coverPairs L y₀) := by
  intro x hx
  obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hx)
  have hjc : j < L.card := by simpa using hj
  refine ⟨s(L.toList.getD (2 * (j / 2)) y₀, L.toList.getD (2 * (j / 2) + 1) y₀), ?_, ?_⟩
  · exact List.mem_map.2 ⟨j / 2, List.mem_range.2 (by omega), rfl⟩
  · rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
    · have : 2 * (j / 2) = j := by omega
      rw [this, List.getD_eq_getElem _ _ hj, hjx]
      exact Sym2.mem_mk_left _ _
    · have : 2 * (j / 2) + 1 = j := by omega
      rw [this, List.getD_eq_getElem _ _ hj, hjx]
      exact Sym2.mem_mk_right _ _

/-- The covering pairs are genuine two-point pairs when `L ⊆ g` and `y₀ ∉ g`. The paper's pairs
have two distinct points, so the adversary stays inside the paper's model. -/
theorem coverPairs_not_isDiag {L : Finset X} {g : Set X} {y₀ : X} (hLg : (L : Set X) ⊆ g)
    (hy : y₀ ∉ g) : ∀ p ∈ coverPairs L y₀, ¬ p.IsDiag := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
  have hi' : i < (L.card + 1) / 2 := List.mem_range.1 hi
  have hlen : 2 * i < L.toList.length := by simp; omega
  have hmem : L.toList[2 * i] ∈ L := Finset.mem_toList.1 (List.getElem_mem hlen)
  rw [List.getD_eq_getElem _ _ hlen]
  rintro (hd : L.toList[2 * i] = L.toList.getD (2 * i + 1) y₀)
  by_cases h2 : 2 * i + 1 < L.toList.length
  · rw [List.getD_eq_getElem _ _ h2] at hd
    have := (L.nodup_toList).getElem_inj_iff.1 hd
    omega
  · rw [List.getD_eq_default _ _ (by omega)] at hd
    exact hy (hd ▸ hLg hmem)

/-- The stream of pairs `{eₙ, y₀}` after the covering pairs of `L`. -/
def adversaryStream (τ : List (Sym2 X)) (y₀ : X) (e : ℕ → X) : ℕ → Sym2 X :=
  prefixThen τ fun t => s(e t, y₀)

/-- The prefix of the adversary stream is the covering pairs followed by pairs `{x, y₀}`. -/
theorem streamPrefix_adversaryStream (τ : List (Sym2 X)) (y₀ : X) (e : ℕ → X) (n : ℕ) :
    streamPrefix (adversaryStream τ y₀ e) (τ.length + n) =
      τ ++ (streamPrefix e n).map fun x => s(x, y₀) := by
  rw [adversaryStream, streamPrefix_prefixThen]
  congr 1
  simp only [streamPrefix, List.map_ofFn]
  rfl

/-- Every pair of the adversary stream is a genuine two-point pair, when `L ⊆ g`, `y₀ ∉ g` and
`e` lists points of `g`. The reduction below applies the identifier only to such streams. -/
theorem adversaryStream_not_isDiag {L : Finset X} {g : Set X} {y₀ : X} {e : ℕ → X}
    (hLg : (L : Set X) ⊆ g) (hy : y₀ ∉ g) (he : ∀ n, e n ∈ g) (t : ℕ) :
    ¬ (adversaryStream (coverPairs L y₀) y₀ e t).IsDiag := by
  unfold adversaryStream
  by_cases ht : t < (coverPairs L y₀).length
  · rw [prefixThen_of_lt ht]
    exact coverPairs_not_isDiag hLg hy _ (List.getElem_mem ht)
  · rw [prefixThen_of_ge (not_lt.1 ht)]
    rintro (hd : e _ = y₀)
    exact hy (hd ▸ he _)

/-- The adversary stream is a `k`-corrupted contrastive presentation of `S ⊆ g` when `e` lists
only points of `S` and `L` together with `e` covers `S`, and `y₀ ∉ g`. Only the first `k` pairs
can be corrupt. -/
theorem isCtrPresentation_adversaryStream {S : Set X} {L : Finset X} {k : ℕ} {y₀ : X}
    (hy : y₀ ∉ S) (hL : L.card ≤ 2 * k) {e : ℕ → X} (heS : ∀ n, e n ∈ S)
    (hcov : S ⊆ Set.range e ∪ L) :
    IsCtrPresentation k S (adversaryStream (coverPairs L y₀) y₀ e) := by
  refine ⟨?_, fun x hx => ?_⟩
  · have hsub : corruptTimes S (adversaryStream (coverPairs L y₀) y₀ e) ⊆
        ↑(Finset.range (coverPairs L y₀).length) := by
      intro t ht
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hno
      apply ht
      rw [adversaryStream, prefixThen_of_ge (not_lt.1 hno)]
      simp only [crosses_mk]
      exact ⟨fun _ => hy, fun _ => heS _⟩
    refine (Set.encard_le_encard hsub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
    exact_mod_cast length_coverPairs_le hL y₀
  · rcases hcov hx with ⟨n, rfl⟩ | hxL
    · refine ⟨(coverPairs L y₀).length + n, ?_⟩
      rw [adversaryStream, prefixThen_of_ge (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact Sym2.mem_mk_left _ _
    · obtain ⟨p, hp, hxp⟩ := subset_listPoints_coverPairs L y₀ hxL
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hp
      exact ⟨t, by rw [adversaryStream, prefixThen_of_lt ht]; exact hxp⟩

/-- **The reduction.** Let `g ∈ C` and let `L ⊆ g` have at most `2k` points. Suppose that for every
finite `T ⊆ g` some member `f ⊊ g` misses `L` and contains `T \ L`. Then `C` is not identifiable
at budget `k`. -/
theorem false_of_approximants [Countable X] {C : Set (Set X)} (hC : ProperClass C) {k : ℕ}
    (hid : CtrIdentifiable k C) {g : Set X} (hg : g ∈ C) (L : Finset X)
    (hLk : L.card ≤ 2 * k)
    (happ : ∀ T : Set X, T.Finite → T ⊆ g →
      ∃ f ∈ C, f ⊂ g ∧ Disjoint f (L : Set X) ∧ T \ L ⊆ f) : False := by
  classical
  obtain ⟨I, hI⟩ := hid
  obtain ⟨y₀, hy₀⟩ : gᶜ.Nonempty := Set.nonempty_compl.2 (hC g hg).2
  let τ := coverPairs L y₀
  let J : Identifier X X := fun l => I (τ ++ l.map fun x => s(x, y₀))
  -- `J` identifies from texts every member that lies in `g`
  have hJ : ∀ S ∈ C, S ⊆ g → ∀ e : ℕ → X, (∀ n, e n ∈ S) → S ⊆ Set.range e ∪ L →
      ∃ N, ∀ n ≥ N, J (streamPrefix e n) = S := by
    intro S hS hSg e heS hcov
    have hy : y₀ ∉ S := fun h => hy₀ (hSg h)
    obtain ⟨N, hN⟩ := hI S hS _ (isCtrPresentation_adversaryStream hy hLk heS hcov)
    refine ⟨N, fun n hn => ?_⟩
    have := hN (τ.length + n) (le_trans hn (Nat.le_add_left _ _))
    rwa [streamPrefix_adversaryStream] at this
  -- the target `g \ L`
  let G' : Set X := g \ L
  obtain ⟨f₀, hf₀C, hf₀g, hf₀L, -⟩ := happ ∅ Set.finite_empty (Set.empty_subset _)
  have hG'ne : G'.Nonempty := by
    obtain ⟨x, hx⟩ := (hC f₀ hf₀C).1
    exact ⟨x, hf₀g.subset hx, fun h => Set.disjoint_left.1 hf₀L hx h⟩
  obtain ⟨e₀, he₀⟩ := (Set.to_countable G').exists_eq_range hG'ne
  have hJg : ∃ N, ∀ n ≥ N, J (streamPrefix e₀ n) = g := by
    refine hJ g hg Set.Subset.rfl e₀ (fun n => (he₀ ▸ Set.mem_range_self n : e₀ n ∈ G').1) ?_
    intro x hx
    by_cases hxL : x ∈ (L : Set X)
    · exact Or.inr hxL
    · exact Or.inl (he₀ ▸ (⟨hx, hxL⟩ : x ∈ G'))
  -- `G'` is not itself a member of `C` below `g`
  have hG'C : ¬ (G' ∈ C ∧ G' ⊂ g) := by
    rintro ⟨hG'C, hG'g⟩
    obtain ⟨N, hN⟩ := hJ G' hG'C hG'g.subset e₀
      (fun n => he₀ ▸ Set.mem_range_self n) (fun x hx => Or.inl (he₀ ▸ hx))
    obtain ⟨N', hN'⟩ := hJg
    exact hG'g.ne ((hN (max N N') (le_max_left _ _)).symm.trans
      (hN' (max N N') (le_max_right _ _)))
  -- the text identifier
  let D : Set (Set X) := insert G' {f | f ∈ C ∧ f ⊂ g ∧ Disjoint f (L : Set X)}
  let J' : Identifier X X := fun l => if J l = g then G' else J l
  have hD : TxtIdentifiable 0 D := by
    refine ⟨J', fun S hS e he => ?_⟩
    have he' := isCorruptedText_zero_iff.1 he
    rcases hS with rfl | ⟨hSC, hSg, hSL⟩
    · obtain ⟨N, hN⟩ := hJ g hg Set.Subset.rfl e
        (fun n => (he' ▸ Set.mem_range_self n : e n ∈ G').1)
        (fun x hx => by
          by_cases hxL : x ∈ (L : Set X)
          · exact Or.inr hxL
          · exact Or.inl (he' ▸ (⟨hx, hxL⟩ : x ∈ G')))
      exact ⟨N, fun n hn => by simp only [J', hN n hn, ite_true]⟩
    · by_cases hSG : S = G'
      · subst hSG
        obtain ⟨N, hN⟩ := hJ g hg Set.Subset.rfl e
          (fun n => (he' ▸ Set.mem_range_self n : e n ∈ G').1)
          (fun x hx => by
            by_cases hxL : x ∈ (L : Set X)
            · exact Or.inr hxL
            · exact Or.inl (he' ▸ (⟨hx, hxL⟩ : x ∈ G')))
        exact ⟨N, fun n hn => by simp only [J', hN n hn, ite_true]⟩
      · obtain ⟨N, hN⟩ := hJ S hSC hSg.subset e (fun n => he' ▸ Set.mem_range_self n)
          (fun x hx => Or.inl (he' ▸ hx))
        exact ⟨N, fun n hn => by simp [J', hN n hn, hSg.ne]⟩
  obtain ⟨T, hTfin, hTG, hT⟩ := tellTale_of_txtIdentifiable_zero hD G' (Set.mem_insert _ _)
  obtain ⟨f, hfC, hfg, hfL, hTf⟩ := happ T hTfin (hTG.trans Set.sdiff_subset)
  have hTf' : T ⊆ f := fun x hx => hTf ⟨hx, (hTG hx).2⟩
  have hfG : f ⊆ G' := fun x hx => ⟨hfg.subset hx, fun h => Set.disjoint_left.1 hfL hx h⟩
  by_cases hfeq : f = G'
  · exact hG'C ⟨hfeq ▸ hfC, hfeq ▸ hfg⟩
  · exact hT f (Set.mem_insert_of_mem _ ⟨hfC, hfg, hfL⟩) hTf' (lt_of_le_of_ne hfG hfeq)

/-- **Theorem 5.2, necessity of (II) for finite `k`.** -/
theorem robustTellTale_of_ctrIdentifiable [Countable X] {C : Set (Set X)} {k : ℕ}
    (hC : ProperClass C) (hid : CtrIdentifiable k C) : RobustTellTale k C := by
  intro g hg
  by_contra hno
  push Not at hno
  have hneg : ∀ T : Finset X, (T : Set X) ⊆ g →
      ∃ f ∈ C, f ⊂ g ∧ ((T : Set X) \ f).encard ≤ ((2 * k : ℕ) : ℕ∞) := by
    intro T hT
    obtain ⟨f, hf, hfg, hlt⟩ := hno T hT
    exact ⟨f, hf, hfg, (enat_lt_succ_iff _ _).1 hlt⟩
  obtain ⟨L, -, hLk, happ⟩ := exists_limit_set (C := C) (hC g hg).1 hneg
  exact false_of_approximants hC hid hg L hLk happ

end LeanInterp.LearningInTheLimit
