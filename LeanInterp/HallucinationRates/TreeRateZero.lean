import LeanInterp.HallucinationRates.Basic

/-!
# Hallucination can be sparse: a collection generatable at rate zero (upper bound)

Paper: Panigrahi, Wei and Zhang (arXiv 2607.23361), Theorem 1.1, Section 3.1, Lemmas 3.1 and 3.2.

**Plain intuition.** Think of the infinite binary tree. A node at depth `d` owns a block of `d`
strings. A language is built from an infinite path from the root: it contains the whole block of
every node on the path and nothing else. If the adversary shows one string of a block, the whole
block belongs to the target language. So the generator names an unseen string of the same block.
It is wrong only when the adversary has just shown the last string of a block. A path
contains blocks of sizes `1, 2, 3, …`, so at most about `√(2t)` blocks are complete after `t`
examples. The wrong steps are sparse: their fraction tends to `0`.

## Main declarations

* `Str`: the universe, pairs `(node, index)` of a node of the binary tree and a position.
* `pathPrefix P k`: the node at depth `k + 1` on the path `P`.
* `rayLanguage P`: the language of the path `P`.
* `treeCollection`: the collection `C₀` of the paper.
* `treeGenerator`: the generator of Lemma 3.1.
* `treeCollection_betaGeneratable_zero`: `C₀` is `0`-generatable (Lemma 3.1).
-/

namespace LeanInterp.HallucinationRates

/-- The universe of the collection `C₀`: a string is a pair `(v, j)` of a node `v` of the binary
tree (a list of left/right choices from the root) and an index `j`. Only the pairs with
`j ≤ |v|` occur in languages. -/
abbrev Str := List Bool × ℕ

/-- The node reached from the root by the first `k` choices of the infinite path `P`. -/
def pathPrefix (P : ℕ → Bool) (k : ℕ) : List Bool := (List.range k).map P

/-- The length of `pathPrefix P k` is `k`. -/
@[simp] theorem length_pathPrefix (P : ℕ → Bool) (k : ℕ) : (pathPrefix P k).length = k := by
  simp [pathPrefix]

/-- The block `S_v` of a node `v`: the `|v| + 1` strings `(v, 0), …, (v, |v|)`. The root has
depth `1` and a block of size `1`, a node at depth `d` has a block of size `d`. -/
def block (v : List Bool) : Set Str := {x | x.1 = v ∧ x.2 ≤ v.length}

/-- The language `L_P` of an infinite path `P`: the union of the blocks of the nodes on `P`. -/
def rayLanguage (P : ℕ → Bool) : Set Str :=
  {x | x.1 = pathPrefix P x.1.length ∧ x.2 ≤ x.1.length}

/-- The collection `C₀` of Theorem 1.1: one language for every infinite path of the tree. -/
def treeCollection : Set (Set Str) := Set.range rayLanguage

/-- A string of a path language lies in the block of its own node. -/
theorem mem_rayLanguage_iff {P : ℕ → Bool} {x : Str} :
    x ∈ rayLanguage P ↔ x.1 = pathPrefix P x.1.length ∧ x.2 ≤ x.1.length := Iff.rfl

/-- **Lemma 3.2.** If a string belongs to a language of `C₀`, so does its whole block. -/
theorem block_subset_of_mem {P : ℕ → Bool} {x : Str} (hx : x ∈ rayLanguage P) :
    block x.1 ⊆ rayLanguage P := by
  rintro y ⟨hy1, hy2⟩
  refine ⟨?_, ?_⟩
  · rw [hy1]; exact hx.1
  · rw [hy1]; exact hy2

/-! ### The generator of Lemma 3.1 -/

/-- Some string not in the list `l` (the universe is infinite). -/
noncomputable def fresh (l : List Str) : Str :=
  Classical.choose (Infinite.exists_notMem_finset l.toFinset)

/-- The string `fresh l` is not in `l`. -/
theorem fresh_notMem (l : List Str) : fresh l ∉ l := by
  have := Classical.choose_spec (Infinite.exists_notMem_finset l.toFinset)
  simpa [fresh] using this

open Classical in
/-- **The generator of Lemma 3.1.** After seeing the examples `l`, look at the node of the last
example. If its block still has an unseen string, name the first one. Otherwise name any unseen
string. -/
noncomputable def treeGenerator : Generator Str where
  out l :=
    match l.getLast? with
    | none => fresh l
    | some x =>
      if h : ∃ j, j ≤ x.1.length ∧ (x.1, j) ∉ l then (x.1, Nat.find h) else fresh l
  out_notMem l := by
    classical
    cases hl : l.getLast? with
    | none => simpa [hl] using fresh_notMem l
    | some x =>
      by_cases h : ∃ j, j ≤ x.1.length ∧ (x.1, j) ∉ l
      · simp only [h, dite_true]
        exact (Nat.find_spec h).2
      · simpa [hl, h] using fresh_notMem l

/-- The last of the first `t + 1` examples is `e t`. -/
theorem getLast?_prefixList (e : ℕ → Str) (t : ℕ) :
    (prefixList e (t + 1)).getLast? = some (e t) := by
  simp [prefixList, List.range_succ]

/-- If the last example's block has an unseen string, `treeGenerator` names one. -/
theorem treeGenerator_out_of_exists {l : List Str} {x : Str} (hl : l.getLast? = some x)
    (h : ∃ j, j ≤ x.1.length ∧ (x.1, j) ∉ l) :
    ∃ j, j ≤ x.1.length ∧ (x.1, j) ∉ l ∧ treeGenerator.out l = (x.1, j) := by
  classical
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, ?_⟩
  simp [treeGenerator, hl, h]

/-- **Lemma 3.1, key step.** If the generator is wrong at time `s + 1` on an enumeration of a path
language, then every string of the block of the latest example `e s` has already been shown. -/
theorem seen_block_of_not_correct {P : ℕ → Bool} {e : ℕ → Str}
    (hK : ∀ n, e n ∈ rayLanguage P) {s : ℕ}
    (hs : ¬ Correct (rayLanguage P) e treeGenerator (s + 1)) :
    ∀ j, j ≤ (e s).1.length → ((e s).1, j) ∈ seen e (s + 1) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨j, hj, hjn⟩ := hcon
  have hlast := getLast?_prefixList e s
  have hex : ∃ j, j ≤ (e s).1.length ∧ ((e s).1, j) ∉ prefixList e (s + 1) :=
    ⟨j, hj, fun h => hjn (mem_prefixList.1 h)⟩
  obtain ⟨j', hj', hnot, hout⟩ := treeGenerator_out_of_exists hlast hex
  apply hs
  have hout' : treeGenerator.outputAt e (s + 1) = ((e s).1, j') := hout
  refine ⟨?_, ?_⟩
  · rw [hout']
    exact block_subset_of_mem (hK s) ⟨rfl, hj'⟩
  · rw [hout']
    exact fun h => hnot (mem_prefixList.2 h)

/-! ### Counting the complete blocks -/

/-- Distinct natural numbers `k₁ < … < k_m` satisfy `(k₁+1) + … + (k_m+1) ≥ m (m+1) / 2`. -/
theorem card_mul_succ_le_sum (S : Finset ℕ) :
    S.card * (S.card + 1) ≤ 2 * ∑ k ∈ S, (k + 1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have haS : a ∉ S := fun h => lt_irrefl a (ha a h)
    have hsub : S ⊆ Finset.range a := fun k hk => Finset.mem_range.2 (ha k hk)
    have hcard : S.card ≤ a := by simpa using Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem haS, Finset.sum_insert haS]
    nlinarith

/-- **The sparse-error count.** If every step in the finset `T` of times is wrong, the latest
example `e s` of each time `s + 1 ∈ T` has a complete block, and the nodes are on the path of `P`,
then the node depths are distinct and the blocks are disjoint, so `m (m + 1) ≤ 2 t`. -/
theorem errorCount_mul_le {P : ℕ → Bool} {e : ℕ → Str} (he : IsEnumeration (rayLanguage P) e)
    (t : ℕ) :
    errorCount (rayLanguage P) e treeGenerator t *
      (errorCount (rayLanguage P) e treeGenerator t + 1) ≤ 2 * t := by
  classical
  set T := (Finset.Icc 1 t).filter (fun s => ¬ Correct (rayLanguage P) e treeGenerator s) with hT
  have hcount : errorCount (rayLanguage P) e treeGenerator t = T.card := by
    unfold errorCount; rfl
  have hmem : ∀ n, e n ∈ rayLanguage P := fun n => he.range_eq ▸ Set.mem_range_self n
  -- the depth of the latest example at a wrong time
  let depth : ℕ → ℕ := fun s => (e (s - 1)).1.length
  have hcomplete : ∀ s ∈ T, ∀ j, j ≤ depth s → (pathPrefix P (depth s), j) ∈ seen e s := by
    intro s hs j hj
    rw [hT, Finset.mem_filter, Finset.mem_Icc] at hs
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have := seen_block_of_not_correct hmem hs.2 j hj
    have hnode : (e s').1 = pathPrefix P (depth (s' + 1)) := by
      have := (hmem s').1
      simpa [depth] using this
    simpa [hnode] using this
  have hinj : Set.InjOn depth T := by
    intro s hs s' hs' hdep
    by_contra hne
    wlog hlt : s < s' generalizing s s'
    · exact this hs' hs hdep.symm (Ne.symm hne) (by omega)
    obtain ⟨j, hj, hx⟩ : ∃ j ≤ depth s, e (s' - 1) = (pathPrefix P (depth s), j) := by
      have hm := hmem (s' - 1)
      refine ⟨(e (s' - 1)).2, ?_, ?_⟩
      · have := hm.2
        simpa [depth, hdep] using this
      · ext
        · have := hm.1
          rw [this]; simp [depth, hdep]
        · rfl
    have hseen := hcomplete s hs j hj
    rw [← hx] at hseen
    obtain ⟨i, hi, hie⟩ := hseen
    have := he.injective hie
    have h1 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hs).1).1
    have h2 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hs').1).1
    change i < s at hi
    omega
  -- the blocks of the complete nodes are disjoint and all already shown
  let blk : ℕ → Finset Str := fun k => (Finset.range (k + 1)).image fun j => (pathPrefix P k, j)
  have hblk_card : ∀ k, (blk k).card = k + 1 := by
    intro k
    unfold blk
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
    simp
  have hdisj : ∀ k ∈ T.image depth, ∀ k' ∈ T.image depth, k ≠ k' → Disjoint (blk k) (blk k') := by
    intro k _ k' _ hkk'
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [blk, Finset.mem_image] at hx hx'
    obtain ⟨j, -, rfl⟩ := hx
    obtain ⟨j', -, h'⟩ := hx'
    have := congrArg (fun y => y.1.length) h'
    simp at this
    exact hkk' this.symm
  have hsub : (T.image depth).biUnion blk ⊆ (Finset.range t).image e := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨k, hk, hxk⟩ := hx
    rw [Finset.mem_image] at hk
    obtain ⟨s, hs, rfl⟩ := hk
    simp only [blk, Finset.mem_image, Finset.mem_range] at hxk
    obtain ⟨j, hj, rfl⟩ := hxk
    obtain ⟨i, hi, hie⟩ := hcomplete s hs j (by omega)
    have hs' : s ≤ t := (Finset.mem_Icc.1 (Finset.mem_filter.1 hs).1).2
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by simp at hi; omega), hie⟩
  have hcardimg : (T.image depth).card = T.card := Finset.card_image_of_injOn hinj
  have hsum : ∑ k ∈ T.image depth, (k + 1) ≤ t := by
    calc ∑ k ∈ T.image depth, (k + 1) = ∑ k ∈ T.image depth, (blk k).card :=
          Finset.sum_congr rfl fun k _ => (hblk_card k).symm
      _ = ((T.image depth).biUnion blk).card := (Finset.card_biUnion hdisj).symm
      _ ≤ ((Finset.range t).image e).card := Finset.card_le_card hsub
      _ ≤ t := by simpa using Finset.card_image_le (s := Finset.range t) (f := e)
  have := card_mul_succ_le_sum (T.image depth)
  rw [hcardimg] at this
  rw [hcount]
  omega

/-- The wrong fraction is at most `ε` once `t ≥ 2 / ε²`. -/
theorem errorCount_le_of_large {P : ℕ → Bool} {e : ℕ → Str}
    (he : IsEnumeration (rayLanguage P) e) {ε : ℝ} (hε : 0 < ε) {t : ℕ}
    (ht : 2 / ε ^ 2 ≤ t) :
    (errorCount (rayLanguage P) e treeGenerator t : ℝ) ≤ ε * t := by
  have h := errorCount_mul_le he t
  set m := errorCount (rayLanguage P) e treeGenerator t
  have hR : (m : ℝ) * (m + 1) ≤ 2 * t := by exact_mod_cast h
  have hε2 : 0 < ε ^ 2 := by positivity
  have h2 : 2 ≤ ε ^ 2 * t := by rwa [div_le_iff₀ hε2, mul_comm] at ht
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  by_contra hcon
  push Not at hcon
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_pos hε (lt_of_le_of_lt (by positivity) hcon), mul_nonneg ht0 hε.le]

/-- **Lemma 3.1.** The generator `treeGenerator` `0`-generates `C₀` in the limit. -/
theorem treeGenerator_rateAtMost_zero : treeGenerator.RateAtMost treeCollection 0 := by
  rw [rateAtMost_iff]
  rintro K ⟨P, rfl⟩ e he ε hε
  refine ⟨⌈2 / ε ^ 2⌉₊, fun t ht => ?_⟩
  have h1 : 2 / ε ^ 2 ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast ht)
  simpa using errorCount_le_of_large he hε h1

/-- **Lemma 3.1.** The collection `C₀` is `0`-generatable in the limit. -/
theorem treeCollection_betaGeneratable_zero : BetaGeneratable treeCollection 0 :=
  ⟨treeGenerator, treeGenerator_rateAtMost_zero⟩

end LeanInterp.HallucinationRates
