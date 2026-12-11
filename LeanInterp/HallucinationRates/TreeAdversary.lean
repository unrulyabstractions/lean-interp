import LeanInterp.HallucinationRates.TreeRateZero

/-!
# Finite error is impossible for the tree collection (lower bound)

Paper: Panigrahi, Wei and Zhang (arXiv 2607.23361), Theorem 1.1, Section 3.1, Lemma 3.3.

**Setting.** This file uses the tree collection `C₀` of `TreeRateZero`. A string is a pair `(v, j)`
of a tree node `v` (a list of left/right choices) and an index `j ≤ |v|`. The **block** of `v` is
the set of its `|v| + 1` strings. The language of an infinite path is the union of the blocks of
the nodes on the path. A **ray** is such an infinite path. As in the paper, a node `v` has depth
`|v| + 1`, so the root has depth `1` and its block has one string.

**Plain intuition.** The adversary grows a path of the binary tree, one stage per depth. In stage
`i` it shows the whole block of the current node `v_i`, which has `i + 1` strings. When the block
is complete, the generator names a string `z`. The adversary now chooses the child of `v_i` whose
subtree does not contain `z`. From then on every shown string lies below that child, so `z` is
not in the target language. If `z` lies in the block of a node on the path chosen so far, that
block was already shown in full, so the generator named a string it had seen. The generator is
wrong at the end of every stage, infinitely often.

## Main declarations

* `stageState G`: after the first `i` stages (numbered from `0`), the list of examples shown so
  far, the **history**, and the current node.
* `adversaryRay G`: the infinite path the adversary builds against `G`.
* `exists_adversary_tree`: against every generator, a target in `C₀` and an enumeration on
  which the generator is wrong at the end of every stage (Lemma 3.3).
* `not_generatableFiniteError_treeCollection`: `C₀` is not generatable with finite error.
* `theorem_1_1`: `C₀` is `0`-generatable but not generatable with finite error.
-/

namespace LeanInterp.HallucinationRates

/-- The block of the node `v` as a list in the order `(v, 0), (v, 1), …, (v, |v|)`. -/
def stageStrings (v : List Bool) : List Str := (List.range (v.length + 1)).map fun j => (v, j)

/-- The triangular numbers `0, 1, 3, 6, …`: the time at which stage `i` ends is `tri (i + 1)`. -/
def tri : ℕ → ℕ
  | 0 => 0
  | i + 1 => tri i + (i + 1)

/-- The triangular number `tri i` is at least `i`. -/
theorem le_tri (i : ℕ) : i ≤ tri i := by
  induction i with
  | zero => simp [tri]
  | succ i ih => simp only [tri]; omega

/-- The child to move to. Read the bit of the node of `z` at position `|v|`, using `false` if
there is none, and take the other child. -/
def nextBit (z : Str) (v : List Bool) : Bool := !(z.1.getD v.length false)

/-- **The child choice avoids `z`.** The path `v` followed by `nextBit z v` is not an initial
segment of the node of `z`. -/
theorem not_prefix_nextBit (z : Str) (v : List Bool) : ¬ (v ++ [nextBit z v]) <+: z.1 := by
  rintro ⟨w, hw⟩
  have h : z.1.getD v.length false = nextBit z v := by
    rw [← hw]
    simp [List.getD_eq_getElem?_getD]
  unfold nextBit at h
  cases hb : z.1.getD v.length false <;> simp at h

/-- The adversary's state after the first `i` stages: the examples shown so far and the current
node. In stage `i` it shows the block of the current node, then moves to the child that avoids
the string the generator names. -/
def stageState (G : Generator Str) : ℕ → List Str × List Bool
  | 0 => ([], [])
  | i + 1 =>
    let s := stageState G i
    let l := s.1 ++ stageStrings s.2
    (l, s.2 ++ [nextBit (G.out l) s.2])

/-- After `i` stages the current node is a list of `i` choices. -/
theorem stageState_node_length (G : Generator Str) (i : ℕ) : (stageState G i).2.length = i := by
  induction i with
  | zero => simp [stageState]
  | succ i ih => simp [stageState, ih]

/-- Stage `i` shows `i + 1` strings, so `tri i` strings have been shown after `i` stages. -/
theorem stageState_hist_length (G : Generator Str) (i : ℕ) :
    (stageState G i).1.length = tri i := by
  induction i with
  | zero => simp [stageState, tri]
  | succ i ih => simp [stageState, stageStrings, ih, tri, stageState_node_length]

/-- The history only grows by appending. -/
theorem stageState_hist_succ (G : Generator Str) (i : ℕ) :
    (stageState G (i + 1)).1 = (stageState G i).1 ++ stageStrings (stageState G i).2 := rfl

/-- The history after `i` stages is an initial segment of the history after `j ≥ i` stages. -/
theorem stageState_hist_prefix (G : Generator Str) {i j : ℕ} (h : i ≤ j) :
    (stageState G i).1 <+: (stageState G j).1 := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih => exact ih.trans ⟨_, (stageState_hist_succ G j).symm⟩

/-- After `i` stages, every shown string `(v, j)` has `|v| < i` and `j ≤ |v|`. -/
theorem stageState_hist_mem (G : Generator Str) (i : ℕ) :
    ∀ x ∈ (stageState G i).1, x.1.length < i ∧ x.2 ≤ x.1.length := by
  induction i with
  | zero => simp [stageState]
  | succ i ih =>
    intro x hx
    rw [stageState_hist_succ, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ⟨by have := (ih x hx).1; omega, (ih x hx).2⟩
    · simp only [stageStrings, List.mem_map, List.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp [stageState_node_length] at hj ⊢
      omega

/-- No string is shown twice by the adversary. -/
theorem stageState_hist_nodup (G : Generator Str) (i : ℕ) : (stageState G i).1.Nodup := by
  induction i with
  | zero => simp [stageState]
  | succ i ih =>
    rw [stageState_hist_succ, List.nodup_append]
    refine ⟨ih, ?_, ?_⟩
    · exact (List.nodup_range.map fun a b h => by simpa using h)
    · intro x hx y hy hxy
      subst hxy
      have h1 := (stageState_hist_mem G i x hx).1
      simp only [stageStrings, List.mem_map] at hy
      obtain ⟨j, -, rfl⟩ := hy
      simp [stageState_node_length] at h1

/-- The infinite path (ray) the adversary builds: `adversaryRay G k` is the choice it made in
stage `k`. -/
def adversaryRay (G : Generator Str) (k : ℕ) : Bool := ((stageState G (k + 1)).2).getD k false

/-- The current node after `i` stages is the first `i` choices of the adversary's path. -/
theorem stageState_node_eq (G : Generator Str) (i : ℕ) :
    (stageState G i).2 = pathPrefix (adversaryRay G) i := by
  induction i with
  | zero => simp [stageState, pathPrefix]
  | succ i ih =>
    have hr : adversaryRay G i = nextBit (G.out ((stageState G i).1 ++
        stageStrings (stageState G i).2)) (stageState G i).2 := by
      unfold adversaryRay
      simp only [stageState]
      rw [List.getD_append_right _ _ _ _ (by simp [stageState_node_length])]
      simp [stageState_node_length]
    simp only [stageState, pathPrefix, List.range_succ, List.map_append, List.map_cons,
      List.map_nil]
    rw [← hr]
    congr 1

/-- The adversary's enumeration: its `n`th example. The history after `n + 1` stages has more than
`n` entries, so the default value is never used. -/
def adversaryTreeEnum (G : Generator Str) (n : ℕ) : Str :=
  ((stageState G (n + 1)).1).getD n default

/-- The entries of an initial segment agree with the longer list. -/
theorem getD_eq_of_prefix {l₁ l₂ : List Str} (h : l₁ <+: l₂) {n : ℕ} (hn : n < l₁.length) :
    l₁.getD n default = l₂.getD n default := by
  obtain ⟨w, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hn]

/-- Any history long enough to contain position `n` reads the same example there. -/
theorem getD_hist_eq (G : Generator Str) {i n : ℕ} (hn : n < tri i) :
    ((stageState G i).1).getD n default = adversaryTreeEnum G n := by
  have hn' : n < tri (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n) (le_tri _)
  set m := max i (n + 1)
  have h1 := getD_eq_of_prefix (stageState_hist_prefix G (le_max_left i (n + 1)))
    (by rw [stageState_hist_length]; exact hn)
  have h2 := getD_eq_of_prefix (stageState_hist_prefix G (le_max_right i (n + 1)))
    (by rw [stageState_hist_length]; exact hn')
  unfold adversaryTreeEnum
  rw [h1, h2]

/-- The examples seen after `tri i` steps are exactly the history after `i` stages. -/
theorem prefixList_tri (G : Generator Str) (i : ℕ) :
    prefixList (adversaryTreeEnum G) (tri i) = (stageState G i).1 := by
  apply List.ext_getElem
  · simp [prefixList, stageState_hist_length]
  · intro n h1 h2
    have hn : n < tri i := by simpa [prefixList] using h1
    have := getD_hist_eq G hn
    rw [List.getD_eq_getElem _ _ h2] at this
    simpa [prefixList] using this.symm

/-- Every shown string lies in the language of the adversary's path. -/
theorem stageState_hist_subset (G : Generator Str) (i : ℕ) :
    ∀ x ∈ (stageState G i).1, x ∈ rayLanguage (adversaryRay G) := by
  induction i with
  | zero => simp [stageState]
  | succ i ih =>
    intro x hx
    rw [stageState_hist_succ, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih x hx
    · simp only [stageStrings, List.mem_map, List.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [stageState_node_eq] at hj ⊢
      simp only [length_pathPrefix] at hj ⊢
      exact ⟨by simp, by simp; omega⟩

/-- Every string of the path language is shown in some stage. -/
theorem mem_hist_of_mem_rayLanguage (G : Generator Str) {x : Str}
    (hx : x ∈ rayLanguage (adversaryRay G)) : x ∈ (stageState G (x.1.length + 1)).1 := by
  rw [stageState_hist_succ, List.mem_append]
  right
  simp only [stageStrings, List.mem_map, List.mem_range]
  have hlen : (stageState G x.1.length).2 = x.1 := by
    rw [stageState_node_eq]; exact hx.1.symm
  rw [hlen]
  have h2 := hx.2
  exact ⟨x.2, by omega, rfl⟩

/-- The adversary's enumeration lists exactly the path language. -/
theorem adversaryTreeEnum_isEnumeration (G : Generator Str) :
    IsEnumeration (rayLanguage (adversaryRay G)) (adversaryTreeEnum G) := by
  constructor
  · intro n m hnm
    set i := max n m + 1
    have hn : n < tri i := lt_of_lt_of_le (by omega) (le_tri i)
    have hm : m < tri i := lt_of_lt_of_le (by omega) (le_tri i)
    have hl : ∀ k, k < tri i → k < (stageState G i).1.length := fun k hk => by
      rw [stageState_hist_length]; exact hk
    rw [← getD_hist_eq G hn, ← getD_hist_eq G hm, List.getD_eq_getElem _ _ (hl n hn),
      List.getD_eq_getElem _ _ (hl m hm)] at hnm
    exact (List.Nodup.getElem_inj_iff (stageState_hist_nodup G i)).1 hnm
  · ext x
    constructor
    · rintro ⟨n, rfl⟩
      have hn : n < tri (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n) (le_tri _)
      have hl : n < (stageState G (n + 1)).1.length := by rw [stageState_hist_length]; exact hn
      have := getD_hist_eq G hn
      rw [List.getD_eq_getElem _ _ hl] at this
      rw [← this]
      exact stageState_hist_subset G _ _ (List.getElem_mem hl)
    · intro hx
      have hmem := mem_hist_of_mem_rayLanguage G hx
      obtain ⟨n, hn, hnx⟩ := List.mem_iff_getElem.1 hmem
      have hn' : n < tri (x.1.length + 1) := by rwa [stageState_hist_length] at hn
      refine ⟨n, ?_⟩
      have := getD_hist_eq G hn'
      rw [List.getD_eq_getElem _ _ hn, hnx] at this
      exact this.symm

/-- The adversary's path language is a member of `C₀`. -/
theorem adversaryRay_mem (G : Generator Str) :
    rayLanguage (adversaryRay G) ∈ treeCollection := ⟨_, rfl⟩

/-- **Lemma 3.3.** At the end of every stage the generator names a string that is not a correct
unseen string of the target. -/
theorem not_correct_stage_end (G : Generator Str) (i : ℕ) :
    ¬ Correct (rayLanguage (adversaryRay G)) (adversaryTreeEnum G) G (tri (i + 1)) := by
  rintro ⟨hK, hnew⟩
  set l := (stageState G (i + 1)).1 with hl
  have hpre : prefixList (adversaryTreeEnum G) (tri (i + 1)) = l := prefixList_tri G (i + 1)
  have hz : G.outputAt (adversaryTreeEnum G) (tri (i + 1)) = G.out l := by
    unfold Generator.outputAt; rw [hpre]
  have hznot : G.out l ∉ l := G.out_notMem l
  rw [hz] at hK
  set z := G.out l with hzdef
  by_cases hle : z.1.length ≤ i
  · apply hznot
    have hz1 : z.1 = pathPrefix (adversaryRay G) z.1.length := hK.1
    have hmem := mem_hist_of_mem_rayLanguage G hK
    exact (stageState_hist_prefix G (by omega : z.1.length + 1 ≤ i + 1)).subset hmem
  · have hgt : i + 1 ≤ z.1.length := by omega
    have hp : pathPrefix (adversaryRay G) (i + 1) <+: z.1 := by
      rw [hK.1]
      unfold pathPrefix
      have := List.take_prefix (i + 1) ((List.range z.1.length).map (adversaryRay G))
      rwa [← List.map_take, List.take_range, min_eq_left hgt] at this
    apply not_prefix_nextBit z (stageState G i).2
    have hnode : (stageState G (i + 1)).2 = (stageState G i).2 ++ [nextBit z (stageState G i).2] :=
      rfl
    have hpp : pathPrefix (adversaryRay G) (i + 1) =
        (stageState G i).2 ++ [nextBit z (stageState G i).2] := by
      rw [← stageState_node_eq]; exact hnode
    rwa [hpp] at hp

/-- **Lemma 3.3.** Against every generator, the adversary has a target language in `C₀` and an
enumeration on which the generator is wrong at the end of every stage. -/
theorem exists_adversary_tree (G : Generator Str) :
    ∃ K ∈ treeCollection, ∃ e, IsEnumeration K e ∧ ∀ i, ¬ Correct K e G (tri (i + 1)) :=
  ⟨_, adversaryRay_mem G, _, adversaryTreeEnum_isEnumeration G, not_correct_stage_end G⟩

/-- **Lemma 3.3.** The collection `C₀` is not generatable with finite error. -/
theorem not_generatableFiniteError_treeCollection : ¬ GeneratableFiniteError treeCollection := by
  rintro ⟨G, hG⟩
  obtain ⟨K, hK, e, he, hwrong⟩ := exists_adversary_tree G
  obtain ⟨N, hN⟩ := hG K hK e he
  exact hwrong N (hN _ ((le_tri N).trans (Nat.le_add_right _ _)))

/-- **Theorem 1.1.** The collection `C₀` is `0`-generatable in the limit but not generatable
with finite error. Allowing errors on a sparse set of steps makes generation strictly
stronger. Here sparse means rate `0`. -/
theorem theorem_1_1 :
    BetaGeneratable treeCollection 0 ∧ ¬ GeneratableFiniteError treeCollection :=
  ⟨treeCollection_betaGeneratable_zero, not_generatableFiniteError_treeCollection⟩

end LeanInterp.HallucinationRates
