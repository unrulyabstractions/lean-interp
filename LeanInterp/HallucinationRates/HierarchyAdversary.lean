import LeanInterp.HallucinationRates.HierarchyDef

/-!
# The adversary against `C_β` (Lemma 3.7, construction)

Paper: Panigrahi, Wei and Zhang (arXiv 2607.23361), proof of Lemma 3.7.

**Plain intuition.** The adversary grows one ray of the tree, one **stage** at a time. Stage `k`
sits at the node `v_k` and lasts `q k` steps. It first shows all of `B_{v_k}` in a fixed order,
`q k - p k + 1` steps. Then it shows `p k - 1` strings of `A_{v_k}`, each chosen to be a string
the generator has not named so far in the stage and the adversary has not shown. When the stage
ends, the adversary picks the child of `v_k` into whose subtree the generator has not output
anything, and moves there. The generator is a fixed function, so the adversary can simulate it.

This file defines the construction and proves its bookkeeping. The shape of the target language
is in `HierarchyShape`, and the lower bound on wrong steps in `HierarchyLower`.

## Main declarations

* `stageOutputs`: the generator's outputs during a stage.
* `nextExample`, `stageAux`: the examples of a stage, one at a time.
* `childOf`, `stageData`: the child to move to, and the history and node after each stage.
* `advEnum`: the adversary's whole enumeration.
* `prefixList_stage`, `advEnum_stage`: the examples seen inside a stage.
-/

namespace LeanInterp.HallucinationRates.Hierarchy

variable {β : ℝ} (sch : Schedule β) (G : Generator TreeString)

/-- The first `i` stages have `cumul i = q 0 + ⋯ + q (i-1)` steps in total. -/
def Schedule.cumul (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, sch.q j

/-- Stage `i` starts after `cumul i` steps and lasts `q i` steps. -/
theorem Schedule.cumul_succ (i : ℕ) : sch.cumul (i + 1) = sch.cumul i + sch.q i := by
  simp [Schedule.cumul, Finset.sum_range_succ]

/-- No steps happen before stage `0`. -/
@[simp] theorem Schedule.cumul_zero : sch.cumul 0 = 0 := by simp [Schedule.cumul]

/-- At least `i` steps happen in the first `i` stages. -/
theorem Schedule.le_cumul (i : ℕ) : i ≤ sch.cumul i := by
  induction i with
  | zero => simp
  | succ i ih => have := sch.one_le_q i; rw [sch.cumul_succ]; omega

/-- The stage start times grow strictly. -/
theorem Schedule.cumul_strictMono : StrictMono sch.cumul := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  have := sch.one_le_q i
  rw [sch.cumul_succ]; omega

/-- Every step lies in some stage `j`, at some position `m < q j`. -/
theorem Schedule.exists_stage (s : ℕ) : ∃ j m, m < sch.q j ∧ s = sch.cumul j + m := by
  classical
  have hex : ∃ n, s < sch.cumul n := ⟨s + 1, by have := sch.le_cumul (s + 1); omega⟩
  have hn : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0] at this
    simp at this
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  have h1 : s < sch.cumul (j + 1) := hj ▸ Nat.find_spec hex
  have h2 : ¬ s < sch.cumul j := Nat.find_min hex (by omega)
  rw [sch.cumul_succ] at h1
  exact ⟨j, s - sch.cumul j, by omega, by omega⟩

/-- The generator's outputs during a stage: after the examples `hist ++ a.take (s+1)`, it names
`G.out (hist ++ a.take (s+1))`. -/
def stageOutputs (hist a : List TreeString) : List TreeString :=
  (List.range a.length).map fun s => G.out (hist ++ a.take (s + 1))

/-- One output per example of the stage. -/
@[simp] theorem length_stageOutputs (hist a : List TreeString) :
    (stageOutputs G hist a).length = a.length := by simp [stageOutputs]

open Classical in
/-- The next example of a stage at node `v`, given the examples `a` shown so far in the stage: the
blocks `B_v` in order first, then the least string of `A_v` that is neither shown nor named by the
generator during the stage. -/
noncomputable def nextExample (hist a : List TreeString) (v : List ℕ) : TreeString :=
  if a.length < sch.q v.length - sch.p v.length + 1 then (v, 2 * sch.q v.length + a.length)
  else if h : ∃ j, j < 2 * sch.q v.length ∧ (v, j) ∉ a ++ stageOutputs G hist a then
    (v, Nat.find h)
  else (v, 0)

/-- Every example of a stage lies at the stage's node. -/
theorem nextExample_fst (hist a : List TreeString) (v : List ℕ) :
    (nextExample sch G hist a v).1 = v := by
  unfold nextExample; split_ifs <;> rfl

/-- The index of the next example is at most `2 q + |a|`. -/
theorem nextExample_snd_le (hist a : List TreeString) (v : List ℕ) :
    (nextExample sch G hist a v).2 ≤ 2 * sch.q v.length + a.length := by
  classical
  unfold nextExample
  split_ifs with h1 h2
  · exact le_rfl
  · have := (Nat.find_spec h2).1; simp only; omega
  · simp

/-- The first `m` examples of the stage at node `v` that starts after the history `hist`. -/
noncomputable def stageAux (hist : List TreeString) (v : List ℕ) : ℕ → List TreeString
  | 0 => []
  | m + 1 => stageAux hist v m ++ [nextExample sch G hist (stageAux hist v m) v]

/-- The first `m` examples are `m` examples. -/
@[simp] theorem length_stageAux (hist : List TreeString) (v : List ℕ) (m : ℕ) :
    (stageAux sch G hist v m).length = m := by
  induction m with
  | zero => simp [stageAux]
  | succ m ih => simp [stageAux, ih]

/-- Earlier examples of the stage are a prefix of later ones. -/
theorem take_stageAux (hist : List TreeString) (v : List ℕ) {m m' : ℕ} (h : m ≤ m') :
    (stageAux sch G hist v m').take m = stageAux sch G hist v m := by
  induction m', h using Nat.le_induction with
  | base => simp
  | succ m' hm ih =>
    rw [stageAux, List.take_append_of_le_length (by simp [hm])]
    exact ih

/-- Every example of the stage lies at the stage's node. -/
theorem fst_of_mem_stageAux (hist : List TreeString) (v : List ℕ) (m : ℕ) {x : TreeString}
    (hx : x ∈ stageAux sch G hist v m) : x.1 = v := by
  induction m with
  | zero => simp [stageAux] at hx
  | succ m ih =>
    rw [stageAux, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih hx
    · exact nextExample_fst sch G _ _ _

/-- Indices in the first `m` examples of a stage stay below `2 q + m`. -/
theorem snd_lt_of_mem_stageAux (hist : List TreeString) (v : List ℕ) (m : ℕ) {x : TreeString}
    (hx : x ∈ stageAux sch G hist v m) : x.2 < 2 * sch.q v.length + m := by
  induction m with
  | zero => simp [stageAux] at hx
  | succ m ih =>
    rw [stageAux, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have := ih hx; omega
    · have := nextExample_snd_le sch G hist (stageAux sch G hist v m) v
      rw [length_stageAux] at this
      omega

/-- **A free string exists in `A_v`.** In a stage at node `v` before step `m < q`, the `m`
examples shown and the `m` outputs named exclude fewer than `2 q` strings of `A_v`. -/
theorem exists_pick (hist : List TreeString) (v : List ℕ) {m : ℕ} (hm : m < sch.q v.length) :
    ∃ j, j < 2 * sch.q v.length ∧
      (v, j) ∉ stageAux sch G hist v m ++ stageOutputs G hist (stageAux sch G hist v m) := by
  classical
  by_contra hno
  push Not at hno
  have hsub : (Finset.range (2 * sch.q v.length)).image (fun j => (v, j)) ⊆
      (stageAux sch G hist v m ++ stageOutputs G hist (stageAux sch G hist v m)).toFinset := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact List.mem_toFinset.2 (hno j (Finset.mem_range.1 hj))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Finset.card_range] at h1
  have h2 := List.toFinset_card_le
    (stageAux sch G hist v m ++ stageOutputs G hist (stageAux sch G hist v m))
  simp only [List.length_append, length_stageAux, length_stageOutputs] at h2
  omega

/-- **The `A` examples of a stage.** At a step `m` with `q - p + 1 ≤ m < q`, the next example is
a string of `A_v` that has not been shown in the stage and that the generator has not named
during the stage so far. -/
theorem nextExample_pick (hist : List TreeString) (v : List ℕ) {m : ℕ}
    (hm1 : sch.q v.length - sch.p v.length + 1 ≤ m) (hm2 : m < sch.q v.length) :
    (nextExample sch G hist (stageAux sch G hist v m) v).2 < 2 * sch.q v.length ∧
      nextExample sch G hist (stageAux sch G hist v m) v ∉
        stageAux sch G hist v m ++ stageOutputs G hist (stageAux sch G hist v m) := by
  classical
  have hex := exists_pick sch G hist v hm2
  have hnb : ¬ (stageAux sch G hist v m).length < sch.q v.length - sch.p v.length + 1 := by
    rw [length_stageAux]; omega
  have heq : nextExample sch G hist (stageAux sch G hist v m) v = (v, Nat.find hex) := by
    unfold nextExample
    simp only [hnb, hex, ↓reduceIte, ↓reduceDIte]
  rw [heq]
  exact ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2⟩

/-- **The `B` examples of a stage.** At a step `m < q - p + 1`, the next example is the string
of `B_v` with index `2 q + m`. -/
theorem nextExample_block (hist : List TreeString) (v : List ℕ) {m : ℕ}
    (hm : m < sch.q v.length - sch.p v.length + 1) :
    nextExample sch G hist (stageAux sch G hist v m) v = (v, 2 * sch.q v.length + m) := by
  unfold nextExample
  simp [hm]

/-- A string shown in a stage is never shown again later in the same stage. -/
theorem nextExample_notMem (hist : List TreeString) (v : List ℕ) {m : ℕ}
    (hm : m < sch.q v.length) :
    nextExample sch G hist (stageAux sch G hist v m) v ∉ stageAux sch G hist v m := by
  intro hmem
  by_cases hb : m < sch.q v.length - sch.p v.length + 1
  · rw [nextExample_block sch G hist v hb] at hmem
    have := snd_lt_of_mem_stageAux sch G hist v m hmem
    simp only at this
    omega
  · exact (nextExample_pick sch G hist v (by omega) hm).2 (List.mem_append_left _ hmem)

/-! ### The child to move to -/

open Classical in
/-- The child index to move to after a stage: the least `c ≤ q` such that no output of the
stage lies below the child `v ++ [c]`. -/
noncomputable def childOf (hist S : List TreeString) (v : List ℕ) : ℕ :=
  if h : ∃ c, c ≤ sch.q v.length ∧ ∀ z ∈ stageOutputs G hist S, ¬ (v ++ [c]) <+: z.1 then
    Nat.find h
  else 0

/-- Reading the next step of a node that extends `v ++ [c]` gives `c`. -/
theorem getD_of_prefix {v w : List ℕ} {c : ℕ} (h : (v ++ [c]) <+: w) : w.getD v.length 0 = c := by
  obtain ⟨t, rfl⟩ := h
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (le_refl _)]
  simp

/-- **A free child exists.** A stage with at most `q` outputs leaves one of the `q + 1` children
without any output below it (the pigeonhole step of Lemma 3.7). -/
theorem exists_child (hist S : List TreeString) (v : List ℕ) (hS : S.length ≤ sch.q v.length) :
    ∃ c, c ≤ sch.q v.length ∧ ∀ z ∈ stageOutputs G hist S, ¬ (v ++ [c]) <+: z.1 := by
  classical
  by_contra hno
  push Not at hno
  have hsub : Finset.range (sch.q v.length + 1) ⊆
      ((stageOutputs G hist S).toFinset).image fun z => z.1.getD v.length 0 := by
    intro c hc
    obtain ⟨z, hz, hp⟩ := hno c (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc))
    exact Finset.mem_image.2 ⟨z, List.mem_toFinset.2 hz, getD_of_prefix hp⟩
  have h1 := Finset.card_le_card hsub
  have h2 := (Finset.card_image_le (s := (stageOutputs G hist S).toFinset)
    (f := fun z => z.1.getD v.length 0)).trans (List.toFinset_card_le _)
  rw [Finset.card_range] at h1
  rw [length_stageOutputs] at h2
  omega

/-- The child chosen after a stage avoids every output of the stage, below the stage's node. -/
theorem childOf_spec (hist S : List TreeString) (v : List ℕ) (hS : S.length ≤ sch.q v.length) :
    childOf sch G hist S v ≤ sch.q v.length ∧
      ∀ z ∈ stageOutputs G hist S, ¬ (v ++ [childOf sch G hist S v]) <+: z.1 := by
  classical
  have h := exists_child sch G hist S v hS
  unfold childOf
  simp only [h, ↓reduceDIte]
  exact Nat.find_spec h

/-! ### The stages -/

/-- The history of examples and the current node after each stage. -/
noncomputable def stageData : ℕ → List TreeString × List ℕ
  | 0 => ([], [])
  | i + 1 =>
    ((stageData i).1 ++
        stageAux sch G (stageData i).1 (stageData i).2 (sch.q (stageData i).2.length),
      (stageData i).2 ++
        [childOf sch G (stageData i).1
          (stageAux sch G (stageData i).1 (stageData i).2 (sch.q (stageData i).2.length))
          (stageData i).2])

/-- All the examples shown in stages `0, …, i-1`. -/
noncomputable def hist (i : ℕ) : List TreeString := (stageData sch G i).1

/-- The node reached after stages `0, …, i-1`; its length is `i`. -/
noncomputable def node (i : ℕ) : List ℕ := (stageData sch G i).2

/-- The node after `i` stages has length `i`. -/
theorem length_node (i : ℕ) : (node sch G i).length = i := by
  induction i with
  | zero => simp [node, stageData]
  | succ i ih =>
    have ih' : (stageData sch G i).2.length = i := ih
    simp [node, stageData, ih']

/-- The examples of the whole of stage `i`. -/
noncomputable def stageList (i : ℕ) : List TreeString :=
  stageAux sch G (hist sch G i) (node sch G i) (sch.q i)

/-- The child index chosen at the end of stage `i`: the `i`-th step of the ray. -/
noncomputable def ray (i : ℕ) : ℕ := childOf sch G (hist sch G i) (stageList sch G i) (node sch G i)

/-- The history grows by the examples of the stage. -/
theorem hist_succ (i : ℕ) : hist sch G (i + 1) = hist sch G i ++ stageList sch G i := by
  simp only [hist, stageList, node, stageData]
  rw [show (stageData sch G i).2.length = i from length_node sch G i]

/-- The node grows by the chosen child. -/
theorem node_succ (i : ℕ) : node sch G (i + 1) = node sch G i ++ [ray sch G i] := by
  simp only [node, ray, stageList, hist, stageData]
  rw [show (stageData sch G i).2.length = i from length_node sch G i]

/-- The nodes `node i` are the nodes of the ray `ray`. -/
theorem node_eq_pathPrefix (i : ℕ) : node sch G i = pathPrefix (ray sch G) i := by
  induction i with
  | zero => simp [node, stageData, pathPrefix]
  | succ i ih => rw [node_succ, pathPrefix_succ, ih]

/-- The stage's examples are `q i` many. -/
@[simp] theorem length_stageList (i : ℕ) : (stageList sch G i).length = sch.q i := by
  simp [stageList]

/-- The history after `i` stages has `cumul i` examples. -/
theorem length_hist (i : ℕ) : (hist sch G i).length = sch.cumul i := by
  induction i with
  | zero => simp [hist, stageData]
  | succ i ih => rw [hist_succ, List.length_append, ih, length_stageList, sch.cumul_succ]

/-- The history only grows. -/
theorem hist_prefix {i j : ℕ} (h : i ≤ j) : hist sch G i <+: hist sch G j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih => rw [hist_succ]; exact ih.trans (List.prefix_append _ _)

/-- The ray's steps are valid child indices. -/
theorem isRay_ray : sch.IsRay (ray sch G) := by
  intro i
  have := (childOf_spec sch G (hist sch G i) (stageList sch G i) (node sch G i)
    (by simp [length_node])).1
  rwa [length_node] at this

/-- **The adversary's enumeration** of its target language. -/
noncomputable def advEnum (n : ℕ) : TreeString := (hist sch G (n + 1)).getD n ([], 0)

/-- Reading inside a prefix gives the same element. -/
theorem getD_of_isPrefix {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂) {n : ℕ} (hn : n < l₁.length)
    (d : α) : l₂.getD n d = l₁.getD n d := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hn]

/-- The history agrees with the enumeration. -/
theorem hist_getD (i n : ℕ) (hn : n < sch.cumul i) :
    (hist sch G i).getD n ([], 0) = advEnum sch G n := by
  have h1 : n < sch.cumul (n + 1) := by have := sch.le_cumul (n + 1); omega
  have e1 := getD_of_isPrefix (hist_prefix sch G (le_max_left i (n + 1)))
    (by rwa [length_hist]) ([], 0)
  have e2 := getD_of_isPrefix (hist_prefix sch G (le_max_right i (n + 1)))
    (by rwa [length_hist]) ([], 0)
  rw [← e1, e2]
  rfl

/-- The first `N` entries of a history are the first `N` examples of the enumeration. -/
theorem take_hist (i N : ℕ) (hN : N ≤ sch.cumul i) :
    (hist sch G i).take N = prefixList (advEnum sch G) N := by
  refine List.ext_getElem (by simp [length_hist, prefixList, hN]) fun n h1 h2 => ?_
  simp only [List.getElem_take, prefixList, List.getElem_map, List.getElem_range]
  have hn : n < N := by simpa [prefixList] using h2
  rw [← hist_getD sch G i n (by omega), List.getD_eq_getElem _ _ (by
    rw [length_hist]; omega)]

/-- **The examples seen inside stage `j`.** After `cumul j + m` steps, with `m ≤ q j`, the
generator has seen the history before the stage and the first `m` examples of the stage. -/
theorem prefixList_stage (j m : ℕ) (hm : m ≤ sch.q j) :
    prefixList (advEnum sch G) (sch.cumul j + m) = hist sch G j ++ stageAux sch G (hist sch G j)
      (node sch G j) m := by
  have hle : sch.cumul j + m ≤ sch.cumul (j + 1) := by rw [sch.cumul_succ]; omega
  rw [← take_hist sch G (j + 1) _ hle, hist_succ]
  have : sch.cumul j = (hist sch G j).length := (length_hist sch G j).symm
  rw [this, List.take_length_add_append]
  congr 1
  exact take_stageAux sch G (hist sch G j) (node sch G j) hm

/-- **The example at step `m` of stage `j`.** -/
theorem advEnum_stage (j m : ℕ) (hm : m < sch.q j) :
    advEnum sch G (sch.cumul j + m) =
      nextExample sch G (hist sch G j) (stageAux sch G (hist sch G j) (node sch G j) m)
        (node sch G j) := by
  have hlt : sch.cumul j + m < sch.cumul (j + 1) := by rw [sch.cumul_succ]; omega
  rw [← hist_getD sch G (j + 1) _ hlt, hist_succ,
    List.getD_append_right _ _ _ _ (by rw [length_hist]; omega), length_hist,
    show sch.cumul j + m - sch.cumul j = m by omega]
  have hpre : stageAux sch G (hist sch G j) (node sch G j) (m + 1) <+: stageList sch G j := by
    have := take_stageAux sch G (hist sch G j) (node sch G j) (show m + 1 ≤ sch.q j by omega)
    rw [← this]
    exact List.take_prefix _ _
  rw [getD_of_isPrefix hpre (by simp)]
  rw [stageAux, List.getD_append_right _ _ _ _ (by simp)]
  simp

end LeanInterp.HallucinationRates.Hierarchy
