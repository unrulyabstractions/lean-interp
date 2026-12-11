import LeanInterp.HallucinationRates.Basic

/-!
# The collection `C_β` of Theorem 1.2

Paper: Panigrahi, Wei and Zhang (arXiv 2607.23361), Section 3.2, Theorem 1.2.

**Plain intuition.** Strings live at the nodes of an infinite tree. A node at depth `k` has
`q k + 1` children and carries a pool `D_v` of strings, split into a part `A_v` of size `2 q k` and
a part `B_v` of size `q k - p k + 1`. A target language follows one infinite path (a **ray**) down
the tree. At every node `v` of the ray it contains all of `B_v` and exactly `p k - 1` strings of
`A_v`. So it has exactly `q k` strings from each pool. Seeing any string of `D_v` tells a generator
that all of `B_v` is in the target. The adversary can still hide the other `p k` strings of the
pool, which forces a wrong output on about a `p k / q k` share of the steps.

Everything is `0`-indexed: the root is the empty list, and a node of length `k` uses `p k`, `q k`.

## Main declarations

* `Schedule β`: the sequences `p`, `q` with `p k / q k` rising to `β` from below.
* `TreeString`: a string is a node together with an index in its pool.
* `Schedule.collection`: the collection `C_β`.
* `exists_schedule`: a schedule exists for every `β ∈ (0, 1]`.
* `Schedule.explicitLanguage`, `explicitLanguage_mem`: a concrete member of `C_β`.
-/

open Filter

namespace LeanInterp.HallucinationRates.Hierarchy

/-- The two sequences of the construction. The ratio `p k / q k` stays at most `β` and tends to
`β`. -/
structure Schedule (β : ℝ) where
  /-- The number of hidden strings plus one at depth `k`. -/
  p : ℕ → ℕ
  /-- A language has exactly `q k` strings in the pool of a node of depth `k`. -/
  q : ℕ → ℕ
  /-- Every `p k` is positive. -/
  one_le_p : ∀ k, 1 ≤ p k
  /-- Every `p k` is at most `q k`. -/
  p_le_q : ∀ k, p k ≤ q k
  /-- The ratio `p k / q k` is at most `β`, stated without division. -/
  p_le_mul : ∀ k, (p k : ℝ) ≤ β * q k
  /-- The ratio `p k / q k` tends to `β`. -/
  tendsto : Tendsto (fun k => (p k : ℝ) / q k) atTop (nhds β)

/-- A string of the construction: a tree node (the list of child indices from the root) and an
index in that node's pool. -/
abbrev TreeString := List ℕ × ℕ

/-- The first `k` steps of the ray `P`: the node of depth `k` on the ray. -/
def pathPrefix (P : ℕ → ℕ) (k : ℕ) : List ℕ := (List.range k).map P

/-- The node of depth `k` has `k` steps. -/
@[simp] theorem length_pathPrefix (P : ℕ → ℕ) (k : ℕ) : (pathPrefix P k).length = k := by
  simp [pathPrefix]

/-- The node of depth `k + 1` extends the node of depth `k` by one step. -/
theorem pathPrefix_succ (P : ℕ → ℕ) (k : ℕ) : pathPrefix P (k + 1) = pathPrefix P k ++ [P k] := by
  simp [pathPrefix, List.range_succ]

/-- Nodes on a ray extend each other. -/
theorem pathPrefix_isPrefix (P : ℕ → ℕ) {k j : ℕ} (h : k ≤ j) :
    pathPrefix P k <+: pathPrefix P j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih =>
    rw [pathPrefix_succ]
    exact ih.trans (List.prefix_append _ _)

/-- The node of a string determines the depth: a string on the ray has node `pathPrefix P k` for
`k` the node's length. -/
theorem eq_pathPrefix_length {P : ℕ → ℕ} {v : List ℕ} {k : ℕ} (h : v = pathPrefix P k) :
    v = pathPrefix P v.length := by
  subst h; simp

variable {β : ℝ} (sch : Schedule β)

/-- The size `3 q k - p k + 1` of the pool `D_v` at depth `k`. -/
def Schedule.poolSize (k : ℕ) : ℕ := 3 * sch.q k - sch.p k + 1

/-- A ray: every step is a valid child index, `P k ≤ q k`. -/
def Schedule.IsRay (P : ℕ → ℕ) : Prop := ∀ k, P k ≤ sch.q k

open Classical in
/-- `L` has the **shape** of the ray `P`: `L` only contains strings from the pools along `P`,
contains all of `B_v` (indices `2 q k` up to the pool size) at every node, and contains exactly
`p k - 1` of the `2 q k` strings of `A_v`. -/
def Schedule.HasShape (P : ℕ → ℕ) (L : Set TreeString) : Prop :=
  (∀ x ∈ L, ∃ k, x.1 = pathPrefix P k ∧ x.2 < sch.poolSize k) ∧
  (∀ k j, 2 * sch.q k ≤ j → j < sch.poolSize k → (pathPrefix P k, j) ∈ L) ∧
  ∀ k, ((Finset.range (2 * sch.q k)).filter fun j => (pathPrefix P k, j) ∈ L).card =
    sch.p k - 1

/-- **The collection `C_β`** (proof of Theorem 1.2): the languages with the shape of some ray. -/
def Schedule.collection : Set (Set TreeString) :=
  {L | ∃ P, sch.IsRay P ∧ sch.HasShape P L}

/-- Every `q k` is at least `1`, since `1 ≤ p k ≤ q k`. -/
theorem Schedule.one_le_q (k : ℕ) : 1 ≤ sch.q k := (sch.one_le_p k).trans (sch.p_le_q k)

/-- The pool size is the `A` part, `2 q k`, plus the `B` part, `q k - p k + 1`. -/
theorem Schedule.poolSize_eq (k : ℕ) : sch.poolSize k = 2 * sch.q k + (sch.q k - sch.p k + 1) := by
  have := sch.p_le_q k
  unfold poolSize; omega

/-! ### A schedule exists for every rate in `(0, 1]` -/

/-- For every `β ∈ (0, 1]` there is a schedule: `q k = ⌈1/β⌉ + k` and `p k = ⌊β q k⌋`. -/
theorem exists_schedule {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) : Nonempty (Schedule β) := by
  set c : ℕ := ⌈1 / β⌉₊ with hc
  have hcβ : 1 ≤ β * c := by
    have := Nat.le_ceil (1 / β)
    rwa [div_le_iff₀ h0, mul_comm] at this
  have hq : ∀ k, (1 : ℝ) ≤ β * ((c + k : ℕ) : ℝ) := fun k => by
    push_cast
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine ⟨Schedule.mk (fun k => ⌊β * ((c + k : ℕ) : ℝ)⌋₊) (fun k => c + k) ?_ ?_ ?_ ?_⟩
  · intro k
    exact Nat.le_floor (by simpa using hq k)
  · intro k
    refine Nat.floor_le_of_le ?_
    have : (0 : ℝ) ≤ ((c + k : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  · intro k
    exact Nat.floor_le (by positivity)
  · have hq0 : ∀ k, (0 : ℝ) < ((c + k : ℕ) : ℝ) := fun k => by
      have := hq k
      by_contra hneg
      have : ((c + k : ℕ) : ℝ) ≤ 0 := not_lt.1 hneg
      nlinarith
    have hlow : ∀ k, β - 1 / ((c + k : ℕ) : ℝ) ≤
        (⌊β * ((c + k : ℕ) : ℝ)⌋₊ : ℝ) / (c + k : ℕ) := by
      intro k
      have hf := Nat.lt_floor_add_one (β * ((c + k : ℕ) : ℝ))
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (hq0 k)] at *
      · nlinarith
    have hup : ∀ k, (⌊β * ((c + k : ℕ) : ℝ)⌋₊ : ℝ) / (c + k : ℕ) ≤ β := fun k => by
      rw [div_le_iff₀ (hq0 k)]
      exact Nat.floor_le (by have := hq0 k; positivity)
    have hinv : Tendsto (fun k : ℕ => 1 / ((c + k : ℕ) : ℝ)) atTop (nhds 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono (fun k => Nat.le_add_left k c) tendsto_id))
    have hlim : Tendsto (fun k : ℕ => β - 1 / ((c + k : ℕ) : ℝ)) atTop (nhds β) := by
      simpa using (tendsto_const_nhds (x := β)).sub hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlow hup

/-! ### A concrete member of `C_β` -/

/-- A concrete language in `C_β`: along the ray that always takes child `0`, all of `B_v` and the
first `p k - 1` strings of `A_v`. -/
def Schedule.explicitLanguage : Set TreeString :=
  {x | ∃ k, x.1 = pathPrefix (fun _ => 0) k ∧
    (x.2 < sch.p k - 1 ∨ (2 * sch.q k ≤ x.2 ∧ x.2 < sch.poolSize k))}

/-- The explicit language belongs to `C_β`, so `C_β` is not empty. -/
theorem Schedule.explicitLanguage_mem : sch.explicitLanguage ∈ sch.collection := by
  classical
  have hmem : ∀ k j, (pathPrefix (fun _ => 0) k, j) ∈ sch.explicitLanguage ↔
      (j < sch.p k - 1 ∨ (2 * sch.q k ≤ j ∧ j < sch.poolSize k)) := by
    intro k j
    constructor
    · rintro ⟨k', hk', h⟩
      have : k = k' := by
        have := congrArg List.length hk'; simpa using this
      subst this; exact h
    · intro h; exact ⟨k, rfl, h⟩
  refine ⟨fun _ => 0, fun k => Nat.zero_le _, ?_, ?_, ?_⟩
  · rintro ⟨v, j⟩ ⟨k, hk, h⟩
    refine ⟨k, hk, ?_⟩
    rcases h with h | h
    · have := sch.p_le_q k
      have := sch.poolSize_eq k
      simp only at h ⊢
      omega
    · exact h.2
  · intro k j h1 h2
    exact (hmem k j).2 (Or.inr ⟨h1, h2⟩)
  · intro k
    have hp := sch.p_le_q k
    have : (Finset.range (2 * sch.q k)).filter (fun j => (pathPrefix (fun _ => 0) k, j) ∈
        sch.explicitLanguage) = Finset.range (sch.p k - 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, hmem]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact h2
        · omega
      · intro h; exact ⟨by omega, Or.inl h⟩
    rw [this]; simp

/-- The explicit language `explicitLanguage` contains a string at every depth, hence is infinite. -/
theorem Schedule.explicitLanguage_infinite : sch.explicitLanguage.Infinite := by
  have hinj : Function.Injective
      (fun k : ℕ => ((pathPrefix (fun _ => 0) k, 2 * sch.q k) : TreeString)) := by
    intro a b h
    have := congrArg (fun x : TreeString => x.1.length) h
    simpa using this
  refine Set.infinite_of_injective_forall_mem hinj fun k => ⟨k, rfl, Or.inr ⟨le_rfl, ?_⟩⟩
  have := sch.poolSize_eq k
  have := sch.one_le_p k
  have := sch.p_le_q k
  simp only
  omega

end LeanInterp.HallucinationRates.Hierarchy
