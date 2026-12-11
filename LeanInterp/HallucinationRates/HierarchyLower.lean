import LeanInterp.HallucinationRates.HierarchyShape
import LeanInterp.HallucinationRates.HierarchyUpper

/-!
# `C_β` cannot be `β'`-generated for `β' < β`, and Theorem 1.2

Paper: Panigrahi, Wei and Zhang (arXiv 2607.23361), Lemma 3.7 and Theorem 1.2.

**Plain intuition.** In stage `i` of the adversary, the last `p i` of the `q i` steps are wrong
whatever the generator does. Its output at such a step is either outside the target, or a string
of `B` already shown, or a string of `A` that the adversary refuses to show later, or a string
below a child the adversary does not enter. After `i` stages the wrong fraction is therefore at
least `(p 0 + ⋯ + p (i-1)) / (q 0 + ⋯ + q (i-1))`, which tends to `β`.

## Main declarations

* `not_correct_stage`: the last `p i` steps of stage `i` are wrong.
* `not_betaGeneratable_of_lt`: `C_β` is not `β'`-generatable for `β' < β` (Lemma 3.7).
* `theorem_1_2`: **Theorem 1.2**, the strict hierarchy by hallucination rate.
-/

open Filter

namespace LeanInterp.HallucinationRates.Hierarchy

variable {β : ℝ} (sch : Schedule β) (G : Generator TreeString)

/-- A string named at step `m` of a stage is among the stage's outputs. -/
theorem mem_stageOutputs (hist a : List TreeString) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ a.length) :
    G.out (hist ++ a.take m) ∈ stageOutputs G hist a := by
  unfold stageOutputs
  refine List.mem_map.2 ⟨m - 1, List.mem_range.2 (by omega), ?_⟩
  rw [show m - 1 + 1 = m by omega]

/-- **The last `p i` steps of stage `i` are wrong** (the case analysis of Lemma 3.7). Whatever
the generator names after `cumul i + m` examples, with `q i - p i + 1 ≤ m ≤ q i`, the string is
not a correct unseen string of the adversary's target. -/
theorem not_correct_stage (i m : ℕ) (hm1 : sch.q i - sch.p i + 1 ≤ m) (hm2 : m ≤ sch.q i) :
    ¬ Correct (advLanguage sch G) (advEnum sch G) G (sch.cumul i + m) := by
  rintro ⟨hK, hnew⟩
  have hp := sch.one_le_p i
  have hpq := sch.p_le_q i
  have hz : G.outputAt (advEnum sch G) (sch.cumul i + m) =
      G.out (hist sch G i ++ stageAux sch G (hist sch G i) (node sch G i) m) := by
    unfold Generator.outputAt
    rw [prefixList_stage sch G i m hm2]
  have hK' : G.outputAt (advEnum sch G) (sch.cumul i + m) ∈ Set.range (advEnum sch G) := hK
  obtain ⟨s, hs⟩ := hK'
  have hsge : sch.cumul i + m ≤ s := by
    by_contra hlt
    exact hnew ⟨s, (show s < sch.cumul i + m by omega), hs⟩
  obtain ⟨j, m', hm', rfl⟩ := sch.exists_stage s
  have hji : i ≤ j := by
    by_contra h
    have h1 := sch.cumul_strictMono.monotone (show j + 1 ≤ i by omega)
    rw [sch.cumul_succ] at h1
    omega
  rcases eq_or_lt_of_le hji with rfl | hlt
  · have hmm : m ≤ m' := by omega
    have hpick := (nextExample_pick sch G (hist sch G i) (node sch G i) (m := m')
      (by rw [length_node]; omega) (by rw [length_node]; exact hm')).2
    apply hpick
    apply List.mem_append_right
    have hz' : nextExample sch G (hist sch G i) (stageAux sch G (hist sch G i) (node sch G i) m')
        (node sch G i) = G.out (hist sch G i ++ stageAux sch G (hist sch G i) (node sch G i) m) :=
      (advEnum_stage sch G i m' hm').symm.trans (hs.trans hz)
    rw [hz']
    have := mem_stageOutputs G (hist sch G i)
      (stageAux sch G (hist sch G i) (node sch G i) m') (m := m) (by omega) (by simpa using hmm)
    rwa [take_stageAux sch G _ _ hmm] at this
  · have hzfst : (G.out (hist sch G i ++ stageAux sch G (hist sch G i) (node sch G i) m)).1 =
        pathPrefix (ray sch G) j := by
      rw [← hz, ← hs]
      exact advEnum_fst sch G j m' hm'
    have hspec := (childOf_spec sch G (hist sch G i) (stageList sch G i) (node sch G i)
      (by simp [length_node])).2
    have hmem : G.out (hist sch G i ++ stageAux sch G (hist sch G i) (node sch G i) m) ∈
        stageOutputs G (hist sch G i) (stageList sch G i) := by
      have := mem_stageOutputs G (hist sch G i) (stageList sch G i) (m := m) (by omega)
        (by simpa using hm2)
      rwa [stageList, take_stageAux sch G _ _ hm2] at this
    have hpre : node sch G i ++ [ray sch G i] <+: pathPrefix (ray sch G) j := by
      rw [← node_succ, node_eq_pathPrefix]
      exact pathPrefix_isPrefix _ hlt
    exact hspec _ hmem (by rw [hzfst]; exact hpre)

/-! ### Counting the wrong steps -/

/-- More time steps give at least as many wrong steps. -/
theorem errorCount_mono {U : Type*} (K : Set U) (e : ℕ → U) (G : Generator U) {a b : ℕ}
    (h : a ≤ b) : errorCount K e G a ≤ errorCount K e G b := by
  classical
  unfold errorCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl h))

/-- If every step in `a, …, b` is wrong, they add `b + 1 - a` wrong steps to those before `a`. -/
theorem errorCount_add {U : Type*} (K : Set U) (e : ℕ → U) (G : Generator U) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b + 1) (h : ∀ s, a ≤ s → s ≤ b → ¬ Correct K e G s) :
    errorCount K e G (a - 1) + (b + 1 - a) ≤ errorCount K e G b := by
  classical
  unfold errorCount
  have hdisj : Disjoint ((Finset.Icc 1 (a - 1)).filter fun s => ¬ Correct K e G s)
      (Finset.Icc a b) := by
    rw [Finset.disjoint_left]
    intro s hs hs'
    have h1 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hs).1).2
    have h2 := (Finset.mem_Icc.1 hs').1
    omega
  have hsub : ((Finset.Icc 1 (a - 1)).filter fun s => ¬ Correct K e G s) ∪ Finset.Icc a b ⊆
      (Finset.Icc 1 b).filter fun s => ¬ Correct K e G s := by
    intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
      obtain ⟨h3, h4⟩ := Finset.mem_Icc.1 h1
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h3, by omega⟩, h2⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hs
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, h2⟩, h s h1 h2⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint hdisj, Nat.card_Icc] at this

/-- The sum `p 0 + ⋯ + p (i-1)`. -/
def Schedule.pcum (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, sch.p j

/-- Stage `i` adds at least `p i` wrong steps. -/
theorem errorCount_stage (i : ℕ) :
    errorCount (advLanguage sch G) (advEnum sch G) G (sch.cumul i) + sch.p i ≤
      errorCount (advLanguage sch G) (advEnum sch G) G (sch.cumul (i + 1)) := by
  have hp := sch.one_le_p i
  have hpq := sch.p_le_q i
  have h := errorCount_add (advLanguage sch G) (advEnum sch G) G
    (a := sch.cumul i + (sch.q i - sch.p i + 1)) (b := sch.cumul i + sch.q i) (by omega)
    (by omega) fun s h1 h2 => by
      have := not_correct_stage sch G i (s - sch.cumul i) (by omega) (by omega)
      rwa [show sch.cumul i + (s - sch.cumul i) = s by omega] at this
  have hm := errorCount_mono (advLanguage sch G) (advEnum sch G) G
    (show sch.cumul i ≤ sch.cumul i + (sch.q i - sch.p i + 1) - 1 by omega)
  rw [sch.cumul_succ]
  omega

/-- After `i` stages there are at least `p 0 + ⋯ + p (i-1)` wrong steps. -/
theorem pcum_le_errorCount (i : ℕ) :
    sch.pcum i ≤ errorCount (advLanguage sch G) (advEnum sch G) G (sch.cumul i) := by
  induction i with
  | zero => simp [Schedule.pcum]
  | succ i ih =>
    have := errorCount_stage sch G i
    simp only [Schedule.pcum, Finset.sum_range_succ] at ih ⊢
    omega

/-! ### The limit -/

/-- Eventually `p k` is at least `(β - δ) q k`. -/
theorem eventually_le_p {δ : ℝ} (hδ : 0 < δ) : ∃ J, ∀ k ≥ J, (β - δ) * sch.q k ≤ sch.p k := by
  have h := (sch.tendsto.eventually (lt_mem_nhds (show β - δ < β by linarith)))
  obtain ⟨J, hJ⟩ := eventually_atTop.1 h
  refine ⟨J, fun k hk => ?_⟩
  have hq : (0 : ℝ) < sch.q k := by exact_mod_cast sch.one_le_q k
  have := hJ k hk
  exact ((lt_div_iff₀ hq).1 this).le

/-- **The ratio of cumulative sums.** For `δ > 0`, from some stage on, `p 0 + ⋯ + p (i-1)` is at
least `(β - δ)` times `q 0 + ⋯ + q (i-1)`, up to a fixed constant. -/
theorem pcum_ge {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ i, (β - δ) * sch.cumul i - C ≤ sch.pcum i := by
  obtain ⟨J, hJ⟩ := eventually_le_p sch hδ
  refine ⟨|β - δ| * sch.cumul J, fun i => ?_⟩
  by_cases hi : J ≤ i
  · have hp : (sch.pcum J : ℝ) + ∑ k ∈ Finset.Ico J i, (sch.p k : ℝ) = sch.pcum i := by
      have := Finset.sum_range_add_sum_Ico (fun k => (sch.p k : ℝ)) hi
      simpa [Schedule.pcum] using this
    have hq : (sch.cumul J : ℝ) + ∑ k ∈ Finset.Ico J i, (sch.q k : ℝ) = sch.cumul i := by
      have := Finset.sum_range_add_sum_Ico (fun k => (sch.q k : ℝ)) hi
      simpa [Schedule.cumul] using this
    have hsum : (β - δ) * ∑ k ∈ Finset.Ico J i, (sch.q k : ℝ) ≤
        ∑ k ∈ Finset.Ico J i, (sch.p k : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => hJ k (Finset.mem_Ico.1 hk).1
    have h0 : (0 : ℝ) ≤ sch.pcum J := Nat.cast_nonneg _
    have hJ0 : (0 : ℝ) ≤ sch.cumul J := Nat.cast_nonneg _
    have hc : (β - δ) * sch.cumul J ≤ |β - δ| * sch.cumul J :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hJ0
    have hmul : (β - δ) * ∑ k ∈ Finset.Ico J i, (sch.q k : ℝ) =
        (β - δ) * sch.cumul i - (β - δ) * sch.cumul J := by
      rw [← hq]; ring
    linarith
  · have hle : i ≤ J := by omega
    have hmono : (sch.cumul i : ℝ) ≤ sch.cumul J := by
      exact_mod_cast sch.cumul_strictMono.monotone hle
    have h0 : (0 : ℝ) ≤ sch.pcum i := Nat.cast_nonneg _
    have hi0 : (0 : ℝ) ≤ sch.cumul i := Nat.cast_nonneg _
    have hh : (β - δ) * sch.cumul i ≤ |β - δ| * sch.cumul i :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hi0
    have hh2 : |β - δ| * sch.cumul i ≤ |β - δ| * sch.cumul J :=
      mul_le_mul_of_nonneg_left hmono (abs_nonneg _)
    linarith

/-- **Lemma 3.7.** `C_β` is not `β'`-generatable in the limit for any `β' < β`. -/
theorem not_betaGeneratable_of_lt {β' : ℝ} (hβ' : β' < β) :
    ¬ BetaGeneratable sch.collection β' := by
  rintro ⟨G, hG⟩
  set d := β - β' with hd
  have hd0 : 0 < d := by linarith
  have hrate := (rateAtMost_iff G _ β').1 hG (advLanguage sch G) (advLanguage_mem sch G)
    (advEnum sch G) (advEnum_isEnumeration sch G) (d / 4) (by linarith)
  obtain ⟨T, hT⟩ := hrate
  obtain ⟨C, hC⟩ := pcum_ge sch (δ := d / 4) (by linarith)
  have hC0 : ∃ i, (T : ℝ) ≤ sch.cumul i ∧ 2 * |C| / d < sch.cumul i := by
    refine ⟨T + ⌈2 * |C| / d⌉₊ + 1, ?_, ?_⟩
    all_goals
      have h1 : ((T + ⌈2 * |C| / d⌉₊ + 1 : ℕ) : ℝ) ≤ sch.cumul (T + ⌈2 * |C| / d⌉₊ + 1) := by
        exact_mod_cast sch.le_cumul (T + ⌈2 * |C| / d⌉₊ + 1)
      have h2 := Nat.le_ceil (2 * |C| / d)
      push_cast at h1
      have h3 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ ⌈2 * |C| / d⌉₊ := Nat.cast_nonneg _
    · linarith
    · linarith
  obtain ⟨i, hiT, hi⟩ := hC0
  have h1 := hT (sch.cumul i) (by exact_mod_cast hiT)
  have h2 : (sch.pcum i : ℝ) ≤ errorCount (advLanguage sch G) (advEnum sch G) G (sch.cumul i) := by
    exact_mod_cast pcum_le_errorCount sch G i
  have h3 := hC i
  have hc : (0 : ℝ) < sch.cumul i := lt_of_le_of_lt (by positivity) hi
  have hCle : C ≤ |C| := le_abs_self C
  have : (d / 2) * sch.cumul i ≤ |C| := by nlinarith
  have h4 : 2 * |C| < d * sch.cumul i := by
    rw [div_lt_iff₀ hd0] at hi; linarith
  linarith

/-- **Theorem 1.2** (strict hierarchy by hallucination rate). For every `β ∈ (0, 1]` there is a
collection of languages that is `β`-generatable in the limit but not `β'`-generatable for any
`β' < β`. -/
theorem theorem_1_2 {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) :
    ∃ C : Set (Set TreeString), BetaGeneratable C β ∧ ∀ β' < β, ¬ BetaGeneratable C β' := by
  obtain ⟨sch⟩ := exists_schedule h0 h1
  exact ⟨sch.collection, sch.betaGeneratable, fun _ h => not_betaGeneratable_of_lt sch h⟩

end LeanInterp.HallucinationRates.Hierarchy
