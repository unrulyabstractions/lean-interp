import LeanInterp.BehaviorDynamics.Maximal
import LeanInterp.Homogenization.PopulationsBudgets

/-!
# How likely is a minority axis to take over? (Rios-Sialer, Appendix B.7)

Appendix B.7 of the Homogenization paper follows the default behavior along a generation. At
each prefix the **pull** is the default behavior of the continuations of that prefix
(`Homogenization.pullProcess`). Its value on axis `j` is the **share** of `j` at that prefix. The
**dominant axes** are the axes where the pull is largest (`Homogenization.dominantAxes`, ties kept
as a set). Axis `j` **takes over** in the window `[t₀, N]` when it is dominant at some time `t` with
`t₀ ≤ t ≤ N`. The window includes `t₀`, so an axis already dominant at `t₀` takes over at once.

Each axis of the pull is a nonnegative martingale (Eq. B.31). The maximal inequality of
`BehaviorDynamics.Maximal` (Theorem 2 of the behavior-dynamics program) then bounds how often an
axis with a small share ever climbs high. We say the `n` axes **partition a category** when the
scores of every finished text add up to `1`, as the names of one category do under a one-hot
characterization. Then the pull adds up to `1` at every prefix too, and a dominant axis has share
at least `1/n`.

All bounds are conditional on a prefix. Fix a text `x` and a time `t₀`, and let `p` (or `s`) be the
share of the axis at the prefix of length `t₀` of `x`. "Ever" means at some time in `[t₀, N]`. The
prompt is the case `t₀ = 0`. The weights `P` are nonnegative in `share_reaches_le`; every bound that
uses the partition also needs them positive, so that every cell has mass.

* `condExp_reaches_le`: the maximal inequality given a prefix, for any nonnegative martingale.
* `share_reaches_le`: axis `j` ever reaches share `λ` with probability at most `p / λ`.
* `dominant_takeover_le`: for `n` axes that partition a category, axis `j` ever becomes dominant
  with probability at most `n p`. `two_axes_takeover_le` is the case `n = 2`, with bound `2p`;
  there dominance means share at least `1/2` (`mem_dominantAxes_two_iff`).
* `strictTop_takeover_le`, `strictTop_takeover_lt`: becoming the strict top axis has the same
  bound `n p`, and for `n ≥ 2` and `p > 0` the bound is never attained.
* `leaves_dominance_le`, `stays_dominant_ge`: an axis with share `s` stops being dominant with
  probability at most `2(1 - s)`, so it stays dominant with probability at least `2s - 1`.
* `sink_takeover_eq_zero`, `sink_final_takeover_eq_zero`: inside a sink (Eq. B.25, the predicate
  `Homogenization.IsSink` of `Homogenization/Dynamics.lean`: a prefix whose dominant axes no
  extension changes) a non-dominant axis never takes over, along the way or at the end.
* `dominant_takeover_le_prompt`, `two_axes_takeover_le_prompt`: the bounds at the prompt.

Instances that attain the bounds, or show what they miss, live in
`HomogenizationTakeoverExamples.lean`.
-/

namespace LeanInterp.Bridges

open Finset LeanInterp.BehaviorDynamics LeanInterp.Homogenization

variable {Ω S : Type*} [Fintype Ω] {n : ℕ}

/-! ### The maximal inequality given a prefix -/

section Conditional

variable {F : PrefixFiltration Ω S} {P : Ω → ℝ}

/-- A text lies in the cell of `x` at time `t` exactly when it shares the prefix of length `t`
of `x`. -/
theorem mem_cell_iff {t : ℕ} {x z : Ω} : z ∈ F.cell t x ↔ F.pre t z = F.pre t x := by
  classical
  simp [PrefixFiltration.cell]

/-- **Conditional expectation is monotone.** Under nonnegative weights, a pointwise smaller
function has a smaller conditional expectation. -/
theorem condExp_mono (hP : ∀ y, 0 ≤ P y) {f g : Ω → ℝ} (hfg : ∀ y, f y ≤ g y) (t : ℕ) (x : Ω) :
    F.condExp P f t x ≤ F.condExp P g t x :=
  div_le_div_of_nonneg_right (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hfg z) (hP z))
    (sum_nonneg fun z _ => hP z)

/-- A function that vanishes on the cell of `x` has conditional expectation `0` there. -/
theorem condExp_eq_zero_of_cell {f : Ω → ℝ} {t : ℕ} {x : Ω} (hf : ∀ z ∈ F.cell t x, f z = 0) :
    F.condExp P f t x = 0 := by
  unfold PrefixFiltration.condExp
  rw [sum_eq_zero fun z hz => by rw [hf z hz, mul_zero], zero_div]

/-- **The complement rule.** With positive weights, the conditional expectation of `1 - f` is
`1` minus that of `f`. -/
theorem condExp_one_sub (hP : ∀ y, 0 < P y) (f : Ω → ℝ) (t : ℕ) (x : Ω) :
    F.condExp P (fun z => 1 - f z) t x = 1 - F.condExp P f t x := by
  have hden : 0 < ∑ z ∈ F.cell t x, P z := sum_pos (fun z _ => hP z) ⟨x, F.mem_cell_self t x⟩
  unfold PrefixFiltration.condExp
  simp only [mul_sub, mul_one, sum_sub_distrib]
  field_simp

/-- **The maximal inequality given a prefix.** Let `M` be a nonnegative martingale. Given the
prefix of length `t₀` of the text `x`, the conditional probability that `M` reaches `λ` at some
time in `[t₀, N]` is at most `M_{t₀}(x) / λ`. We apply `maximal_inequality` with the indicator of
the cell of `x` as the weight known at time `t₀`. -/
theorem condExp_reaches_le {M : ℕ → Ω → ℝ} (hM : IsMartingale F P M) (hP : ∀ y, 0 ≤ P y)
    (hM0 : ∀ t y, 0 ≤ M t y) {lam : ℝ} (hlam : 0 < lam) {t₀ N : ℕ} (hN : t₀ ≤ N) (x : Ω) :
    F.condExp P (reaches M lam t₀ N) t₀ x ≤ M t₀ x / lam := by
  classical
  set h : Ω → ℝ := fun z => if z ∈ F.cell t₀ x then 1 else 0 with hh
  have hknown : F.Known t₀ h := PrefixFiltration.known_indicator _ fun y z hyz => by
    rw [mem_cell_iff, mem_cell_iff, hyz]
  have hh0 : ∀ z, 0 ≤ h z := fun z => by simp only [hh]; split_ifs <;> norm_num
  have hcell : ∀ g : Ω → ℝ, ∑ y, P y * h y * g y = ∑ z ∈ F.cell t₀ x, P z * g z := fun g => by
    rw [← Fintype.sum_ite_mem (F.cell t₀ x)]
    refine sum_congr rfl fun y _ => ?_
    simp only [hh]
    split_ifs <;> ring
  have hconst : ∑ z ∈ F.cell t₀ x, P z * M t₀ z = M t₀ x * ∑ z ∈ F.cell t₀ x, P z := by
    rw [mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [hM.adapted t₀ z x (mem_cell_iff.1 hz)]
    ring
  have key := maximal_inequality hM hP hM0 (lam := lam) hN hknown hh0
  rw [hcell, hcell, hconst] at key
  unfold PrefixFiltration.condExp
  rcases (sum_nonneg fun z (_ : z ∈ F.cell t₀ x) => hP z).lt_or_eq with hpos | hzero
  · rw [div_le_div_iff₀ hpos hlam]
    linarith
  · rw [← hzero, div_zero]
    exact div_nonneg (hM0 t₀ x) hlam.le

end Conditional

/-! ### Shares of the pull -/

section Shares

variable {F : PrefixFiltration Ω S} {P : Ω → ℝ} {B : BehaviorCharacterization Ω n}

/-- Every axis of the pull is nonnegative, since scores lie in `[0, 1]`. -/
theorem pullProcess_nonneg (hP : ∀ y, 0 ≤ P y) (t : ℕ) (y : Ω) (i : Fin n) :
    0 ≤ pullProcess F P B t y i :=
  div_nonneg (sum_nonneg fun z _ => mul_nonneg (hP z) (B.score_mem z i).1)
    (sum_nonneg fun z _ => hP z)

/-- **The pull of a partition adds up to `1`.** If the scores of every finished text add up to
`1`, so does the pull at every prefix. This generalizes `pullProcess_sum_one` from one-hot
characterizations to any partition of a category. -/
theorem pullProcess_sum_eq_one (hP : ∀ y, 0 < P y) (hsum : ∀ y, ∑ i, B.score y i = 1)
    (t : ℕ) (y : Ω) : ∑ i, pullProcess F P B t y i = 1 := by
  have hden : 0 < ∑ z ∈ F.cell t y, P z := sum_pos (fun z _ => hP z) ⟨y, F.mem_cell_self t y⟩
  simp only [pullProcess, PrefixFiltration.condExp, ← sum_div]
  rw [sum_comm]
  simp only [← mul_sum, hsum, mul_one]
  exact div_self hden.ne'

/-- **A dominant axis has share at least `1/n`.** If the entries of `v` add up to `1`, an axis
where `v` is largest carries at least the average `1/n`. -/
theorem one_div_le_of_mem_dominantAxes {v : Fin n → ℝ} (hv : ∑ i, v i = 1) {j : Fin n}
    (hj : j ∈ dominantAxes v) : 1 / (n : ℝ) ≤ v j := by
  have hn : (0 : ℝ) < n := by exact_mod_cast j.pos
  have hle : ∑ i, v i ≤ ∑ _i : Fin n, v j := sum_le_sum fun i _ => mem_dominantAxes.1 hj i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hv] at hle
  rw [div_le_iff₀ hn]
  linarith

/-- **A strict top axis has share above `1/n`.** With at least two axes adding up to `1`, an axis
strictly above every other carries more than the average `1/n`. With one axis the claim fails:
the only axis is the strict top and has share exactly `1`. -/
theorem one_div_lt_of_strictTop (hn : 2 ≤ n) {v : Fin n → ℝ} (hv : ∑ i, v i = 1) {j : Fin n}
    (hj : ∀ i, i ≠ j → v i < v j) : 1 / (n : ℝ) < v j := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast j.pos
  obtain ⟨i, hij⟩ : ∃ i : Fin n, i ≠ j := by
    by_cases h0 : j.val = 0
    · exact ⟨⟨1, hn⟩, fun h => by simp [Fin.ext_iff, h0] at h⟩
    · exact ⟨⟨0, j.pos⟩, fun h => h0 (by simp [Fin.ext_iff] at h; omega)⟩
  have hlt : ∑ k, v k < ∑ _k : Fin n, v j :=
    sum_lt_sum (fun k _ => by
      by_cases hk : k = j
      · rw [hk]
      · exact (hj k hk).le) ⟨i, mem_univ i, hj i hij⟩
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hv] at hlt
  rw [div_lt_iff₀ hnpos]
  linarith

/-- **With two axes, dominance is share at least `1/2`.** If the two entries add up to `1`, axis
`j` is dominant exactly when its entry is at least `1/2`. -/
theorem mem_dominantAxes_two_iff {v : Fin 2 → ℝ} (hv : v 0 + v 1 = 1) (j : Fin 2) :
    j ∈ dominantAxes v ↔ 1 / 2 ≤ v j := by
  rw [mem_dominantAxes, Fin.forall_fin_two]
  fin_cases j
  · -- Axis `0` is dominant iff `v 1 ≤ v 0`, and `v 1 = 1 - v 0`.
    refine ⟨fun h => ?_, fun h => ⟨le_rfl, ?_⟩⟩
    · have := h.2
      simp only [Fin.zero_eta] at this ⊢
      linarith
    · simp only [Fin.zero_eta] at h ⊢
      linarith
  · -- Axis `1` is dominant iff `v 0 ≤ v 1`, and `v 0 = 1 - v 1`.
    refine ⟨fun h => ?_, fun h => ⟨?_, le_rfl⟩⟩
    · have := h.1
      simp only [Fin.mk_one] at this ⊢
      linarith
    · simp only [Fin.mk_one] at h ⊢
      linarith

/-- **A non-dominant axis is below `1/2`.** If nonnegative entries add up to `1` and axis `i` is
not dominant, then some other axis is larger, and the two together carry at most `1`. -/
theorem lt_half_of_not_mem_dominantAxes {v : Fin n → ℝ} (hv0 : ∀ i, 0 ≤ v i)
    (hv : ∑ i, v i = 1) {i : Fin n} (hi : i ∉ dominantAxes v) : v i < 1 / 2 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, v i < v k := by
    by_contra h
    exact hi (mem_dominantAxes.2 fun k => not_lt.1 fun hk => h ⟨k, hk⟩)
  have hik : i ≠ k := fun h => by rw [h] at hk; exact lt_irrefl _ hk
  have hpair : v i + v k ≤ 1 := by
    rw [← hv, ← sum_pair hik]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => hv0 l
  linarith

end Shares

/-! ### Takeover events -/

section Events

variable (F : PrefixFiltration Ω S) (P : Ω → ℝ) (B : BehaviorCharacterization Ω n)

open Classical in
/-- **Axis `j` ever becomes dominant** on the text `y`: the indicator that `j` is among the
dominant axes of the pull at some time in `[t₀, N]`. Ties count as dominant. -/
noncomputable def everDominant (j : Fin n) (t₀ N : ℕ) (y : Ω) : ℝ :=
  if ∃ t, t₀ ≤ t ∧ t ≤ N ∧ j ∈ dominantAxes (pullProcess F P B t y) then 1 else 0

open Classical in
/-- **Axis `j` ever becomes the strict top axis** on the text `y`: the indicator that the pull
on `j` exceeds the pull on every other axis at some time in `[t₀, N]`. -/
noncomputable def everStrictTop (j : Fin n) (t₀ N : ℕ) (y : Ω) : ℝ :=
  if ∃ t, t₀ ≤ t ∧ t ≤ N ∧ ∀ i, i ≠ j → pullProcess F P B t y i < pullProcess F P B t y j
  then 1 else 0

open Classical in
/-- **Axis `i` ever stops being dominant** on the text `y`: the indicator that `i` is missing
from the dominant axes of the pull at some time in `[t₀, N]`. -/
noncomputable def everLosesDominance (i : Fin n) (t₀ N : ℕ) (y : Ω) : ℝ :=
  if ∃ t, t₀ ≤ t ∧ t ≤ N ∧ i ∉ dominantAxes (pullProcess F P B t y) then 1 else 0

end Events

section Compare

variable {M : ℕ → Ω → ℝ} {lam : ℝ} {t₀ N : ℕ} {y : Ω}

omit [Fintype Ω] in
open Classical in
/-- An event that forces `M ≥ λ` at the time it happens is contained in reaching `λ`. Both are
written as indicators of an existence over the times `[t₀, N]`. -/
theorem indicator_le_reaches (Q : ℕ → Prop) (hQ : ∀ t, t₀ ≤ t → t ≤ N → Q t → lam ≤ M t y) :
    (if ∃ t, t₀ ≤ t ∧ t ≤ N ∧ Q t then (1 : ℝ) else 0) ≤ reaches M lam t₀ N y := by
  unfold reaches
  split_ifs with h1 h2
  · exact le_rfl
  · obtain ⟨t, ht0, htN, hq⟩ := h1
    exact absurd ⟨t, ht0, htN, hQ t ht0 htN hq⟩ h2
  · norm_num
  · exact le_rfl

end Compare

/-! ### Takeover bounds -/

section Bounds

variable {F : PrefixFiltration Ω S} {P : Ω → ℝ} {B : BehaviorCharacterization Ω n}

/-- **The share bound, given a prefix** (Theorem 2 of the behavior-dynamics program, from
`BehaviorDynamics.Maximal`, on an axis of the pull).
Let `p` be the share of axis `j` at the prefix of length `t₀` of `x`. Given that prefix, the
probability that the share of `j` ever reaches `λ` by time `N` is at most `p / λ`. No partition is
needed: scores in `[0, 1]` suffice. -/
theorem share_reaches_le (hP : ∀ y, 0 ≤ P y) (j : Fin n) {lam : ℝ} (hlam : 0 < lam)
    {t₀ N : ℕ} (hN : t₀ ≤ N) (x : Ω) :
    F.condExp P (reaches (fun t y => pullProcess F P B t y j) lam t₀ N) t₀ x ≤
      pullProcess F P B t₀ x j / lam :=
  condExp_reaches_le (pullProcess_isMartingale hP j) hP
    (fun t y => pullProcess_nonneg hP t y j) hlam hN x

/-- **The weighted share bound.** For any nonnegative weight `h` known at time `t₀`,
`λ E[h · 1{share of j reaches λ in [t₀, N]}] ≤ E[h · share at t₀]`. Taking `h` the indicator of an
event known at `t₀` bounds the probability of reaching share `λ` given that event. It is the
maximal inequality applied to an axis of the pull. -/
theorem share_reaches_weighted (hP : ∀ y, 0 ≤ P y) (j : Fin n) {lam : ℝ} {t₀ N : ℕ}
    (hN : t₀ ≤ N) {h : Ω → ℝ} (hh : F.Known t₀ h) (hh0 : ∀ y, 0 ≤ h y) :
    lam * ∑ y, P y * h y * reaches (fun t y => pullProcess F P B t y j) lam t₀ N y ≤
      ∑ y, P y * h y * pullProcess F P B t₀ y j :=
  maximal_inequality (pullProcess_isMartingale hP j) hP (fun t y => pullProcess_nonneg hP t y j)
    hN hh hh0

/-- **The takeover bound for `n` axes, given a prefix.** Let the `n` axes partition a category:
the scores of every finished text add up to `1`. Let `p` be the share of axis `j` at the prefix
of length `t₀` of `x`. Given that prefix, the probability that `j` ever becomes dominant by time
`N` (ties allowed) is at most `n p`. A dominant axis has share at least `1/n`, so this is the share
bound at `λ = 1/n`. -/
theorem dominant_takeover_le (hP : ∀ y, 0 < P y) (hsum : ∀ y, ∑ i, B.score y i = 1) (j : Fin n)
    {t₀ N : ℕ} (hN : t₀ ≤ N) (x : Ω) :
    F.condExp P (everDominant F P B j t₀ N) t₀ x ≤ n * pullProcess F P B t₀ x j := by
  have hP0 : ∀ y, 0 ≤ P y := fun y => (hP y).le
  have hn : (0 : ℝ) < n := by exact_mod_cast j.pos
  have hle : ∀ y, everDominant F P B j t₀ N y ≤
      reaches (fun t y => pullProcess F P B t y j) (1 / n) t₀ N y := fun y =>
    indicator_le_reaches _ fun t _ _ ht =>
      one_div_le_of_mem_dominantAxes (pullProcess_sum_eq_one hP hsum t y) ht
  calc F.condExp P (everDominant F P B j t₀ N) t₀ x
      ≤ F.condExp P (reaches (fun t y => pullProcess F P B t y j) (1 / n) t₀ N) t₀ x :=
        condExp_mono hP0 hle t₀ x
    _ ≤ pullProcess F P B t₀ x j / (1 / n) := share_reaches_le hP0 j (by positivity) hN x
    _ = n * pullProcess F P B t₀ x j := by field_simp

/-- **With two axes, the takeover event is reaching share `1/2`.** If the two scores of every text
add up to `1`, axis `j` is dominant exactly when its share is at least `1/2`. -/
theorem everDominant_two_eq_reaches (hP : ∀ y, 0 < P y) {B : BehaviorCharacterization Ω 2}
    (hsum : ∀ y, B.score y 0 + B.score y 1 = 1) (j : Fin 2) (t₀ N : ℕ) (y : Ω) :
    everDominant F P B j t₀ N y = reaches (fun t y => pullProcess F P B t y j) (1 / 2) t₀ N y := by
  have hsum' : ∀ y, ∑ i, B.score y i = 1 := fun y => by rw [Fin.sum_univ_two, hsum]
  have hiff : ∀ t, j ∈ dominantAxes (pullProcess F P B t y) ↔ 1 / 2 ≤ pullProcess F P B t y j :=
    fun t => mem_dominantAxes_two_iff
      (by rw [← Fin.sum_univ_two]; exact pullProcess_sum_eq_one hP hsum' t y) j
  have hex : (∃ t, t₀ ≤ t ∧ t ≤ N ∧ j ∈ dominantAxes (pullProcess F P B t y)) ↔
      ∃ t, t₀ ≤ t ∧ t ≤ N ∧ 1 / 2 ≤ pullProcess F P B t y j :=
    exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => hiff t
  unfold everDominant reaches
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hex.1 h1) h2
  · exact absurd (hex.2 h2) h1
  · rfl

/-- **The two-axis takeover bound, given a prefix.** Two axes partition a category: the scores
`q₁, q₂` of every text satisfy `q₁ + q₂ = 1`. If axis `j` has share `p` at the prefix of length
`t₀` of `x`, the probability that `j` ever becomes dominant (share at least `1/2`) is at most `2p`.
The bound says something only when `p < 1/2`. It is attained (`two_axes_takeover_attained`). -/
theorem two_axes_takeover_le (hP : ∀ y, 0 < P y) {B : BehaviorCharacterization Ω 2}
    (hsum : ∀ y, B.score y 0 + B.score y 1 = 1) (j : Fin 2) {t₀ N : ℕ} (hN : t₀ ≤ N) (x : Ω) :
    F.condExp P (everDominant F P B j t₀ N) t₀ x ≤ 2 * pullProcess F P B t₀ x j := by
  have h := dominant_takeover_le (F := F) hP (fun y => by rw [Fin.sum_univ_two, hsum]) j hN x
  simpa using h

/-- **Becoming the strict top axis has the same bound `n p`.** An axis whose share exceeds every
other share (the strict top axis) is dominant. -/
theorem strictTop_takeover_le (hP : ∀ y, 0 < P y) (hsum : ∀ y, ∑ i, B.score y i = 1)
    (j : Fin n) {t₀ N : ℕ} (hN : t₀ ≤ N) (x : Ω) :
    F.condExp P (everStrictTop F P B j t₀ N) t₀ x ≤ n * pullProcess F P B t₀ x j := by
  refine le_trans (condExp_mono (fun y => (hP y).le) (fun y => ?_) t₀ x)
    (dominant_takeover_le hP hsum j hN x)
  unfold everStrictTop everDominant
  split_ifs with h1 h2
  · exact le_rfl
  · obtain ⟨t, ht0, htN, htop⟩ := h1
    refine absurd ⟨t, ht0, htN, mem_dominantAxes.2 fun i => ?_⟩ h2
    by_cases hi : i = j
    · rw [hi]
    · exact (htop i hi).le
  · norm_num
  · exact le_rfl

open Classical in
/-- The finitely many shares of axis `j` above `1/n` over times `0` to `N`. -/
noncomputable def sharesAbove (F : PrefixFiltration Ω S) (P : Ω → ℝ)
    (B : BehaviorCharacterization Ω n) (j : Fin n) (N : ℕ) : Finset ℝ :=
  ((range (N + 1) ×ˢ (univ : Finset Ω)).image fun ty => pullProcess F P B ty.1 ty.2 j).filter
    fun v => 1 / (n : ℝ) < v

/-- A share above `1/n` at a time up to `N` lies in `sharesAbove`. -/
theorem mem_sharesAbove {j : Fin n} {N t : ℕ} (ht : t ≤ N) (y : Ω)
    (hy : 1 / (n : ℝ) < pullProcess F P B t y j) :
    pullProcess F P B t y j ∈ sharesAbove F P B j N := by
  classical
  simp only [sharesAbove, mem_filter, mem_image, mem_product, mem_range, mem_univ, and_true]
  exact ⟨⟨(t, y), by omega, rfl⟩, hy⟩

/-- **For the strict top axis the bound `n p` is never attained.** With at least two axes that
partition a category and a positive share `p`, the probability of ever becoming the strict top
axis is strictly below `n p`. There are finitely many texts (`Fintype Ω`) and times, so the shares
take finitely many values, and a strict top share is at least some `λ > 1/n`. The share bound at
`λ` is below `n p`. On an infinite tree this argument fails. For `n = 2` and `0 < p < 1/2` the
bound `2p` is still the supremum (`two_axes_strictTop_family`); for `n > 2` we do not show the
supremum. -/
theorem strictTop_takeover_lt (hP : ∀ y, 0 < P y) (hsum : ∀ y, ∑ i, B.score y i = 1)
    (hn : 2 ≤ n) (j : Fin n) {t₀ N : ℕ} (hN : t₀ ≤ N) (x : Ω)
    (hp : 0 < pullProcess F P B t₀ x j) :
    F.condExp P (everStrictTop F P B j t₀ N) t₀ x < n * pullProcess F P B t₀ x j := by
  classical
  have hP0 : ∀ y, 0 ≤ P y := fun y => (hP y).le
  have hnpos : (0 : ℝ) < n := by exact_mod_cast j.pos
  have hshare : ∀ t y, (∀ i, i ≠ j → pullProcess F P B t y i < pullProcess F P B t y j) →
      1 / (n : ℝ) < pullProcess F P B t y j := fun t y h =>
    one_div_lt_of_strictTop hn (pullProcess_sum_eq_one hP hsum t y) h
  rcases (sharesAbove F P B j N).eq_empty_or_nonempty with hempty | hne
  · -- No share ever exceeds `1/n`, so the strict top event never happens.
    have hzero : F.condExp P (everStrictTop F P B j t₀ N) t₀ x = 0 :=
      condExp_eq_zero_of_cell fun z _ => by
        unfold everStrictTop
        refine ite_eq_right_iff.2 fun h => absurd h ?_
        rintro ⟨t, -, htN, htop⟩
        have := mem_sharesAbove htN z (hshare t z htop)
        rw [hempty] at this
        exact absurd this (notMem_empty _)
    rw [hzero]
    positivity
  · -- Otherwise `λ` is the least share above `1/n`, and every strict top share is at least `λ`.
    set lam := (sharesAbove F P B j N).min' hne with hlam
    have hlam_gt : 1 / (n : ℝ) < lam := by
      have := min'_mem _ hne
      rw [← hlam] at this
      simp only [sharesAbove, mem_filter] at this
      exact this.2
    have hlam_pos : 0 < lam := lt_trans (by positivity) hlam_gt
    have hle : ∀ y, everStrictTop F P B j t₀ N y ≤
        reaches (fun t y => pullProcess F P B t y j) lam t₀ N y := fun y =>
      indicator_le_reaches _ fun t _ htN htop =>
        min'_le _ _ (mem_sharesAbove htN y (hshare t y htop))
    calc F.condExp P (everStrictTop F P B j t₀ N) t₀ x
        ≤ F.condExp P (reaches (fun t y => pullProcess F P B t y j) lam t₀ N) t₀ x :=
          condExp_mono hP0 hle t₀ x
      _ ≤ pullProcess F P B t₀ x j / lam := share_reaches_le hP0 j hlam_pos hN x
      _ < pullProcess F P B t₀ x j / (1 / n) := div_lt_div_of_pos_left hp (by positivity) hlam_gt
      _ = n * pullProcess F P B t₀ x j := by field_simp

/-- **Leaving the dominant axis, given a prefix.** Let the axes partition a category and let axis
`i` have share `s` at the prefix of length `t₀` of `x`. The probability that `i` ever stops being
dominant by time `N` is at most `2(1 - s)`. An axis that is not dominant has share below `1/2`,
so the mass `1 - s` of the other axes, itself a nonnegative martingale, must climb above `1/2`. -/
theorem leaves_dominance_le (hP : ∀ y, 0 < P y) (hsum : ∀ y, ∑ i, B.score y i = 1) (i : Fin n)
    {t₀ N : ℕ} (hN : t₀ ≤ N) (x : Ω) :
    F.condExp P (everLosesDominance F P B i t₀ N) t₀ x ≤ 2 * (1 - pullProcess F P B t₀ x i) := by
  have hP0 : ∀ y, 0 ≤ P y := fun y => (hP y).le
  set rest : ℕ → Ω → ℝ := fun t y => F.condExp P (fun z => 1 - B.score z i) t y with hrest
  have hrest_eq : ∀ t y, rest t y = 1 - pullProcess F P B t y i := fun t y =>
    condExp_one_sub hP _ t y
  have hmart : IsMartingale F P rest := F.isMartingale_condExp hP0 _
  have hrest0 : ∀ t y, 0 ≤ rest t y := fun t y => by
    rw [hrest_eq]
    have := pullProcess_nonneg (F := F) (B := B) hP0 t y i
    have hle : pullProcess F P B t y i ≤ 1 := by
      rw [← pullProcess_sum_eq_one hP hsum t y]
      exact single_le_sum (fun k _ => pullProcess_nonneg hP0 t y k) (mem_univ i)
    linarith
  have hle : ∀ y, everLosesDominance F P B i t₀ N y ≤ reaches rest (1 / 2) t₀ N y := fun y =>
    indicator_le_reaches _ fun t _ _ ht => by
      have := lt_half_of_not_mem_dominantAxes (pullProcess_nonneg hP0 t y)
        (pullProcess_sum_eq_one hP hsum t y) ht
      rw [hrest_eq]
      linarith
  calc F.condExp P (everLosesDominance F P B i t₀ N) t₀ x
      ≤ F.condExp P (reaches rest (1 / 2) t₀ N) t₀ x := condExp_mono hP0 hle t₀ x
    _ ≤ rest t₀ x / (1 / 2) := condExp_reaches_le hmart hP0 hrest0 (by norm_num) hN x
    _ = 2 * (1 - pullProcess F P B t₀ x i) := by rw [hrest_eq]; ring

/-- **Staying dominant, given a prefix.** Under the hypotheses of `leaves_dominance_le`, axis `i`
stays dominant at every time in `[t₀, N]` with probability at least `2s - 1`. The bound says
something only when `s > 1/2`. -/
theorem stays_dominant_ge (hP : ∀ y, 0 < P y) (hsum : ∀ y, ∑ i, B.score y i = 1) (i : Fin n)
    {t₀ N : ℕ} (hN : t₀ ≤ N) (x : Ω) :
    2 * pullProcess F P B t₀ x i - 1 ≤
      F.condExp P (fun y => 1 - everLosesDominance F P B i t₀ N y) t₀ x := by
  rw [condExp_one_sub hP]
  linarith [leaves_dominance_le (F := F) hP hsum i hN x]

end Bounds

/-! ### Inside a sink nothing takes over -/

section Sink

variable {F : PrefixFiltration Ω S} {P : Ω → ℝ} {B : BehaviorCharacterization Ω n} {A : Type*}

/-- **Inside a sink a non-dominant axis never takes over** (Eq. B.25 and `isSink_iff`). Read each
text as a token list `word y`, with the prefix of length `t₀` fixing its first `t₀` tokens (`hpre`).
Let `d` be a default on token lists that agrees with the pull (`hd`). If the first `t₀` tokens of
`x` form a sink and axis `j` is not dominant there, then given that prefix the probability that
`j` ever becomes dominant is `0`. The general bound `n p` can be far from this: the share `p` of
`j` may be positive (`sink_takeover_sanity`). -/
theorem sink_takeover_eq_zero (word : Ω → List A) (d : List A → Fin n → ℝ)
    (hd : ∀ t y, d ((word y).take t) = pullProcess F P B t y)
    {t₀ : ℕ} (hpre : ∀ y z, F.pre t₀ y = F.pre t₀ z → (word y).take t₀ = (word z).take t₀)
    (x : Ω) (hsink : IsSink d ((word x).take t₀)) {j : Fin n}
    (hj : j ∉ dominantAxes (d ((word x).take t₀))) (N : ℕ) :
    F.condExp P (everDominant F P B j t₀ N) t₀ x = 0 := by
  classical
  refine condExp_eq_zero_of_cell fun z hz => ?_
  have hzx := hpre z x (mem_cell_iff.1 hz)
  unfold everDominant
  refine ite_eq_right_iff.2 fun h => absurd h ?_
  rintro ⟨t, ht0, -, hjt⟩
  have htake : (word z).take t = (word x).take t₀ ++ ((word z).drop t₀).take (t - t₀) := by
    rw [← hzx, ← List.take_add, Nat.add_sub_cancel' ht0]
  rw [← hd t z, htake, (isSink_iff d _).1 hsink] at hjt
  exact hj hjt

open Classical in
/-- **Inside a sink the final scores are locked** (`IsSink.locks_scores`). Under the reading of
`sink_takeover_eq_zero`, let the default of every finished text be its score (`hfinal`). Given the
sink prefix, the probability that a non-dominant axis `j` is a top-scoring axis of the finished
text is `0`. -/
theorem sink_final_takeover_eq_zero (word : Ω → List A)
    (d : List A → Fin n → ℝ) (hfinal : ∀ y, d (word y) = B.score y) {t₀ : ℕ}
    (hpre : ∀ y z, F.pre t₀ y = F.pre t₀ z → (word y).take t₀ = (word z).take t₀)
    (x : Ω) (hsink : IsSink d ((word x).take t₀)) {j : Fin n}
    (hj : j ∉ dominantAxes (d ((word x).take t₀))) :
    F.condExp P (fun y => if j ∈ dominantAxes (B.score y) then 1 else 0) t₀ x = 0 := by
  refine condExp_eq_zero_of_cell fun z hz => ?_
  have hzx := hpre z x (mem_cell_iff.1 hz)
  have hword : word z = (word x).take t₀ ++ (word z).drop t₀ := by
    rw [← hzx, List.take_append_drop]
  have hlock := hsink.locks_scores (fun l => ∃ y, word y = l) d (fun _ _ => rfl)
    ((word z).drop t₀) ⟨z, hword⟩
  rw [← hword, hfinal] at hlock
  refine ite_eq_right_iff.2 fun h => absurd h ?_
  rw [hlock]
  exact hj

end Sink

/-! ### At the prompt -/

section Prompt

variable {F : PrefixFiltration Ω S} {P : Ω → ℝ} {B : BehaviorCharacterization Ω n}

/-- **The takeover bound at the prompt.** With one prompt (`hroot`), positive probabilities adding
up to `1`, and axes that partition a category (`hsum`), the probability that axis `j` is dominant
at some time `t ≤ N` is at most `n` times its share in the prompt's default. -/
theorem dominant_takeover_le_prompt (hP : ∀ y, 0 < P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) (hsum : ∀ y, ∑ i, B.score y i = 1) (j : Fin n)
    (N : ℕ) :
    ∑ y, P y * everDominant F P B j 0 N y ≤ n * promptDefault P B j := by
  -- The probabilities add up to `1`, so there is a text at which to read the prompt.
  obtain ⟨x⟩ : Nonempty Ω := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp at hP1
  have h := dominant_takeover_le (F := F) hP hsum j (Nat.zero_le N) x
  rwa [F.condExp_zero hroot hP1, pullProcess_zero hroot hP1] at h

/-- **The two-axis takeover bound at the prompt.** Let the two scores of every text add up to `1`
(`hsum`). If axis `j` has share `p` in the prompt's default, the probability that it is dominant at
some time `t ≤ N` is at most `2p`. The bound says something only when `p < 1/2`. -/
theorem two_axes_takeover_le_prompt (hP : ∀ y, 0 < P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) {B : BehaviorCharacterization Ω 2}
    (hsum : ∀ y, B.score y 0 + B.score y 1 = 1) (j : Fin 2) (N : ℕ) :
    ∑ y, P y * everDominant F P B j 0 N y ≤ 2 * promptDefault P B j := by
  have h := dominant_takeover_le_prompt (F := F) hP hP1 hroot
    (fun y => by rw [Fin.sum_univ_two, hsum]) j N
  simpa using h

end Prompt

end LeanInterp.Bridges
