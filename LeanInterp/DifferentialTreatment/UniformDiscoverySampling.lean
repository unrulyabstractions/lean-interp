import LeanInterp.DifferentialTreatment.LawBasics
import LeanInterp.DifferentialTreatment.NoiseRobustnessConvergence

/-!
# Sampling replies: empirical laws and their concentration (our addition)

An auditor does not know the reply laws of the user groups. The auditor samples `n` replies from
each group and works with the **empirical law**: the fraction of the sampled replies that equal
each possible reply. A **plug-in estimate** replaces every unknown law in a formula by its
empirical law. This file gives the one deviation bound that all plug-in estimates of
`UniformDiscovery.lean` use.

* **Reply pool.** `B` is the finite set of user groups, over all groupings that the audit
  considers. The pool holds `n` independent replies of each group. We use one pool for every
  grouping, every group and every axis, so estimates of different candidates are dependent. The
  union bound allows this.
* **Weighted rate.** For a score `g : Y → [0, 1]` and weights `w` on the groups, the weighted rate
  is `∑ w(b) E_b g`. A single rate has one weight `1`. A gap between a group and the rest
  has weight `1` on the group and weights that sum to `-1` on the rest.
* **Deviation bound** (`weightedRate_upper_tail`). The plug-in weighted rate exceeds the
  population one by `s` with probability at most `exp(-2 n s² / κ)`, whenever `∑ w(b)² ≤ κ`. This
  is Hoeffding's inequality (Hoeffding, 1963), from `NoiseRobustnessConvergence.lean`.

The file also gives the elementary rules for `probOf`, the probability of an event under a law on
a finite sample space: monotonicity, the union bound and complements.

## Main declarations

* `probOf_mono`, `probOf_le_sum`, `probOf_add_not`, `one_sub_le_probOf`,
  `probOf_le_of_excluded`, `probOf_le_one`.
* `replyPoolLaw`, `empiricalLaw`, `testMean_empiricalLaw`.
* `weightedRate`, `weightedRate_upper_tail`, `weightedRate_abs_tail`.
-/

namespace LeanInterp.DifferentialTreatment.UniformDiscovery

open Finset Real

/-! ### Rules for probabilities on a finite sample space -/

section Probability

variable {Ω : Type*} [Fintype Ω]

/-- **A larger event is at least as likely**, under nonnegative weights. The decidability instance
of the smaller event is implicit, so that Lean reads it off from the bound that the lemma
extends. -/
theorem probOf_mono {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {E F : Ω → Prop} {_ : DecidablePred E}
    [DecidablePred F] (sub : ∀ ω, E ω → F ω) : probOf P E ≤ probOf P F := by
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hP ω)
  split_ifs with hE hF
  · exact le_rfl
  · exact absurd (sub ω hE) hF
  · exact zero_le_one
  · exact le_rfl

/-- **The union bound.** If the event `E` happens only when some event `E' i` of a finite family
happens, then the probability of `E` is at most the sum of the probabilities of the `E' i`. The
events may depend on each other in any way. -/
theorem probOf_le_sum {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {ι : Type*} (S : Finset ι)
    (E' : ι → Ω → Prop) [∀ i, DecidablePred (E' i)] {E : Ω → Prop} [DecidablePred E]
    (cover : ∀ ω, E ω → ∃ i ∈ S, E' i ω) : probOf P E ≤ ∑ i ∈ S, probOf P (E' i) := by
  unfold probOf
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hP ω)
  have indicator_nonneg : ∀ i ∈ S, (0 : ℝ) ≤ if E' i ω then 1 else 0 := fun i _ => by
    split_ifs <;> norm_num
  split_ifs with happens
  · obtain ⟨i, hi, hE⟩ := cover ω happens
    have term := single_le_sum indicator_nonneg hi
    rwa [ite_eq_left hE] at term
  · exact sum_nonneg indicator_nonneg

/-- An event and its complement have probabilities that sum to `1`. -/
theorem probOf_add_not {P : Ω → ℝ} (hP : IsProbabilityVector P) (E : Ω → Prop)
    [DecidablePred E] : probOf P E + probOf P (fun ω => ¬E ω) = 1 := by
  rw [← hP.2, probOf, probOf, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : E ω <;> simp [h]

/-- **A rare failure is a likely success.** If the complement of `E` has probability at most `δ`,
then `E` has probability at least `1 - δ`. -/
theorem one_sub_le_probOf {P : Ω → ℝ} (hP : IsProbabilityVector P) {E : Ω → Prop}
    [DecidablePred E] {δ : ℝ} (rare : probOf P (fun ω => ¬E ω) ≤ δ) : 1 - δ ≤ probOf P E := by
  linarith [probOf_add_not hP E]

/-- **A likely success excludes a rare failure.** If `E` has probability at least `1 - δ` and rules
out `E'`, then `E'` has probability at most `δ`. -/
theorem probOf_le_of_excluded {P : Ω → ℝ} (hP : IsProbabilityVector P) {E E' : Ω → Prop}
    [DecidablePred E] [DecidablePred E'] {δ : ℝ} (likely : 1 - δ ≤ probOf P E)
    (excluded : ∀ ω, E' ω → ¬E ω) : probOf P E' ≤ δ := by
  have small : probOf P E' ≤ probOf P (fun ω => ¬E ω) := probOf_mono hP.1 excluded
  linarith [probOf_add_not hP E]

/-- A probability is at most `1`. -/
theorem probOf_le_one {P : Ω → ℝ} (hP : IsProbabilityVector P) (E : Ω → Prop)
    [DecidablePred E] : probOf P E ≤ 1 := by
  refine (probOf_mono hP.1 (F := fun _ => True) fun _ _ => trivial).trans_eq ?_
  simp [probOf, hP.2]

end Probability

/-! ### The reply pool and its empirical laws -/

section Pool

variable {B Y : Type*} [Fintype B] [DecidableEq B] [Fintype Y]

/-- **The law of the reply pool.** The outcome `ω (b, k)` is the `k`-th reply sampled from group
`b`. All replies are independent, and those of group `b` have its reply law `law b`. -/
def replyPoolLaw (law : B → Y → ℝ) (n : ℕ) : (B × Fin n → Y) → ℝ := cellLaw fun x => law x.1

/-- The law of the reply pool is a probability vector. -/
theorem replyPoolLaw_isProbabilityVector {law : B → Y → ℝ}
    (hlaw : ∀ b, IsProbabilityVector (law b)) (n : ℕ) :
    IsProbabilityVector (replyPoolLaw law n) :=
  cellLaw_isProbabilityVector fun x => hlaw x.1

variable [DecidableEq Y]

/-- **The empirical law** of group `b` in the pool: the fraction of its `n` sampled replies that
equal each reply. It is `sampleLaw` of `LawBasics.lean` for the replies of `b`. -/
noncomputable abbrev empiricalLaw {n : ℕ} (ω : B × Fin n → Y) (b : B) : Y → ℝ :=
  sampleLaw fun k => ω (b, k)

omit [Fintype B] [DecidableEq B] in
/-- **A mean under the empirical law is a sample average.** -/
theorem testMean_empiricalLaw {n : ℕ} (ω : B × Fin n → Y) (b : B) (g : Y → ℝ) :
    testMean (empiricalLaw ω b) g = (∑ k, g (ω (b, k))) / n := by
  have each : ∀ y, empiricalLaw ω b y * g y = (∑ k, if ω (b, k) = y then g y else 0) / n :=
    fun y => by
      rw [empiricalLaw, sampleLaw, div_mul_eq_mul_div, sum_mul]
      simp only [ite_mul, one_mul, zero_mul]
  simp_rw [testMean, each, ← sum_div]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]

omit [Fintype B] [DecidableEq B] in
/-- With `n ≥ 1` replies, every empirical law is a probability vector. -/
theorem empiricalLaw_isProbabilityVector {n : ℕ} (hn : 0 < n) (ω : B × Fin n → Y) (b : B) :
    IsProbabilityVector (empiricalLaw ω b) := by
  refine ⟨fun y => div_nonneg (sum_nonneg fun k _ => by split_ifs <;> norm_num)
    (Nat.cast_nonneg n), ?_⟩
  have total := testMean_empiricalLaw ω b fun _ => 1
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simpa only [testMean, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    div_self hn'] using total

end Pool

/-! ### Weighted rates and their deviation bound -/

section WeightedRate

variable {B Y : Type*} [Fintype B] [Fintype Y]

/-- **Weighted rate** `∑ w(b) E_b g`: the mean of the score `g` under each group's law, summed with
the weights `w`. -/
def weightedRate (w : B → ℝ) (g : Y → ℝ) (law : B → Y → ℝ) : ℝ := ∑ b, w b * testMean (law b) g

/-- Flipping a score `g` to `1 - g` negates the deviation between two weighted rates, for
probability vectors. A bound for the upper tail of every score therefore bounds the lower tail. -/
theorem weightedRate_flip_sub (w : B → ℝ) (g : Y → ℝ) {law law' : B → Y → ℝ}
    (hlaw : ∀ b, IsProbabilityVector (law b)) (hlaw' : ∀ b, IsProbabilityVector (law' b)) :
    weightedRate w (fun y => 1 - g y) law' - weightedRate w (fun y => 1 - g y) law =
      -(weightedRate w g law' - weightedRate w g law) := by
  have flip : ∀ p : Y → ℝ, IsProbabilityVector p →
      testMean p (fun y => 1 - g y) = 1 - testMean p g := fun p hp => by
    simp only [testMean, mul_sub, mul_one, sum_sub_distrib, hp.2]
  simp only [weightedRate, fun b => flip _ (hlaw b), fun b => flip _ (hlaw' b), mul_sub, mul_one,
    sum_sub_distrib]
  ring

variable [DecidableEq B] [DecidableEq Y]

/-- The interval from `min 0 v` to `max 0 v` contains `v g` for `g ∈ [0, 1]`. -/
private theorem mul_mem_range {v g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    v * g ∈ Set.Icc (min 0 v) (max 0 v) := by
  rcases le_total 0 v with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact ⟨mul_nonneg h hg.1, mul_le_of_le_one_right h hg.2⟩
  · rw [min_eq_right h, max_eq_left h]
    exact ⟨by nlinarith [hg.1, hg.2], mul_nonpos_of_nonpos_of_nonneg h hg.1⟩

/-- **Deviation bound for a plug-in weighted rate.** Sample `n ≥ 1` replies per group. If the
squared weights sum to at most `κ`, the plug-in weighted rate of a `[0, 1]` score exceeds the
population one by `s ≥ 0` with probability at most `exp(-2 n s² / κ)`. -/
theorem weightedRate_upper_tail {law : B → Y → ℝ} (hlaw : ∀ b, IsProbabilityVector (law b))
    {n : ℕ} (hn : 0 < n) (w : B → ℝ) {g : Y → ℝ} (hg : ∀ y, g y ∈ Set.Icc (0 : ℝ) 1) {κ : ℝ}
    (hw : ∑ b, w b ^ 2 ≤ κ) {s : ℝ} (hs : 0 ≤ s) :
    probOf (replyPoolLaw law n)
      (fun ω => s ≤ weightedRate w g (empiricalLaw ω) - weightedRate w g law) ≤
        Real.exp (-2 * n * s ^ 2 / κ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  -- Each sampled reply contributes `w(b)/n · g(reply)`, an independent bounded score.
  set v : B × Fin n → ℝ := fun x => w x.1 / n
  set score : B × Fin n → Y → ℝ := fun x y => v x * g y
  have plugin : ∀ ω, weightedRate w g (empiricalLaw ω) = ∑ x, score x (ω x) := fun ω => by
    simp only [weightedRate, testMean_empiricalLaw, Fintype.sum_prod_type, score, v, mul_sum,
      sum_div]
    exact sum_congr rfl fun b _ => sum_congr rfl fun k _ => by ring
  have population : ∑ x : B × Fin n, testMean (law x.1) (score x) = weightedRate w g law := by
    have each : ∀ x : B × Fin n, testMean (law x.1) (score x) = v x * testMean (law x.1) g :=
      fun x => by
        simp only [testMean, score, mul_sum]
        exact sum_congr rfl fun y _ => by ring
    simp only [each, Fintype.sum_prod_type, v, weightedRate, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact sum_congr rfl fun b _ => by field_simp
  have widths : ∑ x : B × Fin n, (max 0 (v x) - min 0 (v x)) ^ 2 = (∑ b, w b ^ 2) / n := by
    have each : ∀ x : B × Fin n, (max 0 (v x) - min 0 (v x)) ^ 2 = w x.1 ^ 2 / n ^ 2 := fun x => by
      rw [max_sub_min_eq_abs, sq_abs, sub_zero, div_pow]
    simp only [each, Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_div]
    exact sum_congr rfl fun b _ => by field_simp
  rcases (sum_nonneg fun b (_ : b ∈ univ) => sq_nonneg (w b)).eq_or_lt with zero | pos
  · -- All weights vanish: the estimate never moves.
    have weights : ∀ b, w b = 0 := fun b => by
      simpa using (sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (w b)).1 zero.symm b (mem_univ b)
    rcases hs.eq_or_lt with rfl | hs
    · simpa using probOf_le_one (replyPoolLaw_isProbabilityVector hlaw n) _
    · refine le_trans (le_of_eq ?_) (Real.exp_pos _).le
      simp [probOf, weightedRate, weights, not_le.2 hs]
  · have tail := testMean_cellLaw_sumAtLeast_le (fun x : B × Fin n => hlaw x.1)
      (fun x y => mul_mem_range (v := v x) (hg y)) hs (by rw [widths]; positivity)
    rw [widths, population] at tail
    have same : probOf (replyPoolLaw law n)
        (fun ω => s ≤ weightedRate w g (empiricalLaw ω) - weightedRate w g law) =
        testMean (cellLaw fun x : B × Fin n => law x.1)
          (cellSumAtLeast score (weightedRate w g law + s)) := by
      refine sum_congr rfl fun ω _ => ?_
      simp only [replyPoolLaw, cellSumAtLeast, ← plugin, le_sub_iff_add_le']
    rw [same]
    refine tail.trans (Real.exp_le_exp.2 ?_)
    have rewrite : -2 * s ^ 2 / ((∑ b, w b ^ 2) / n) = -(2 * n * s ^ 2 / ∑ b, w b ^ 2) := by
      field_simp
    rw [rewrite, show -2 * n * s ^ 2 / κ = -(2 * n * s ^ 2 / κ) by ring]
    exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) pos hw)

/-- **Two-sided deviation bound.** Under the same hypotheses, the plug-in weighted rate is `s` or
more away from the population one with probability at most `2 exp(-2 n s² / κ)`. -/
theorem weightedRate_abs_tail {law : B → Y → ℝ} (hlaw : ∀ b, IsProbabilityVector (law b))
    {n : ℕ} (hn : 0 < n) (w : B → ℝ) {g : Y → ℝ} (hg : ∀ y, g y ∈ Set.Icc (0 : ℝ) 1) {κ : ℝ}
    (hw : ∑ b, w b ^ 2 ≤ κ) {s : ℝ} (hs : 0 ≤ s) :
    probOf (replyPoolLaw law n)
      (fun ω => s ≤ |weightedRate w g (empiricalLaw ω) - weightedRate w g law|) ≤
        2 * Real.exp (-2 * n * s ^ 2 / κ) := by
  have flipped : ∀ y, 1 - g y ∈ Set.Icc (0 : ℝ) 1 := fun y =>
    ⟨by linarith [(hg y).2], by linarith [(hg y).1]⟩
  -- Side `true` is the upper tail of `g`, side `false` the upper tail of `1 - g`.
  let side : Bool → Y → ℝ := fun up => if up then g else fun y => 1 - g y
  refine (probOf_le_sum (replyPoolLaw_isProbabilityVector hlaw n).1 univ
    (fun (up : Bool) ω =>
      s ≤ weightedRate w (side up) (empiricalLaw ω) - weightedRate w (side up) law)
    fun ω far => ?_).trans ?_
  · rcases le_abs.1 far with up | down
    · exact ⟨true, mem_univ _, by simpa [side] using up⟩
    · refine ⟨false, mem_univ _, ?_⟩
      simp only [side, Bool.false_eq_true, ite_false]
      rwa [weightedRate_flip_sub w g hlaw (empiricalLaw_isProbabilityVector hn ω)]
  · rw [Fintype.sum_bool, two_mul]
    exact add_le_add (weightedRate_upper_tail hlaw hn w hg hw hs)
      (weightedRate_upper_tail hlaw hn w flipped hw hs)

end WeightedRate

end LeanInterp.DifferentialTreatment.UniformDiscovery
