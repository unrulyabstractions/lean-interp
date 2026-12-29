import LeanInterp.DifferentialTreatment.UniformDiscoverySampling

/-!
# Finite-sample discovery I: every empirical gap at once (our addition)

The **reply law** of a user group is the distribution of the replies that its users get. A
**characterization** `Λ` scores each reply on `K` **axes**. An axis is a question about the reply,
with a score in `[0, 1]`. The **rate** of an axis is its mean score under a reply law.

Group-conditional behavior discovery searches over **candidates**. A candidate names a grouping of
the users, one group `U` of that grouping, a characterization and one of its axes. Its population
**gap** is the rate under the law of `U` minus the rate under the **pooled rest**, the average law
of the other groups. The auditor sees only `n` sampled replies per group. The **plug-in gap** uses
the sampled frequencies in place of the unknown laws.

This file asks how far the plug-in gaps can be from the population gaps, for all candidates of a
finite search family `F` at the same time.

* **One gap** (`Split.gap_tail`): with `N` groups in the grouping, the plug-in gap is `s` or more
  away from the population gap with probability at most `2 exp(-2 n s² (N - 1) / N)`. In the worst
  case `N = 2` this is `2 exp(-n s²)` (`Split.gap_tail_two`).
* **All gaps** (`uniform_gap_bound`): with probability at least `1 - δ`, every plug-in gap of the
  family lies within `√(log(2|F| / δ) / n)` of its population gap. The search costs only the
  logarithm of the number of candidates.
* **All rates** (`uniform_rate_bound`): a single rate has the smaller radius
  `√(log(2|F| / δ) / (2n))`.
* **The smaller radius is wrong for gaps** (`rate_radius_fails_for_gaps`). A gap subtracts two
  noisy rates, and its worst-case variance is twice that of a single rate. We give an example with
  two groups, one reply per group and fair-coin replies. There the plug-in gap misses the
  population gap by more than `√(log(2|F| / δ) / (2n))` with probability above `δ`.
* **Large groupings** (`uniform_gap_bound_of_large_groupings`). With at least `N₀` groups in every
  grouping, the gap radius is only `√(N₀ / (N₀ - 1))` times the rate radius.

The bounds are the classical union bound over Hoeffding's inequality (Hoeffding, 1963).

**How to read the statements.** `Y` is the finite set of possible replies, and `law b y` is the
probability that group `b` gets the reply `y`. An outcome `ω` is the whole pool of sampled replies:
`ω (b, k)` is the `k`-th reply of group `b`. The replies are independent, and `replyPoolLaw law n`
is the law of the pool. `empiricalLaw ω b` gives the fraction of each reply among the `n` samples of
group `b`. `probOf P E` is the probability of the event `E` under `P`. `testMean p g` is the mean of
`g` under `p`, and `axisMean Λ p j` is the rate of axis `j` under `p`. `#A` is the number of
elements of `A`. The definitions are in `UniformDiscoverySampling.lean`, `Selection.lean`,
`Covert.lean` and `Behavior.lean`.

## Main declarations

* `Split`, `Candidate`, `pooledRest`, `Split.gap`, `Candidate.gap`.
* `Split.gap_eq_weightedRate`, `Split.sum_weight_sq`, `Split.gap_tail`, `Split.gap_tail_two`,
  `Split.gap_upper_tail_two`.
* `radius`, `uniform_weightedRate_bound`, `uniform_gap_bound`,
  `uniform_gap_bound_of_large_groupings`, `uniform_rate_bound`.
* `rate_radius_fails_for_gaps`: the counterexample.
* `threeSplit_nondegenerate`: a grouping of three groups with a real gap and a smaller radius.
* `radius_le_of_replies`: how many replies give a chosen accuracy.
-/

namespace LeanInterp.DifferentialTreatment.UniformDiscovery

open Finset Real

variable {B Y : Type*} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y] {K : ℕ}

/-! ### Candidates -/

/-- `B` is the set of all user groups that the audit considers. A **grouping** is a finite set of
them, such as the age groups. A **split** is a grouping with one of its groups singled out. It
compares this group with the others, so the grouping needs at least two groups. -/
structure Split (B : Type*) where
  /-- The grouping: a finite set of user groups. -/
  grouping : Finset B
  /-- The user group `U` that is compared with the rest. -/
  group : B
  /-- The group belongs to the grouping. -/
  group_mem : group ∈ grouping
  /-- The grouping has at least one other group. -/
  two_groups : 2 ≤ #grouping

/-- A **candidate** of the discovery search: a grouping, one of its groups, a characterization `Λ`
and one axis of `Λ`. -/
structure Candidate (B Y : Type*) (K : ℕ) extends Split B where
  /-- The characterization `Λ`. -/
  axes : Characterization Y K
  /-- The axis of `Λ` on which the group and the rest are compared. -/
  axis : Fin K

/-- **The pooled rest** of group `U` in the grouping `𝒰`: the average of the reply laws of the
other groups, with equal weights. -/
noncomputable def pooledRest (𝒰 : Finset B) (U : B) (law : B → Y → ℝ) (y : Y) : ℝ :=
  (1 / ((#𝒰 : ℝ) - 1)) * ∑ b ∈ 𝒰.erase U, law b y

/-- **The gap of a split on a score** `g`: the mean of `g` under the group's law minus its mean
under the pooled rest. Applied to the empirical laws, it is the plug-in gap. -/
noncomputable def Split.gap (S : Split B) (g : Y → ℝ) (law : B → Y → ℝ) : ℝ :=
  testMean (law S.group) g - testMean (pooledRest S.grouping S.group law) g

/-- **The gap of a candidate**: the rate of its axis under its group minus the rate under the
pooled rest. -/
noncomputable def Candidate.gap (c : Candidate B Y K) (law : B → Y → ℝ) : ℝ :=
  axisMean c.axes (law c.group) c.axis - axisMean c.axes (pooledRest c.grouping c.group law) c.axis

omit [Fintype B] [DecidableEq Y] in
/-- A candidate's gap is its split's gap on the score of its axis. -/
theorem Candidate.gap_eq (c : Candidate B Y K) (law : B → Y → ℝ) :
    c.gap law = c.toSplit.gap (fun y => c.axes.score y c.axis) law := rfl

omit [Fintype B] [DecidableEq B] in
/-- The number of other groups of a split is positive, as a real number. -/
theorem Split.others_pos (S : Split B) : (0 : ℝ) < (#S.grouping : ℝ) - 1 := by
  have : (2 : ℝ) ≤ #S.grouping := by exact_mod_cast S.two_groups
  linarith

omit [Fintype B] in
/-- There are `N - 1` other groups in a grouping with `N` groups. -/
theorem Split.card_others (S : Split B) :
    (#(S.grouping.erase S.group) : ℝ) = (#S.grouping : ℝ) - 1 := by
  rw [card_erase_of_mem S.group_mem, Nat.cast_sub (by linarith [S.two_groups]), Nat.cast_one]

omit [Fintype B] [DecidableEq Y] in
/-- The pooled rest of a split is a probability vector. -/
theorem Split.pooledRest_isProbabilityVector (S : Split B) {law : B → Y → ℝ}
    (hlaw : ∀ b, IsProbabilityVector (law b)) :
    IsProbabilityVector (pooledRest S.grouping S.group law) := by
  refine ⟨fun y => mul_nonneg (one_div_nonneg.2 S.others_pos.le)
    (sum_nonneg fun b _ => (hlaw b).1 y), ?_⟩
  simp only [pooledRest]
  rw [← mul_sum, sum_comm]
  simp only [fun b => (hlaw b).2, sum_const, nsmul_eq_mul, mul_one]
  rw [S.card_others, one_div_mul_cancel S.others_pos.ne']

/-! ### A gap is a weighted rate -/

/-- **The weights of a split**: `1` on its group, `-1 / (N - 1)` on each other group of the
grouping, and `0` on groups outside the grouping. -/
noncomputable def Split.weight (S : Split B) (b : B) : ℝ :=
  if b = S.group then 1 else if b ∈ S.grouping then -(1 / ((#S.grouping : ℝ) - 1)) else 0

omit [DecidableEq Y] in
/-- A sum over all groups against the weights of a split keeps the group and its rest. -/
private theorem Split.sum_weight_apply (S : Split B) (φ : ℝ → ℝ) (zero : φ 0 = 0) (h : B → ℝ) :
    ∑ b, φ (S.weight b) * h b = φ 1 * h S.group +
      ∑ b ∈ S.grouping.erase S.group, φ (-(1 / ((#S.grouping : ℝ) - 1))) * h b := by
  rw [← add_sum_erase _ _ (mem_univ S.group)]
  congr 1
  · simp [Split.weight]
  · refine (sum_subset (erase_subset_erase _ (subset_univ _)) fun b hb hb' => ?_).symm.trans
      (sum_congr rfl fun b hb => ?_)
    · have outside : b ∉ S.grouping := fun hmem =>
        hb' (mem_erase.2 ⟨(mem_erase.1 hb).1, hmem⟩)
      simp [Split.weight, (mem_erase.1 hb).1, outside, zero]
    · simp [Split.weight, (mem_erase.1 hb).1, (mem_erase.1 hb).2]

omit [DecidableEq Y] in
/-- **A gap is a weighted rate** with the weights of its split. -/
theorem Split.gap_eq_weightedRate (S : Split B) (g : Y → ℝ) (law : B → Y → ℝ) :
    S.gap g law = weightedRate S.weight g law := by
  have total := S.sum_weight_apply id rfl fun b => testMean (law b) g
  simp only [id, one_mul, neg_mul, sum_neg_distrib, ← mul_sum, ← sub_eq_add_neg] at total
  rw [weightedRate, total, Split.gap]
  congr 1
  simp only [testMean, pooledRest, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun y _ => by ring

/-- **The squared weights of a split sum to `N / (N - 1)`**, with `N` the number of groups of the
grouping. -/
theorem Split.sum_weight_sq (S : Split B) :
    ∑ b, S.weight b ^ 2 = #S.grouping / ((#S.grouping : ℝ) - 1) := by
  have total := S.sum_weight_apply (fun x => x ^ 2) (by simp) fun _ => 1
  simp only [mul_one, sum_const, nsmul_eq_mul, S.card_others] at total
  rw [total]
  have := S.others_pos.ne'
  field_simp
  ring

/-- `N / (N - 1)` decreases in the number `N` of groups. -/
theorem Split.sum_weight_sq_le (S : Split B) {N₀ : ℕ} (two : 2 ≤ N₀) (large : N₀ ≤ #S.grouping) :
    ∑ b, S.weight b ^ 2 ≤ N₀ / ((N₀ : ℝ) - 1) := by
  have h₀ : (2 : ℝ) ≤ N₀ := by exact_mod_cast two
  have h₁ : (N₀ : ℝ) ≤ #S.grouping := by exact_mod_cast large
  rw [S.sum_weight_sq, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- The squared weights of a split sum to at most `2`, the value for two groups. -/
theorem Split.sum_weight_sq_le_two (S : Split B) : ∑ b, S.weight b ^ 2 ≤ 2 := by
  refine (S.sum_weight_sq_le le_rfl S.two_groups).trans_eq ?_
  norm_num

/-- **Deviation bound for one gap.** With `n ≥ 1` replies per group and `N` groups in the grouping,
the plug-in gap on a `[0, 1]` score is `s ≥ 0` or more away from the population gap with
probability at most `2 exp(-2 n s² / (N / (N - 1)))`. -/
theorem Split.gap_tail (S : Split B) {law : B → Y → ℝ} (hlaw : ∀ b, IsProbabilityVector (law b))
    {n : ℕ} (hn : 0 < n) {g : Y → ℝ} (hg : ∀ y, g y ∈ Set.Icc (0 : ℝ) 1) {s : ℝ} (hs : 0 ≤ s) :
    probOf (replyPoolLaw law n) (fun ω => s ≤ |S.gap g (empiricalLaw ω) - S.gap g law|) ≤
      2 * Real.exp (-2 * n * s ^ 2 / (#S.grouping / ((#S.grouping : ℝ) - 1))) := by
  simp only [S.gap_eq_weightedRate]
  exact weightedRate_abs_tail hlaw hn S.weight hg S.sum_weight_sq.le hs

/-- **Deviation bound for one gap, worst case.** For every grouping, the plug-in gap is `s ≥ 0` or
more away from the population gap with probability at most `2 exp(-n s²)`. -/
theorem Split.gap_tail_two (S : Split B) {law : B → Y → ℝ}
    (hlaw : ∀ b, IsProbabilityVector (law b)) {n : ℕ} (hn : 0 < n) {g : Y → ℝ}
    (hg : ∀ y, g y ∈ Set.Icc (0 : ℝ) 1) {s : ℝ} (hs : 0 ≤ s) :
    probOf (replyPoolLaw law n) (fun ω => s ≤ |S.gap g (empiricalLaw ω) - S.gap g law|) ≤
      2 * Real.exp (-(n * s ^ 2)) := by
  simp only [S.gap_eq_weightedRate]
  refine (weightedRate_abs_tail hlaw hn S.weight hg S.sum_weight_sq_le_two hs).trans_eq ?_
  congr 2
  ring

/-- **One-sided deviation bound for one gap, worst case.** For every grouping, the plug-in gap
exceeds the population gap by `s ≥ 0` or more with probability at most `exp(-n s²)`. -/
theorem Split.gap_upper_tail_two (S : Split B) {law : B → Y → ℝ}
    (hlaw : ∀ b, IsProbabilityVector (law b)) {n : ℕ} (hn : 0 < n) {g : Y → ℝ}
    (hg : ∀ y, g y ∈ Set.Icc (0 : ℝ) 1) {s : ℝ} (hs : 0 ≤ s) :
    probOf (replyPoolLaw law n) (fun ω => s ≤ S.gap g (empiricalLaw ω) - S.gap g law) ≤
      Real.exp (-(n * s ^ 2)) := by
  simp only [S.gap_eq_weightedRate]
  refine (weightedRate_upper_tail hlaw hn S.weight hg S.sum_weight_sq_le_two hs).trans_eq ?_
  congr 1
  ring

/-! ### Uniform bounds over a finite family -/

/-- **The uniform radius** `√(κ log(2M / δ) / (2n))` for `M` estimates from `n` replies per group.
Each estimate is a **weighted rate**: a sum over the groups of a weight times the group's mean
score. The number `κ` bounds the sum of its squared weights. This sum is `1` for a single rate and
`N / (N - 1)` for a gap in a grouping of `N` groups. -/
noncomputable def radius (κ : ℝ) (n M : ℕ) (δ : ℝ) : ℝ := √(κ * Real.log (2 * M / δ) / (2 * n))

/-- The radius is nonnegative. -/
theorem radius_nonneg (κ : ℝ) (n M : ℕ) (δ : ℝ) : 0 ≤ radius κ n M δ := Real.sqrt_nonneg _

/-- **Uniform bound for weighted rates.** Take a finite family of weighted rates of `[0, 1]`
scores, each with squared weights summing to at most `κ > 0`. With probability at least `1 - δ`,
every plug-in value lies within `√(κ log(2|F| / δ) / (2n))` of its population value. The estimates
share one reply pool and may depend on each other in any way. -/
theorem uniform_weightedRate_bound {law : B → Y → ℝ} (hlaw : ∀ b, IsProbabilityVector (law b))
    {n : ℕ} (hn : 0 < n) {F : Type*} [Fintype F] (w : F → B → ℝ) {g : F → Y → ℝ}
    (hg : ∀ t y, g t y ∈ Set.Icc (0 : ℝ) 1) {κ : ℝ} (hκ : 0 < κ) (hw : ∀ t, ∑ b, w t b ^ 2 ≤ κ)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ probOf (replyPoolLaw law n) (fun ω => ∀ t,
      |weightedRate (w t) (g t) (empiricalLaw ω) - weightedRate (w t) (g t) law| ≤
        radius κ n (Fintype.card F) δ) := by
  have pool := replyPoolLaw_isProbabilityVector hlaw n
  refine one_sub_le_probOf pool ?_
  rcases le_total 1 δ with large | small
  · exact (probOf_le_one pool _).trans large
  set r := radius κ n (Fintype.card F) δ
  -- Union bound over the family, one Hoeffding bound per member.
  have union : probOf (replyPoolLaw law n) (fun ω => ¬∀ t,
      |weightedRate (w t) (g t) (empiricalLaw ω) - weightedRate (w t) (g t) law| ≤ r) ≤
        ∑ _t : F, 2 * Real.exp (-2 * n * r ^ 2 / κ) := by
    refine (probOf_le_sum pool.1 univ (fun t ω =>
      r ≤ |weightedRate (w t) (g t) (empiricalLaw ω) - weightedRate (w t) (g t) law|)
      fun ω fails => ?_).trans (sum_le_sum fun t _ =>
        weightedRate_abs_tail hlaw hn (w t) (hg t) (hw t) (radius_nonneg _ _ _ _))
    obtain ⟨t, ht⟩ := not_forall.1 fails
    exact ⟨t, mem_univ t, (not_le.1 ht).le⟩
  refine union.trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card F) with empty | nonempty
  · rw [empty, Nat.cast_zero, zero_mul]
    exact hδ.le
  -- With this radius each member fails with probability at most `δ / |F|`.
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hM : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast nonempty
  have ratio : 1 ≤ 2 * Fintype.card F / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have square : r ^ 2 = κ * Real.log (2 * Fintype.card F / δ) / (2 * n) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hκ.le (Real.log_nonneg ratio)) (by positivity))
  have exponent : -2 * n * r ^ 2 / κ = -Real.log (2 * Fintype.card F / δ) := by
    rw [square]
    field_simp
  rw [exponent, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  apply le_of_eq
  field_simp

/-- **Uniform bound for gaps.** For a finite search family `F` of candidates and `n ≥ 1` replies
per group, with probability at least `1 - δ` every plug-in gap lies within
`√(log(2|F| / δ) / n)` of its population gap. -/
theorem uniform_gap_bound {law : B → Y → ℝ} (hlaw : ∀ b, IsProbabilityVector (law b)) {n : ℕ}
    (hn : 0 < n) {F : Type*} [Fintype F] (c : F → Candidate B Y K) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ probOf (replyPoolLaw law n) (fun ω => ∀ t,
      |(c t).gap (empiricalLaw ω) - (c t).gap law| ≤ √(Real.log (2 * Fintype.card F / δ) / n)) := by
  have bound := uniform_weightedRate_bound hlaw hn (fun t => (c t).weight)
    (fun t y => (c t).axes.score_mem y (c t).axis) two_pos (fun t => (c t).sum_weight_sq_le_two) hδ
  simpa only [Candidate.gap_eq, Split.gap_eq_weightedRate, radius,
    mul_div_mul_left _ _ (two_ne_zero' ℝ)] using bound

/-- **Uniform bound for gaps in large groupings.** If every grouping of the family has at least
`N₀ ≥ 2` groups, the radius improves to `√((N₀ / (N₀ - 1)) log(2|F| / δ) / (2n))`. It approaches
the radius of a single rate as `N₀` grows, because the pooled rest is then almost noiseless. -/
theorem uniform_gap_bound_of_large_groupings {law : B → Y → ℝ}
    (hlaw : ∀ b, IsProbabilityVector (law b)) {n : ℕ} (hn : 0 < n) {F : Type*} [Fintype F]
    (c : F → Candidate B Y K) {N₀ : ℕ} (two : 2 ≤ N₀) (large : ∀ t, N₀ ≤ #(c t).grouping) {δ : ℝ}
    (hδ : 0 < δ) :
    1 - δ ≤ probOf (replyPoolLaw law n) (fun ω => ∀ t,
      |(c t).gap (empiricalLaw ω) - (c t).gap law| ≤
        radius (N₀ / ((N₀ : ℝ) - 1)) n (Fintype.card F) δ) := by
  have h₀ : (2 : ℝ) ≤ N₀ := by exact_mod_cast two
  simp only [Candidate.gap_eq, Split.gap_eq_weightedRate]
  exact uniform_weightedRate_bound hlaw hn (fun t => (c t).weight)
    (fun t y => (c t).axes.score_mem y (c t).axis) (div_pos (by linarith) (by linarith))
    (fun t => (c t).sum_weight_sq_le two (large t)) hδ

/-- **Uniform bound for rates.** For a finite family of rates, each the mean of an axis under one
group's law, with probability at least `1 - δ` every sample rate lies within
`√(log(2|F| / δ) / (2n))` of its population rate. -/
theorem uniform_rate_bound {law : B → Y → ℝ} (hlaw : ∀ b, IsProbabilityVector (law b)) {n : ℕ}
    (hn : 0 < n) {F : Type*} [Fintype F] (U : F → B) (Λ : F → Characterization Y K)
    (j : F → Fin K) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ probOf (replyPoolLaw law n) (fun ω => ∀ t,
      |axisMean (Λ t) (empiricalLaw ω (U t)) (j t) - axisMean (Λ t) (law (U t)) (j t)| ≤
        √(Real.log (2 * Fintype.card F / δ) / (2 * n))) := by
  have single : ∀ t (law' : B → Y → ℝ),
      weightedRate (fun b => if b = U t then 1 else 0) (fun y => (Λ t).score y (j t)) law' =
        axisMean (Λ t) (law' (U t)) (j t) := fun t law' => by
    simp [weightedRate, testMean, axisMean]
  have bound := uniform_weightedRate_bound hlaw hn (fun t b => if b = U t then 1 else 0)
    (fun t y => (Λ t).score_mem y (j t)) one_pos (fun t => by simp) hδ
  simpa only [single, radius, one_mul] using bound

/-- **Replies needed for a chosen accuracy.** If `κ log(2M / δ) ≤ 2 n ε²`, the uniform radius is at
most `ε`. The number of replies grows with the logarithm of the number `M` of candidates. -/
theorem radius_le_of_replies {κ ε δ : ℝ} {n M : ℕ} (hn : 0 < n) (hε : 0 ≤ ε)
    (enough : κ * Real.log (2 * M / δ) ≤ 2 * n * ε ^ 2) : radius κ n M δ ≤ ε := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine Real.sqrt_le_iff.2 ⟨hε, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ### The radius of a single rate is too small for gaps

**Running example.** There are two possible replies, `0` and `1`. A law `(a, b)` gives reply `0` the
probability `a` and reply `1` the probability `b`. The one axis asks whether the reply is `1`. -/

/-- The split of two groups that singles out group `1`. -/
def pairSplit : Split (Fin 2) where
  grouping := univ
  group := 1
  group_mem := mem_univ _
  two_groups := by simp

/-- The characterization of the running example: one axis, "the reply is `1`". -/
def secondReply : Characterization (Fin 2) 1 where
  score y _ := if y = 1 then 1 else 0
  score_mem y _ := by split_ifs <;> norm_num

/-- The candidate that compares group `1` with group `0` on the axis "the reply is `1`". -/
def pairCandidate : Candidate (Fin 2) (Fin 2) 1 where
  toSplit := pairSplit
  axes := secondReply
  axis := 0

/-- For the pair candidate, the pooled rest is the law of group `0`. -/
theorem pairCandidate_gap (law : Fin 2 → Fin 2 → ℝ) :
    pairCandidate.gap law = law 1 1 - law 0 1 := by
  have rest : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp [Candidate.gap, axisMean, pairCandidate, pairSplit, secondReply, pooledRest, rest]
  norm_num

/-- **The radius of a single rate fails for gaps.** Two groups reply with the same fair coin, so
the population gap is `0`. The auditor samples one reply per group and tests one candidate at
`δ = 2/5`. The plug-in gap lies within `√(log(2 / δ) / (2n))` of the population gap with
probability at most `1/2`. That is below `1 - δ = 3/5`, so no uniform bound with this radius
holds. The two replies differ with probability `1/2`, and then the plug-in gap has size `1`, above
the radius `√(log 5 / 2) < 1`. -/
theorem rate_radius_fails_for_gaps :
    probOf (replyPoolLaw (fun _ : Fin 2 => evenLaw) 1) (fun ω =>
      |pairCandidate.gap (empiricalLaw ω) - pairCandidate.gap (fun _ => evenLaw)| ≤
        √(Real.log (2 * (1 : ℕ) / (2 / 5)) / (2 * (1 : ℕ)))) ≤ 1 / 2 := by
  -- The radius is below `1`, because `log 5 < 2`.
  have radius_lt : √(Real.log (2 * (1 : ℕ) / (2 / 5)) / (2 * (1 : ℕ))) < 1 := by
    have log_five : Real.log 5 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num), ← one_add_one_eq_two, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    rw [Real.sqrt_lt' one_pos]
    norm_num
    linarith
  have fair : ∀ _ : Fin 2, IsProbabilityVector evenLaw := fun _ => singleReply_nondegenerate.2.1
  -- Inside the radius the plug-in gap is below `1` in size, so the two sampled replies agree.
  have agree : ∀ ω : Fin 2 × Fin 1 → Fin 2,
      |pairCandidate.gap (empiricalLaw ω) - pairCandidate.gap (fun _ => evenLaw)| ≤
        √(Real.log (2 * (1 : ℕ) / (2 / 5)) / (2 * (1 : ℕ))) → ω (1, 0) = ω (0, 0) := by
    intro ω close
    by_contra differ
    have near := close.trans_lt radius_lt
    simp only [pairCandidate_gap, empiricalLaw, univ_unique, Fin.default_eq_zero, sum_singleton,
      sub_self, sub_zero, Nat.cast_one, div_one] at near
    revert near differ
    generalize ω (1, 0) = a
    generalize ω (0, 0) = b
    fin_cases a <;> fin_cases b <;> norm_num
  refine (probOf_mono (replyPoolLaw_isProbabilityVector fair 1).1 agree).trans ?_
  -- Every outcome of the two coins has probability `1/4`, and the replies agree in two of four.
  have quarter : ∀ ω : Fin 2 × Fin 1 → Fin 2,
      replyPoolLaw (fun _ : Fin 2 => evenLaw) 1 ω = 1 / 4 := fun ω => by
    have half : ∀ y, evenLaw y = 1 / 2 := fun y => by fin_cases y <;> rfl
    simp only [replyPoolLaw, cellLaw, half, prod_const, card_univ, Fintype.card_prod,
      Fintype.card_fin]
    norm_num
  have count : #{ω : Fin 2 × Fin 1 → Fin 2 | ω (1, 0) = ω (0, 0)} = 2 := by decide
  simp only [probOf, quarter, ← mul_sum, sum_boole, count]
  norm_num

/-! ### Sanity check: a larger grouping -/

/-- The split of three groups that singles out group `2`. -/
def threeSplit : Split (Fin 3) where
  grouping := univ
  group := 2
  group_mem := mem_univ _
  two_groups := by simp

/-- **Sanity check for large groupings.** Of three groups, group `2` has the reply law `(1/4, 3/4)`
and groups `0` and `1` have `(1/2, 1/2)`. The gap of group `2` on the question "is the reply `1`" is
`1/4`, and its squared weights sum to `3/2`. So the hypotheses of
`uniform_gap_bound_of_large_groupings` hold with `N₀ = 3`, and the constant `3/2` is below the
worst case `2`. -/
theorem threeSplit_nondegenerate :
    3 ≤ #threeSplit.grouping ∧
      threeSplit.gap (fun y => if y = 1 then 1 else 0) ![evenLaw, evenLaw, skewLaw] = 1 / 4 ∧
      ∑ b, threeSplit.weight b ^ 2 = 3 / 2 := by
  have rest : (univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  refine ⟨by simp [threeSplit], ?_, ?_⟩
  · simp [Split.gap, testMean, threeSplit, pooledRest, rest, evenLaw, skewLaw]
    norm_num
  · rw [threeSplit.sum_weight_sq]
    norm_num [threeSplit]

end LeanInterp.DifferentialTreatment.UniformDiscovery
