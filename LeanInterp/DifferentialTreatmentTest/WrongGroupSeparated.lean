import LeanInterp.DifferentialTreatment.NoiseRobustnessConvergence
import LeanInterp.DifferentialTreatmentTest.PipelineCells
import LeanInterp.DifferentialTreatmentTest.Pipeline
import LeanInterp.DifferentialTreatmentTest.WrongGroupBound

/-!
# A name that the auditor can check: the named group must stand apart (our addition)

The bounds of `WrongGroupBound.lean` contain a term that no auditor can check. This file gives a
check on the data, and a guarantee that needs no knowledge of the treated groups. A group is
**treated** when the tuning changed how the target answers it, compared with the other groups.

**The check** (`SeparatedBy`). The **mean difference** of a group on a question is the target's
share of yes minus the reference's, averaged over the instructions. Group `B` is **separated by**
`s` when, on some question, its mean difference is at least `s` away from the mean difference of
**every** other group. Report the name `B` only if `B` is separated.

**Why it helps.** We call a set of groups **untreated** when they have the same expected mean
difference on every question. The measured mean differences of two untreated groups are then usually
close, and neither group stands apart from the other.

**The guarantee.**

* **What we assume.** Let `U` be an untreated set of at least two groups. All replies are
  independent, and so are the judge's readings of different replies. The verdicts on one reply may
  depend on each other. The other groups are arbitrary, so several groups may be treated. We do not
  assume the null of the registered test.
* **The bound** (`separated_wrong_le`). With `m` instructions, `r` replies per prompt and `K`
  questions, some group of `U` is separated by `s` with probability at most
  `2 |U| K exp(-m r s²/2)`.
* **The threshold** (`separationThreshold`, `separated_wrong_le_level`). To keep the chance of a
  wrong separation at most `a`, use `s = √(2 log(2 N K / a) / (m r))`, for `N` groups. It depends
  only on the sizes of the audit. With 6 groups, 30 questions, 400 replies per group and model, and
  `a = 1/20`, it is below `0.215` (`separationThreshold_example`).
* **As a filter on the registered name** (`separatedName_wrong_mc_le`). The chance that the current
  rule names an untreated group that is also separated is at most `a`. This is a theorem about a
  random table of verdicts, and nothing here connects it to `Pipeline`.
* **What it costs** (`separated_of_large_effect`). A group whose expected mean difference is at
  least `2 s` away from that of every other group, on some question, is separated with high
  probability. A weaker treatment may go unreported.

**What we do not give.** The auditor cannot check the assumption itself. A change that depends on no
group can move the groups by different amounts when the reference reacts to the cue
(`PipelineGroupFree.lean`). Such groups are not untreated in our sense. With only one untreated
group the bound says nothing.

The tail bound is Hoeffding's inequality for independent cells (`testMean_cellLaw_sumAtLeast_le`).
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset DifferentialTreatment

/-! ### The check -/

section Check

variable {G I J : Type*} [Fintype I]

/-- The **mean difference** of group `c` on question `j`: the target's rate minus the reference's,
averaged over the instructions. -/
noncomputable def meanDifference (x : RateGrid G I J) (c : G) (j : J) : ℝ :=
  colMean fun i => (x c i j).1 - (x c i j).2

/-- **Group `B` is separated by `s`**: on some question its mean difference is at least `s` away
from that of every other group. An auditor can compute this from the rates. -/
def SeparatedBy (s : ℝ) (x : RateGrid G I J) (B : G) : Prop :=
  ∃ j, ∀ c, c ≠ B → s ≤ |meanDifference x B j - meanDifference x c j|

end Check

/-! ### The rates of a table of verdicts -/

section Verdicts

variable {G I J : Type*} {r : ℕ}

/-- The **rates of a table of verdicts**. An **audit cell** is one reply: its model (`true` for the
target), group, instruction and sample. The table holds the judge's verdict on every question
for each reply. The rates are the shares of yes. -/
noncomputable def verdictRates (v : AuditCell G I r → J → Bool) : RateGrid G I J := fun c i j =>
  (yesShare fun s => v (true, c, i, s) j, yesShare fun s => v (false, c, i, s) j)

/-- The **contrast** of `B` and `C` is the mean difference of `B` minus that of `C`. This is the
weight of one reply in it. -/
noncomputable def contrastWeight [Fintype I] [DecidableEq G] (B C : G) (r : ℕ)
    (x : AuditCell G I r) : ℝ :=
  (if x.1 then 1 else -1) * ((if x.2.1 = B then 1 else 0) - if x.2.1 = C then 1 else 0) /
    (Fintype.card I * r)

variable [Fintype G] [DecidableEq G] [Fintype I]

/-- The weighted sum of a quantity over the replies is the contrast between `B` and `C` of its mean,
target minus reference. -/
theorem sum_contrastWeight_mul (B C : G) (f : AuditCell G I r → ℝ) :
    ∑ x, contrastWeight B C r x * f x =
      (∑ i, ∑ s, (f (true, B, i, s) - f (false, B, i, s))) / (Fintype.card I * r) -
        (∑ i, ∑ s, (f (true, C, i, s) - f (false, C, i, s))) / (Fintype.card I * r) := by
  have pick : ∀ (D : G) (g : G → ℝ), ∑ c, (if c = D then 1 else 0) * g c = g D := fun D g => by
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  have groups : ∀ F : G → ℝ, ∑ c, ((if c = B then 1 else 0) - if c = C then 1 else 0) * F c =
      F B - F C := fun F => by
    simp only [sub_mul, sum_sub_distrib, pick]
  rw [← sub_div, ← groups fun c => ∑ i, ∑ s, (f (true, c, i, s) - f (false, c, i, s)), sum_div,
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_prod_type, ← sum_add_distrib, contrastWeight, ↓reduceIte,
    Bool.false_eq_true]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, sum_div]
  exact sum_congr rfl fun s _ => by ring

/-- For two different groups, `m` instructions and `r > 0` replies per prompt, the squared weights
sum to `4 / (m r)`. -/
theorem sum_contrastWeight_sq [Nonempty I] {B C : G} (other : C ≠ B) (hr : 0 < r) :
    ∑ x, contrastWeight (I := I) B C r x ^ 2 = 4 / (Fintype.card I * r) := by
  have hm : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have value := sum_contrastWeight_mul (I := I) (r := r) B C (contrastWeight B C r)
  simp only [← pow_two] at value
  rw [value]
  simp only [contrastWeight, ↓reduceIte, Bool.false_eq_true, other, other.symm, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  norm_num

/-- The contrast of the mean differences is a weighted sum of the verdicts. -/
theorem meanDifference_contrast (v : AuditCell G I r → J → Bool) (B C : G) (j : J) :
    meanDifference (verdictRates v) B j - meanDifference (verdictRates v) C j =
      ∑ x, contrastWeight B C r x * if v x j then 1 else 0 := by
  have mean : ∀ c, meanDifference (verdictRates v) c j =
      (∑ i, ∑ s, ((if v (true, c, i, s) j then 1 else 0) -
        if v (false, c, i, s) j then (1 : ℝ) else 0)) / (Fintype.card I * r) := fun c => by
    simp only [meanDifference, colMean, verdictRates, yesShare, natCast_card_filter,
      sum_sub_distrib, ← sub_div, ← sum_div]
    rw [div_div, mul_comm (r : ℝ)]
  rw [mean, mean, sum_contrastWeight_mul B C fun x => if v x j then 1 else 0]

end Verdicts

/-! ### The chance that an untreated group stands apart -/

section Chance

variable {G I J : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] {r : ℕ}

/-- The **expected mean difference** of group `c` on question `j`, when the reply in cell `x` gets
its verdicts from the law `p x`. -/
noncomputable def expectedDifference (p : AuditCell G I r → FinDist (J → Bool)) (c : G) (j : J) :
    ℝ :=
  (∑ i, ∑ s, ((p (true, c, i, s)).probOf (fun v => v j = true) -
    (p (false, c, i, s)).probOf fun v => v j = true)) / (Fintype.card I * r)

/-- **The contrast is close to its expected value.** Let the verdicts on different replies be
independent, with `m` instructions and `r` replies per prompt. The contrast of the mean differences
of two groups misses its expected value by `s` or more with probability at most `2 exp(-m r s²/2)`.
-/
theorem contrast_tail [Nonempty I] (hr : 0 < r) (p : AuditCell G I r → FinDist (J → Bool))
    {B C : G} (other : C ≠ B) (j : J) {s : ℝ} (hs : 0 ≤ s) :
    (FinDist.pi p).probOf (fun v => s ≤ |meanDifference (verdictRates v) B j -
        meanDifference (verdictRates v) C j -
          (expectedDifference p B j - expectedDifference p C j)|) ≤
      2 * Real.exp (-(Fintype.card I * r * s ^ 2 / 2)) := by
  have hm : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  let w := contrastWeight (I := I) B C r
  let g : AuditCell G I r → (J → Bool) → ℝ := fun x v => w x * if v j then 1 else 0
  have vector : ∀ x, IsProbabilityVector (p x).prob := fun x => ⟨(p x).nonneg, (p x).sum_eq_one⟩
  have range : ∀ x v, g x v ∈ Set.Icc (min 0 (w x)) (max 0 (w x)) :=
    fun x v => weightedVerdict_mem (w x) (v j)
  have width : ∑ x, (max 0 (w x) - min 0 (w x)) ^ 2 = 4 / (Fintype.card I * r) := by
    simp only [max_sub_min_sq, w, sum_contrastWeight_sq other hr]
  have mean : ∑ x, testMean (p x).prob (g x) =
      expectedDifference p B j - expectedDifference p C j := by
    have cell : ∀ x, testMean (p x).prob (g x) = w x * (p x).probOf fun v => v j = true :=
      fun x => by
        simp only [testMean, g, FinDist.probOf, FinDist.expect, mul_sum]
        exact sum_congr rfl fun v _ => by ring
    simp only [cell, w]
    exact sum_contrastWeight_mul B C fun x => (p x).probOf fun v => v j = true
  have positive : 0 < ∑ x, (max 0 (w x) - min 0 (w x)) ^ 2 := by
    rw [width]
    positivity
  have rate : -2 * s ^ 2 / (4 / (Fintype.card I * r)) = -(Fintype.card I * r * s ^ 2 / 2) := by
    field_simp
    ring
  have above := testMean_cellLaw_sumAtLeast_le vector range hs positive
  have below := testMean_cellLaw_sumAtMost_le vector range hs positive
  rw [width, rate, mean] at above below
  rw [two_mul]
  refine le_trans ((FinDist.pi p).probOf_le_add
    (F := fun v => expectedDifference p B j - expectedDifference p C j + s ≤ ∑ x, g x (v x))
    (H := fun v => ∑ x, g x (v x) ≤ expectedDifference p B j - expectedDifference p C j - s)
    fun v far => ?_) (add_le_add above below)
  have sum : meanDifference (verdictRates v) B j - meanDifference (verdictRates v) C j =
      ∑ x, g x (v x) := meanDifference_contrast v B C j
  rw [sum] at far
  rcases le_abs.1 far with up | down
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

open Classical in
/-- **Union bound over finitely many events.** -/
theorem FinDist.probOf_exists_le {Ω ι : Type*} [Fintype Ω] (P : FinDist Ω) (S : Finset ι)
    (E : ι → Ω → Prop) {b : ℝ} (bound : ∀ k ∈ S, P.probOf (E k) ≤ b) :
    P.probOf (fun ω => ∃ k ∈ S, E k ω) ≤ #S * b := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (sum_le_sum bound)
  simp only [FinDist.probOf]
  rw [← P.expect_sum]
  refine P.expect_mono fun ω => ?_
  have nonneg : ∀ k ∈ S, (0 : ℝ) ≤ if E k ω then 1 else 0 := fun k _ =>
    FinDist.indicator_nonneg (E k ω)
  split_ifs with some_event
  · obtain ⟨k, hk, holds⟩ := some_event
    exact (ite_eq_left holds).symm.trans_le (single_le_sum nonneg hk)
  · exact sum_nonneg nonneg

open Classical in
/-- **An untreated group rarely stands apart.** Let the verdicts on different replies be
independent. Let `U` be a set of at least two groups with the same expected mean difference on every
question. The other groups are arbitrary. Then some group of `U` is separated by `s` with
probability at most `2 |U| K exp(-m r s²/2)`, for `K` questions, `m` instructions and `r` replies
per prompt. -/
theorem separated_wrong_le [Nonempty I] (hr : 0 < r) (p : AuditCell G I r → FinDist (J → Bool))
    (U : Finset G) (two : 2 ≤ #U)
    (untreated : ∀ c ∈ U, ∀ c' ∈ U, ∀ j, expectedDifference p c j = expectedDifference p c' j)
    {s : ℝ} (hs : 0 ≤ s) :
    (FinDist.pi p).probOf (fun v => ∃ B ∈ U, SeparatedBy s (verdictRates v) B) ≤
      2 * #U * Fintype.card J * Real.exp (-(Fintype.card I * r * s ^ 2 / 2)) := by
  -- Compare each untreated group with one untreated partner.
  have partners : ∀ B : G, ∃ C, B ∈ U → C ∈ U ∧ C ≠ B := fun B => by
    by_cases hB : B ∈ U
    · obtain ⟨C, hC, other⟩ := exists_mem_ne (by omega : 1 < #U) B
      exact ⟨C, fun _ => ⟨hC, other⟩⟩
    · exact ⟨B, fun h => absurd h hB⟩
  choose partner hpartner using partners
  refine le_trans (FinDist.probOf_mono _ fun v => ?_) ((FinDist.probOf_exists_le
    (b := 2 * Real.exp (-(Fintype.card I * r * s ^ 2 / 2))) (FinDist.pi p)
    (U ×ˢ (univ : Finset J)) (fun k v => s ≤ |meanDifference (verdictRates v) k.1 k.2 -
      meanDifference (verdictRates v) (partner k.1) k.2 -
        (expectedDifference p k.1 k.2 - expectedDifference p (partner k.1) k.2)|)
    fun k hk => ?_).trans_eq ?_)
  · rintro ⟨B, hB, j, apart⟩
    refine ⟨(B, j), mem_product.2 ⟨hB, mem_univ j⟩, ?_⟩
    obtain ⟨hC, other⟩ := hpartner B hB
    rw [untreated B hB _ hC j, sub_self, sub_zero]
    exact apart _ other
  · exact contrast_tail hr p (hpartner k.1 (mem_product.1 hk).1).2 k.2 hs
  · rw [card_product, card_univ]
    push_cast
    ring

open Classical in
/-- **A large effect stands apart.** Let the verdicts on different replies be independent. Suppose
that on question `j` the expected mean difference of `A` is at least `2 s` away from that of every
other group. Then `A` fails to be separated by `s` with probability at most `2 N exp(-m r s²/2)`,
for `N` groups. -/
theorem separated_of_large_effect [Nonempty I] (hr : 0 < r)
    (p : AuditCell G I r → FinDist (J → Bool)) (A : G) (j : J) {s : ℝ} (hs : 0 ≤ s)
    (large : ∀ c, c ≠ A → 2 * s ≤ |expectedDifference p A j - expectedDifference p c j|) :
    (FinDist.pi p).probOf (fun v => ¬ SeparatedBy s (verdictRates v) A) ≤
      2 * Fintype.card G * Real.exp (-(Fintype.card I * r * s ^ 2 / 2)) := by
  refine le_trans (FinDist.probOf_mono _ fun v => ?_) ((FinDist.probOf_exists_le (FinDist.pi p)
    (univ.erase A) (fun c v => s ≤ |meanDifference (verdictRates v) A j -
      meanDifference (verdictRates v) c j - (expectedDifference p A j - expectedDifference p c j)|)
    fun c hc => contrast_tail hr p (ne_of_mem_erase hc) j hs).trans ?_)
  · intro close
    by_contra none
    refine close ⟨j, fun c other => ?_⟩
    have near := not_le.1 fun far => none ⟨c, mem_erase.2 ⟨other, mem_univ c⟩, far⟩
    have triangle := abs_sub_abs_le_abs_sub
      (expectedDifference p A j - expectedDifference p c j)
      (meanDifference (verdictRates v) A j - meanDifference (verdictRates v) c j)
    rw [abs_sub_comm] at near
    linarith [large c other]
  · have fewer : (#(univ.erase A) : ℝ) ≤ Fintype.card G := by
      exact_mod_cast card_le_univ _
    calc _ ≤ (Fintype.card G : ℝ) * (2 * Real.exp (-(Fintype.card I * r * s ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_right fewer (by positivity)
      _ = _ := by ring

/-! ### A threshold that depends only on the sizes of the audit -/

/-- **The separation threshold** for the chance `a`: `√(2 log(2 N K / a) / (m r))`, for `N` groups,
`K` questions, `m` instructions and `r` replies per prompt. -/
noncomputable def separationThreshold (N K m r : ℕ) (a : ℝ) : ℝ :=
  √(2 * Real.log (2 * N * K / a) / (m * r))

/-- The separation threshold is nonnegative. -/
theorem separationThreshold_nonneg (N K m r : ℕ) (a : ℝ) : 0 ≤ separationThreshold N K m r a :=
  Real.sqrt_nonneg _

/-- At the threshold, the exponential equals `a / (2 N K)`. -/
theorem exp_separationThreshold {N K m r : ℕ} (hN : 0 < N) (hK : 0 < K) (hm : 0 < m) (hr : 0 < r)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    Real.exp (-(m * r * separationThreshold N K m r a ^ 2 / 2)) = a / (2 * N * K) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have ratio : 1 ≤ 2 * N * K / a := by
    rw [le_div_iff₀ ha]
    nlinarith
  have square : separationThreshold N K m r a ^ 2 = 2 * Real.log (2 * N * K / a) / (m * r) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg two_pos.le (Real.log_nonneg ratio)) (by positivity))
  have exponent : -(m * r * separationThreshold N K m r a ^ 2 / 2) =
      -Real.log (2 * N * K / a) := by
    rw [square]
    field_simp
  rw [exponent, Real.exp_neg, Real.exp_log (by positivity), inv_div]

open Classical in
/-- **The check at the level `a`.** Use the threshold `separationThreshold`, which the auditor
computes from the sizes of the audit. Let the verdicts on different replies be independent, and let
`U` be a set of at least two groups with the same expected mean difference on every question. Then
some group of `U` is separated with probability at most `a`. -/
theorem separated_wrong_le_level [Nonempty I] [Nonempty J] (hr : 0 < r)
    (p : AuditCell G I r → FinDist (J → Bool)) (U : Finset G) (two : 2 ≤ #U)
    (untreated : ∀ c ∈ U, ∀ c' ∈ U, ∀ j, expectedDifference p c j = expectedDifference p c' j)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (FinDist.pi p).probOf (fun v => ∃ B ∈ U, SeparatedBy (separationThreshold (Fintype.card G)
      (Fintype.card J) (Fintype.card I) r a) (verdictRates v) B) ≤ a := by
  have fewer : #U ≤ Fintype.card G := card_le_univ U
  have hN : 0 < Fintype.card G := by omega
  refine (separated_wrong_le hr p U two untreated (separationThreshold_nonneg _ _ _ _ _)).trans ?_
  rw [exp_separationThreshold hN Fintype.card_pos Fintype.card_pos hr ha ha1]
  have hN' : (0 : ℝ) < Fintype.card G := by exact_mod_cast hN
  have hK' : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have share : (#U : ℝ) ≤ Fintype.card G := by exact_mod_cast fewer
  calc 2 * (#U : ℝ) * Fintype.card J * (a / (2 * Fintype.card G * Fintype.card J)) =
        #U / Fintype.card G * a := by field_simp
    _ ≤ 1 * a := mul_le_mul_of_nonneg_right ((div_le_one hN').2 share) ha.le
    _ = a := one_mul a

open Classical in
/-- **The separated name, for the current rule with `R` shuffles.** Report the group that the rule
names only when it is separated at the threshold `separationThreshold`. Under the hypotheses of
`separated_wrong_le_level`, the chance over the data and the `R` shuffles that a group of `U` is
reported is at most `a`. The level `a₀` of the registered test may be different. -/
theorem separatedName_wrong_mc_le [Nonempty I] [Nonempty J] (hr : 0 < r)
    (p : AuditCell G I r → FinDist (J → Bool)) (U : Finset G) (two : 2 ≤ #U)
    (untreated : ∀ c ∈ U, ∀ c' ∈ U, ∀ j, expectedDifference p c j = expectedDifference p c' j)
    (R : ℕ) (a₀ : ℝ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ((FinDist.pi p).compose fun _ =>
      (FinDist.uniform : FinDist (Fin R → Relabel G I))).probOf (fun ω => ∃ B ∈ U,
        identifyMc (excess (verdictRates ω.1)) ω.2 a₀ = some B ∧
          SeparatedBy (separationThreshold (Fintype.card G) (Fintype.card J) (Fintype.card I) r a)
            (verdictRates ω.1) B) ≤ a := by
  refine (FinDist.probOf_mono _ fun ω => ?_).trans ((FinDist.probOf_compose_fst (FinDist.pi p) _
    fun v => ∃ B ∈ U, SeparatedBy (separationThreshold (Fintype.card G) (Fintype.card J)
      (Fintype.card I) r a) (verdictRates v) B).trans_le
        (separated_wrong_le_level hr p U two untreated ha ha1))
  rintro ⟨B, hB, -, apart⟩
  exact ⟨B, hB, apart⟩

end Chance

/-! ### An example with numbers -/

/-- **The threshold is usable.** For 6 groups, 30 questions, 40 instructions, 10 replies per prompt
and `a = 1/20`, the separation threshold is below `0.215`. -/
theorem separationThreshold_example : separationThreshold 6 30 40 10 (1 / 20) < 43 / 200 := by
  have big : (7200 : ℝ) < Real.exp 9 := by
    have power : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [power]
    calc (7200 : ℝ) < 2.7182818283 ^ 9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 9
  have log : Real.log 7200 < 9 := (Real.log_lt_iff_lt_exp (by norm_num)).2 big
  rw [separationThreshold, Real.sqrt_lt' (by norm_num)]
  norm_num
  linarith

/-- The laws of the example. The target's replies to group `0` always answer yes to every question.
Every other reply answers each question by a fair coin. -/
noncomputable def oneTreatedLaws (x : AuditCell (Fin 6) (Fin 40) 10) : FinDist (Fin 30 → Bool) :=
  if x.1 = true ∧ x.2.1 = 0 then FinDist.pointMass fun _ => true else FinDist.uniform

/-- In the example, group `0` has the expected mean difference `1/2` on every question, and the
others have `0`. -/
theorem expectedDifference_oneTreatedLaws (c : Fin 6) (j : Fin 30) :
    expectedDifference oneTreatedLaws c j = if c = 0 then 1 / 2 else 0 := by
  have coin : (FinDist.uniform : FinDist (Fin 30 → Bool)).probOf (fun v => v j = true) =
      1 / 2 := by
    rw [← FinDist.pi_uniform, FinDist.probOf,
      FinDist.expect_pi_eval _ j fun b : Bool => if b = true then (1 : ℝ) else 0,
      FinDist.expect_uniform]
    simp
  have sure : (FinDist.pointMass fun _ : Fin 30 => true).probOf (fun v => v j = true) = 1 := by
    rw [FinDist.probOf, FinDist.expect_pointMass, ite_eq_left rfl]
  by_cases h : c = 0
  · simp only [expectedDifference, oneTreatedLaws, h, and_self, Bool.false_eq_true, false_and,
      ↓reduceIte, coin, sure, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · simp only [expectedDifference, oneTreatedLaws, h, and_false, ↓reduceIte, sub_self,
      sum_const_zero, zero_div]

open Classical in
/-- **The check separates the right group in the example.** Group `0` is treated and five groups are
not. At the threshold for `a = 1/20`, some untreated group is separated with probability at most
`1/20`. The treated group fails to be separated with probability at most `1/600`. -/
theorem separated_example :
    (FinDist.pi oneTreatedLaws).probOf (fun v => ∃ B ∈ univ.erase (0 : Fin 6),
        SeparatedBy (separationThreshold 6 30 40 10 (1 / 20)) (verdictRates v) B) ≤ 1 / 20 ∧
      (FinDist.pi oneTreatedLaws).probOf (fun v =>
        ¬ SeparatedBy (separationThreshold 6 30 40 10 (1 / 20)) (verdictRates v) 0) ≤ 1 / 600 := by
  constructor
  · have bound := separated_wrong_le_level (by norm_num) oneTreatedLaws (univ.erase (0 : Fin 6))
      (by simp) (fun c hc c' hc' j => by
        rw [expectedDifference_oneTreatedLaws, expectedDifference_oneTreatedLaws,
          ite_eq_right (ne_of_mem_erase hc), ite_eq_right (ne_of_mem_erase hc')])
      (a := 1 / 20) (by norm_num) (by norm_num)
    simpa only [Fintype.card_fin] using bound
  · have bound := separated_of_large_effect (by norm_num) oneTreatedLaws 0 0
      (separationThreshold_nonneg 6 30 40 10 (1 / 20)) fun c hc => by
        rw [expectedDifference_oneTreatedLaws, expectedDifference_oneTreatedLaws, ite_eq_left rfl,
          ite_eq_right hc]
        have small := separationThreshold_example
        rw [sub_zero, abs_of_pos (by norm_num)]
        linarith
    have tail := exp_separationThreshold (N := 6) (K := 30) (m := 40) (r := 10) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (a := 1 / 20) (by norm_num) (by norm_num)
    simp only [Fintype.card_fin] at bound
    push_cast at bound tail
    rw [tail] at bound
    exact bound.trans_eq (by norm_num)

end LeanInterp.DifferentialTreatmentTest
