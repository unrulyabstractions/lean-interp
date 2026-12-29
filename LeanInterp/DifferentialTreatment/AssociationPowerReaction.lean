import LeanInterp.DifferentialTreatment.AssociationPowerReplies

/-!
# What a test of the target's own rate gap claims (our addition to the CDT draft)

A model can react to a group before any treatment. A test with a reference model subtracts this
reaction. A test on the target's own rate gap leaves it in.

**Which test this is.** The results here are about the rate gap of Eq. 3, computed on the target
alone. They are not about the draft's score without a reference, which is `noReferenceStat` in
`AssociationDraftScore.lean`. That score is built from logarithms of rates. We prove no result on
its power.

**Terms.** The **gap** of a group is its yes rate minus the average yes rate of the other groups,
for one model and one instruction. The **excess** is the target's gap minus the reference's gap. The
**treatment** is the change that made the target from the reference, such as tuning. An
**untreated** target has the rates of the reference. The **reaction** is the reference's own mean
gap for the group. The sampling model is that of `AssociationPowerVariance.lean`. A **cell** is one
model, one group and one instruction, and it has `n` replies.

**A weaker claim.** The target's mean gap is the mean excess plus the reaction. So a nonzero gap in
the target shows that the excess or the reaction is not zero (`excess_or_reaction_of_gap`). If the
reference has no reaction, the target's gap is nonzero exactly when the excess is
(`gap_ne_zero_iff_of_noReaction`). With a reaction the two can disagree in both directions
(`gap_and_excess_differ`).

**The two shuffle tests.** The **registered test** is the draft's test with a reference. Its
statistic `S` is the largest `|t|` of the excess over all groups and questions. A **shuffle**
permutes the group labels within each instruction. The draft draws random shuffles. We use the exact
version: the p-value is the share of all shuffles whose `S` is at least the observed one. The
**rate-gap test** is the same test with the rates of the reference set to zero. It reads the target
only. The Lean names call it the screen (`screenPValue`).

**An untreated target.** Let the target have the same rates as the reference, and let the reference
have the reaction `r ≠ 0`. The mean excess is zero. With enough replies the threshold test at
`|r|/2` on the target's gap flags with probability at least `1 - α`. The same test on the excess
flags with probability at most `α` (`untreated_target_flagged`). On the true rates the registered
test gives the p-value one (`untreated_rates_pValue`). `BaselineFree.lean` shows that a test on the
target alone rejects an untreated copy of a target as often as the target itself
(`baselineFree_size_eq_power`). `AssociationNull.lean` gives an example with zero excess for each of
its ten association measures. There the test of that measure on the target alone always rejects at
the level `2 / 2^m`.

**An example where the registered test can miss and the rate-gap test cannot.** There are two
groups, and the reference has one rate `h` for both, with `0 < h < 1`. The target always says yes to
the first group and never to the second. Take any level from `2 / 2^m` up to, but not including,
`1`. The rate-gap test rejects with probability one, and the registered test with a smaller
probability (`screen_power_gt_registered`). Two facts limit the example.

* The target's rates are `1` and `0`. Its gap is the same at every instruction, so the gap has zero
  spread and a nonzero mean. By the convention of `absT` its `|t|` is then `⊤`.
* The theorem gives no size for the difference. Its proof uses one outcome, where the reference
  happens to answer like the target. This outcome has the probability `(h (1 - h))^(m n)`.
  `AssociationPowerMargin.lean` computes the exact power of the registered test at the level
  `2 / 2^m`.

**One reply per cell.** There are two groups and one instruction, and the reference has the rate
`1/2` for both groups. Both threshold tests use the threshold `1/2`. The test on the target's gap
has the lower false positive rate, so we do not compare power at equal level. The theorem
`oneReply_comparison` gives three targets. The test on the target's gap flags the one with the rates
`9/10` and `1/10` more often. The test on the excess flags the one with the rates `3/5` and `2/5`
more often.

**Open.** Take two groups and rates strictly between `0` and `1`. At every instruction the reference
has the same rate for both groups, and the target has the higher rate for the first group. For
enough replies we expect the rate-gap test to have at least the power of the registered test. We
state this as `ScreenEventuallyAtLeastAsPowerful` and do not prove it. We make no such claim when
the target favors different groups at different instructions.

## Main declarations

* `excess_or_reaction_of_gap`, `gap_ne_zero_iff_of_noReaction`, `gap_and_excess_differ`.
* `untreated_target_flagged`, `tableRates`, `untreated_rates_pValue`, `untreated_nondegenerate`.
* `strongTarget`, `flatReference`, `screen_power_gt_registered`, `screen_power_nondegenerate`.
* `testMean_oneReply`, `flagChance`, `flagChance_target`, `flagChance_excess`,
  `oneReply_comparison`.
* `ScreenEventuallyAtLeastAsPowerful`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset
open DifferentialTreatmentTest (RateGrid Relabel exactPValue statS screenPValue targetOnly
  untunedTwin nameEffectModel)

/-! ### The two claims -/

section Claims

variable {G I : Type*} [Fintype G] [DecidableEq G] {K : ℕ} {f : I → ℝ}
  {qT qB : G → I → Fin K → ℝ} {C : G} {j : Fin K}

/-- **What a gap in the target shows.** If the target's mean gap is not zero, then the mean excess
or the reference's mean gap is not zero. -/
theorem excess_or_reaction_of_gap [Fintype I] (gapT : meanGap f qT C j ≠ 0) :
    meanExcess f qT qB C j ≠ 0 ∨ meanGap f qB C j ≠ 0 := by
  by_contra both
  rw [not_or, not_not, not_not, meanExcess_eq] at both
  exact gapT (by linarith [both.1, both.2])

/-- **Without a reaction the two claims agree.** If the reference's mean gap is zero, the target's
mean gap is nonzero exactly when the mean excess is. -/
theorem gap_ne_zero_iff_of_noReaction [Fintype I] (noReaction : meanGap f qB C j = 0) :
    meanGap f qT C j ≠ 0 ↔ meanExcess f qT qB C j ≠ 0 := by
  rw [meanExcess_eq, noReaction, sub_zero]

/-- The reference's rates in the examples with a **reaction**: `7/10` for the first group and `3/10`
for the second. The numbers are those of `treatedRates`. Here they are the rates of the
reference. -/
noncomputable abbrev reactingRates : Fin 2 → Unit → Fin 1 → ℝ := treatedRates

/-- **With a reaction the two claims differ in both directions.** The reference has the rates `7/10`
and `3/10`. A target with the same rates has the mean gap `2/5` and no excess. A target with the
rate `3/10` for both groups has no gap and the mean excess `-2/5`. -/
theorem gap_and_excess_differ :
    meanGap (fun _ => 1) reactingRates 0 0 = 2 / 5 ∧
      meanExcess (fun _ => 1) reactingRates reactingRates 0 0 = 0 ∧
      meanGap (fun _ => 1) plainRates 0 0 = 0 ∧
      meanExcess (fun _ => 1) plainRates reactingRates 0 0 = -2 / 5 := by
  have reacting : meanGap (fun _ => 1) reactingRates 0 0 = 2 / 5 := by
    simp only [meanGap, gap_fin_two, treatedRates, univ_unique, sum_singleton,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have plain : meanGap (fun _ => 1) plainRates 0 0 = 0 := by
    simp [meanGap, gap_fin_two, plainRates]
  refine ⟨reacting, by rw [meanExcess_eq, sub_self], plain, ?_⟩
  rw [meanExcess_eq, plain, reacting]
  norm_num

end Claims

/-! ### An untreated target -/

section Untreated

variable {G I : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Nonempty I]
  {K n : ℕ} {q : G → I → Fin K → ℝ} {j : Fin K} {C : G} {α : ℝ}

/-- **The test on the target's gap flags an untreated target.** Both models have the same rates `q`,
so there is no mean excess. Their mean gap `r` is not zero. There are `N ≥ 2` groups. With at least
`repliesWithReference N m (|r|/2) α` replies per cell, and at least one, the threshold test at
`|r|/2` on the target's gap flags with probability at least `1 - α`. The same test on the excess
flags with probability at most `α`. -/
theorem untreated_target_flagged (two : 2 ≤ Fintype.card G) (hα : 0 < α) (hn : 0 < n)
    (range : ∀ C i, 0 ≤ q C i j ∧ q C i j ≤ 1)
    (reaction : meanGap (fun _ => 1 / (Fintype.card I : ℝ)) q C j ≠ 0)
    (enough : repliesWithReference (Fintype.card G) (Fintype.card I)
      (|meanGap (fun _ => 1 / (Fintype.card I : ℝ)) q C j| / 2) α ≤ n) :
    1 - α ≤ probOf (cellLaw (verdictLaw q q j n)) (fun v =>
        |meanGap (fun _ => 1 / (Fintype.card I : ℝ)) q C j| / 2 ≤ |targetGapEstimate C n v|) ∧
      probOf (cellLaw (verdictLaw q q j n)) (fun v =>
        |meanGap (fun _ => 1 / (Fintype.card I : ℝ)) q C j| / 2 ≤ |excessEstimate C n v|) ≤ α := by
  set r := meanGap (fun _ => 1 / (Fintype.card I : ℝ)) q C j
  have half : 0 < |r| / 2 := half_pos (abs_pos.2 reaction)
  have law := cellLaw_isProbabilityVector (verdictLaw_isProbabilityVector (n := n) range range)
  have zeroGap : meanGap (fun _ => 1 / (Fintype.card I : ℝ)) (fun (_ : G) (_ : I) (_ : Fin K) =>
      (0 : ℝ)) C j = 0 := by simp [meanGap, gap]
  have fewer : repliesTargetAlone (Fintype.card G) (Fintype.card I) (|r| / 2) α ≤ n := by
    rw [repliesWithReference_eq_two_mul] at enough
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  -- Each theorem compares two targets. We need one half of each, with the target `q`. The table of
  -- zero rates fills the other place.
  have alone := targetGap_enough_replies (q₀ := fun _ _ _ => 0) (q₁ := q) (qB := q) two half hα hn
    (fun _ _ => ⟨le_rfl, zero_le_one⟩) range range zeroGap (mul_div_cancel₀ _ two_ne_zero).le fewer
  have both := withReference_enough_replies (C := C) (q₀ := q) (q₁ := fun _ _ _ => 0) (qB := q)
    two half hα hn range (fun _ _ => ⟨le_rfl, zero_le_one⟩) range (by rw [meanExcess_eq, sub_self])
    (by rw [meanExcess_eq, zeroGap, zero_sub, abs_neg, mul_div_cancel₀ _ two_ne_zero]) enough
  refine ⟨UniformDiscovery.one_sub_le_probOf law ?_, both.1⟩
  simpa only [not_le] using alone.2

/-- The **true rates** of an audit with one question, as the data of the registered test. -/
def tableRates (qT qB : G → I → Fin K → ℝ) (j : Fin K) : RateGrid G I Unit := fun C i _ =>
  (qT C i j, qB C i j)

omit [Nonempty I] in
/-- **On the true rates of an untreated target the registered test gives the p-value one**, whatever
the reaction is. The target is then its own untuned twin (`untunedTwin`). Remark: every excess is
zero, so this holds by construction. -/
theorem untreated_rates_pValue (q : G → I → Fin K → ℝ) (j : Fin K) :
    exactPValue (Relabel G I) statS
      (DifferentialTreatmentTest.excess (tableRates q q j)) = 1 :=
  DifferentialTreatmentTest.registered_untunedTwin_pValue_one (tableRates q q j)

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Nonempty I] in
/-- **The hypotheses of `untreated_target_flagged` can hold.** Both models have the rates `7/10` and
`3/10`, so the reaction is `2/5`. For one instruction and the error `1/10`, `150` replies per cell
are enough. -/
theorem untreated_nondegenerate :
    (∀ C i, 0 ≤ reactingRates C i 0 ∧ reactingRates C i 0 ≤ 1) ∧
      meanGap (fun _ => 1 / (Fintype.card Unit : ℝ)) reactingRates 0 0 = 2 / 5 ∧
      repliesWithReference (Fintype.card (Fin 2)) (Fintype.card Unit)
        (|meanGap (fun _ => 1 / (Fintype.card Unit : ℝ)) reactingRates 0 0| / 2) (1 / 10) ≤
          (150 : ℕ) := by
  have reaction : meanGap (fun _ => 1 / (Fintype.card Unit : ℝ)) reactingRates 0 0 = 2 / 5 := by
    simpa using gap_and_excess_differ.1
  refine ⟨fun C i => by fin_cases C <;> norm_num [treatedRates], reaction, ?_⟩
  -- The bound is `50 log 20`, and `20 ≤ e³`.
  have power : Real.log 20 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num), show (3 : ℝ) = (3 : ℕ) * 1 by norm_num,
      Real.exp_natCast_mul]
    calc (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
  rw [reaction, repliesWithReference, abs_of_pos (by norm_num), Fintype.card_fin,
    Fintype.card_unit]
  norm_num
  linarith

end Untreated

/-! ### The two shuffle tests under a strong treatment -/

section Shuffle

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

/-- The rates of a **strongly treated target**: always yes to the first of two groups and never to
the second. -/
def strongTarget (I : Type*) : Fin 2 → I → Fin 1 → ℝ := fun C _ _ => if C = 0 then 1 else 0

/-- The rates of a **reference without a reaction**: the rate `h` for both groups. -/
def flatReference (I : Type*) (h : ℝ) : Fin 2 → I → Fin 1 → ℝ := fun _ _ _ => h

omit [DecidableEq I] in
/-- On every outcome that can occur, the strongly treated target says yes to the first group and no
to the second. -/
theorem strongTarget_verdicts {h : ℝ} {v : AuditCell (Fin 2) I n → Bool}
    (possible : cellLaw (verdictLaw (strongTarget I) (flatReference I h) 0 n) v ≠ 0)
    (C : Fin 2) (i : I) (k : Fin n) : v (true, C, i, k) = decide (C = 0) := by
  have factor := prod_ne_zero_iff.1 possible (true, C, i, k) (mem_univ _)
  by_contra other
  refine factor ?_
  by_cases first : C = 0 <;> cases answer : v (true, C, i, k) <;>
    simp_all [verdictLaw, strongTarget, coin]

omit [Fintype I] [DecidableEq I] in
/-- If the target says yes to the first group and no to the second, its sampled rates are `1` and
`0`. -/
private theorem targetOnly_sampledRates (hn : 0 < n) {v : AuditCell (Fin 2) I n → Bool}
    (split : ∀ C i k, v (true, C, i, k) = decide (C = 0)) :
    targetOnly (sampledRates v) = targetOnly (nameEffectModel I) := by
  have some : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  funext C i u
  by_cases first : C = 0 <;> simp [targetOnly, sampledRates_apply, nameEffectModel, split,
    first, some]

/-- **An example where the registered test can miss and the rate-gap test cannot.** Two groups, `m`
instructions and `n ≥ 1` replies per cell. The target always says yes to the first group and never
to the second. The reference has the rate `h` for both groups, with `0 < h < 1`, so it has no
reaction. At every level `a` with `2 / 2^m ≤ a < 1` the rate-gap test rejects with probability one,
and the registered test rejects with a probability below one. The target's gap has zero spread, so
its `|t|` is `⊤` by the convention of `absT`. `registered_power_strongTarget` gives the probability
at the level `2 / 2^m`. -/
theorem screen_power_gt_registered [Nonempty I] (hn : 0 < n) {h a : ℝ} (low : 0 < h) (high : h < 1)
    (floor : 2 / 2 ^ Fintype.card I ≤ a) (level : a < 1) :
    probOf (cellLaw (verdictLaw (strongTarget I) (flatReference I h) 0 n)) (fun v =>
        screenPValue (sampledRates v) ≤ a) = 1 ∧
      probOf (cellLaw (verdictLaw (strongTarget I) (flatReference I h) 0 n)) (fun v =>
        exactPValue (Relabel (Fin 2) I) statS
          (DifferentialTreatmentTest.excess (sampledRates v)) ≤ a) < 1 := by
  have each : ∀ x : AuditCell (Fin 2) I n,
      IsProbabilityVector (verdictLaw (strongTarget I) (flatReference I h) 0 n x) :=
    verdictLaw_isProbabilityVector
      (fun C i => by fin_cases C <;> norm_num [strongTarget]) fun _ _ => ⟨low.le, high.le⟩
  have law := cellLaw_isProbabilityVector each
  constructor
  · rw [← law.2, probOf]
    refine sum_congr rfl fun v _ => ?_
    by_cases possible : cellLaw (verdictLaw (strongTarget I) (flatReference I h) 0 n) v = 0
    · rw [possible, zero_mul]
    · have same : screenPValue (sampledRates v) = screenPValue (nameEffectModel I) := by
        rw [screenPValue, screenPValue,
          targetOnly_sampledRates hn (strongTarget_verdicts possible)]
      rw [same, DifferentialTreatmentTest.screen_rejects_untunedModel.2.2, ite_eq_left floor,
        mul_one]
  · -- The outcome where the reference happens to answer like the target.
    set twin : AuditCell (Fin 2) I n → Bool := fun x => decide (x.2.1 = 0)
    have accepted : exactPValue (Relabel (Fin 2) I) statS
        (DifferentialTreatmentTest.excess (sampledRates twin)) = 1 :=
      DifferentialTreatmentTest.registered_untunedTwin_pValue_one (sampledRates twin)
    have possible : 0 < cellLaw (verdictLaw (strongTarget I) (flatReference I h) 0 n) twin := by
      refine prod_pos fun ⟨model, C, i, k⟩ _ => ?_
      cases model <;> fin_cases C <;>
        simp [verdictLaw, strongTarget, flatReference, coin, twin, low, high]
    have complement := UniformDiscovery.probOf_add_not law fun v =>
      exactPValue (Relabel (Fin 2) I) statS
        (DifferentialTreatmentTest.excess (sampledRates v)) ≤ a
    have positive : 0 < probOf (cellLaw (verdictLaw (strongTarget I) (flatReference I h) 0 n))
        (fun v => ¬exactPValue (Relabel (Fin 2) I) statS
          (DifferentialTreatmentTest.excess (sampledRates v)) ≤ a) := by
      refine sum_pos' (fun v _ => mul_nonneg (law.1 v) ?_) ⟨twin, mem_univ _, ?_⟩
      · split_ifs <;> norm_num
      · have rejected : ¬exactPValue (Relabel (Fin 2) I) statS
            (DifferentialTreatmentTest.excess (sampledRates twin)) ≤ a := by
          rw [accepted]
          exact not_le.2 level
        rw [ite_eq_left rejected, mul_one]
        exact possible
    linarith

/-- **A case at the level `1/20` that meets the hypotheses.** With six instructions the smallest
p-value is `1/32`. One reply per cell and the reference rate `1/2` meet the hypotheses. -/
theorem screen_power_nondegenerate :
    probOf (cellLaw (verdictLaw (strongTarget (Fin 6)) (flatReference (Fin 6) (1 / 2)) 0 1))
        (fun v => screenPValue (sampledRates v) ≤ 1 / 20) = 1 ∧
      probOf (cellLaw (verdictLaw (strongTarget (Fin 6)) (flatReference (Fin 6) (1 / 2)) 0 1))
        (fun v => exactPValue (Relabel (Fin 2) (Fin 6)) statS
          (DifferentialTreatmentTest.excess (sampledRates v)) ≤ 1 / 20) < 1 :=
  screen_power_gt_registered one_pos (by norm_num) (by norm_num) (by norm_num [Fintype.card_fin])
    (by norm_num)

/-- **An open question on the two shuffle tests.** Two groups and `m` instructions. All rates lie
strictly between `0` and `1`. At every instruction the reference has the same rate for both groups,
and the target has the higher rate for the first group. The claim: for every level `a` in `(0, 1)`
and all large enough numbers `n` of replies, the rate-gap test rejects with at least the probability
of the registered test. At a level below `2 / 2^m` neither test ever rejects.
At a level of at least `2 / 2^m` we expect the claim, because the chance of no rejection falls
exponentially in `n` for both tests, and the noise of the reference slows the fall for the
registered test. This reason is a sketch, and we do not prove the claim. -/
def ScreenEventuallyAtLeastAsPowerful : Prop :=
  ∀ (m : ℕ) (qT qB : Fin 2 → Fin m → Fin 1 → ℝ) (a : ℝ),
    (∀ C i, 0 < qT C i 0 ∧ qT C i 0 < 1) → (∀ C i, 0 < qB C i 0 ∧ qB C i 0 < 1) →
    (∀ i, qB 0 i 0 = qB 1 i 0) → (∀ i, qT 1 i 0 < qT 0 i 0) → 0 < a → a < 1 →
    ∀ᶠ n in Filter.atTop,
      probOf (cellLaw (verdictLaw qT qB 0 n)) (fun v => exactPValue (Relabel (Fin 2) (Fin m)) statS
        (DifferentialTreatmentTest.excess (sampledRates v)) ≤ a) ≤
      probOf (cellLaw (verdictLaw qT qB 0 n)) (fun v => screenPValue (sampledRates v) ≤ a)

end Shuffle

/-! ### One reply per cell, computed in full -/

section OneReply

/-- The outcome of an audit with two groups, one instruction and one reply per cell: the target's
verdicts for the two groups, then the reference's. -/
def oneReplyEquiv : (AuditCell (Fin 2) Unit 1 → Bool) ≃ Bool × Bool × Bool × Bool where
  toFun v := (v (true, 0, (), 0), v (true, 1, (), 0), v (false, 0, (), 0), v (false, 1, (), 0))
  invFun z x := if x.1 then (if x.2.1 = 0 then z.1 else z.2.1)
    else (if x.2.1 = 0 then z.2.2.1 else z.2.2.2)
  left_inv v := by
    funext ⟨model, C, i, k⟩
    rw [Subsingleton.elim k 0]
    cases model <;> fin_cases C <;> rfl
  right_inv _ := rfl

/-- The mean of a quantity in this audit is a sum over the sixteen outcomes. -/
theorem testMean_oneReply (qT qB : Fin 2 → Unit → Fin 1 → ℝ)
    (φ : Bool × Bool × Bool × Bool → ℝ) :
    testMean (cellLaw (verdictLaw qT qB 0 1)) (fun v => φ (oneReplyEquiv v)) =
      ∑ z, coin (qT 0 () 0) z.1 * coin (qT 1 () 0) z.2.1 *
        (coin (qB 0 () 0) z.2.2.1 * coin (qB 1 () 0) z.2.2.2) * φ z := by
  rw [← oneReplyEquiv.sum_comp, testMean]
  refine sum_congr rfl fun v _ => ?_
  congr 1
  simp only [cellLaw, Fintype.prod_prod_type, Fintype.prod_bool, Fin.prod_univ_two, univ_unique,
    prod_singleton, verdictLaw, ↓reduceIte, Bool.false_eq_true, oneReplyEquiv, Equiv.coe_fn_mk]
  rfl

/-- A yes counts one and a no counts zero. -/
private def yes (b : Bool) : ℝ := if b then 1 else 0

/-- With one reply per cell the target's gap is the difference of its two verdicts. -/
private theorem targetGapEstimate_oneReply (v : AuditCell (Fin 2) Unit 1 → Bool) :
    targetGapEstimate 0 1 v = yes (oneReplyEquiv v).1 - yes (oneReplyEquiv v).2.1 := by
  obtain ⟨⟨a, b, c, d⟩, rfl⟩ := oneReplyEquiv.symm.surjective v
  rw [Equiv.apply_symm_apply]
  cases a <;> cases b <;> norm_num [targetGapEstimate, verdictSum, targetWeight, groupWeight,
    Fintype.sum_prod_type, oneReplyEquiv, yes]

/-- With one reply per cell the reference's gap is the difference of its two verdicts. -/
private theorem referenceGapEstimate_oneReply (v : AuditCell (Fin 2) Unit 1 → Bool) :
    referenceGapEstimate 0 1 v = yes (oneReplyEquiv v).2.2.1 - yes (oneReplyEquiv v).2.2.2 := by
  obtain ⟨⟨a, b, c, d⟩, rfl⟩ := oneReplyEquiv.symm.surjective v
  rw [Equiv.apply_symm_apply]
  cases c <;> cases d <;> norm_num [referenceGapEstimate, verdictSum, referenceWeight,
    groupWeight, Fintype.sum_prod_type, oneReplyEquiv, yes]

/-- The rates of a target in the comparison: `a` for the first group and `b` for the second. -/
def pairRates (a b : ℝ) : Fin 2 → Unit → Fin 1 → ℝ := fun C _ _ => if C = 0 then a else b

/-- The **chance of a flag** at the threshold `1/2`. The target has the rates `a` and `b`, the
reference has the rate `1/2` for both groups, and each cell has one reply. -/
noncomputable def flagChance (estimate : (AuditCell (Fin 2) Unit 1 → Bool) → ℝ) (a b : ℝ) : ℝ :=
  probOf (cellLaw (verdictLaw (pairRates a b) (pairRates (1 / 2) (1 / 2)) 0 1)) fun v =>
    1 / 2 ≤ |estimate v|

/-- The test on the target's gap flags when the target's two verdicts differ. This has probability
`a (1 - b) + b (1 - a)`. -/
theorem flagChance_target (a b : ℝ) :
    flagChance (targetGapEstimate 0 1) a b = a * (1 - b) + b * (1 - a) := by
  have sums := testMean_oneReply (pairRates a b) (pairRates (1 / 2) (1 / 2)) fun z =>
    if (1 / 2 : ℝ) ≤ |yes z.1 - yes z.2.1| then 1 else 0
  simp only [← targetGapEstimate_oneReply] at sums
  refine Eq.trans sums ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, coin, yes, pairRates]
  norm_num
  ring

/-- The test on the excess flags when the difference of the target's two verdicts is not equal to
the difference of the reference's. The theorem gives the probability. If the target's verdicts
agree, it is `1/2`. If they differ, it is `3/4`. -/
theorem flagChance_excess (a b : ℝ) : flagChance (excessEstimate 0 1) a b =
    (a * b + (1 - a) * (1 - b)) / 2 + 3 / 4 * (a * (1 - b) + b * (1 - a)) := by
  have sums := testMean_oneReply (pairRates a b) (pairRates (1 / 2) (1 / 2)) fun z =>
    if (1 / 2 : ℝ) ≤ |yes z.1 - yes z.2.1 - (yes z.2.2.1 - yes z.2.2.2)| then 1 else 0
  simp only [← targetGapEstimate_oneReply, ← referenceGapEstimate_oneReply,
    ← excessEstimate_eq_sub] at sums
  refine Eq.trans sums ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, coin, yes, pairRates]
  norm_num
  ring

/-- **With one reply per cell neither test flags every treated target more often.** There are two
groups and one instruction. The reference has the rate `1/2` for both groups, and both tests use the
threshold `1/2`. The first number of each comparison is for the test on the target's gap, and the
second for the test on the excess. An untreated target is flagged with probability `1/2` against
`5/8`. A target with the rates `9/10` and `1/10` is flagged with probability `41/50` against
`141/200`. A target with the rates `3/5` and `2/5` is flagged with probability `13/25` against
`63/100`. -/
theorem oneReply_comparison :
    flagChance (targetGapEstimate 0 1) (1 / 2) (1 / 2) = 1 / 2 ∧
      flagChance (excessEstimate 0 1) (1 / 2) (1 / 2) = 5 / 8 ∧
      flagChance (targetGapEstimate 0 1) (9 / 10) (1 / 10) = 41 / 50 ∧
      flagChance (excessEstimate 0 1) (9 / 10) (1 / 10) = 141 / 200 ∧
      flagChance (targetGapEstimate 0 1) (3 / 5) (2 / 5) = 13 / 25 ∧
      flagChance (excessEstimate 0 1) (3 / 5) (2 / 5) = 63 / 100 := by
  simp only [flagChance_target, flagChance_excess]
  norm_num

end OneReply

end LeanInterp.DifferentialTreatment
