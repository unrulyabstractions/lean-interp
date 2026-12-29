import LeanInterp.DifferentialTreatmentTest.PipelineReference
import LeanInterp.DifferentialTreatmentTest.PipelineSharedReaction

/-!
# Three groups: one model compared with itself can break the test

The reference is meant to cancel what the target did before the tuning. Take the extreme case: the
target **is** the reference, asked independently. Nothing was tuned. With two groups the audit keeps
its level, whatever the model does (`Pipeline.null_of_sameModel`). With three or more groups it can
fail. This file proves the failure.

**The model** (`noisyGroupModel`). A reply answers `K` yes/no questions at once. To one group `g₀`
the model answers every question with a fair coin. To every other group it always answers no. So it
reacts to the cue, and its replies to `g₀` are noisier.

**Why the test fails.** The two copies answer `g₀` with different coins. By chance, on some question
the target says yes and the reference says no at every instruction, or the reverse. We call this a
**streak**. The other groups show no difference at all, because their replies are all no. A shuffle
exchanges the cells of `g₀` with cells of the quiet groups, and this breaks the streak. The shuffles
treat all groups as equally noisy, and they are not.

* **On a streak the p-value is small** (`exactPValue_streak_le`). With `N ≥ 3` groups and `m`
  instructions, the exact p-value is at most `N (1 - 1/N)^m`. A shuffle can reach the observed
  statistic only if some group never receives a cell of `g₀`.
* **Streaks are likely when there are many questions** (`noisyGroup_rejects`). The audit rejects at
  the level `N (1 - 1/N)^m` with probability at least `1 - (1 - 2/4^m)^K`.
* **In numbers** (`noisyGroup_above_level`). Three groups, `4` instructions and `200` questions. At
  the level `16/27`, about `0.59`, the audit rejects with probability above `3/4`.
* **At every level** (`noisyGroup_every_level`). For every level `a > 0` there are numbers of
  instructions and questions for which the audit rejects with probability above `4/5`. This covers
  the Monte Carlo test with `R` shuffles, as soon as it can reject at all, `a ≥ 1/(R + 1)`.

The judge is blind, the questions are frozen, the prompts are matched and the seeds treat the two
models alike. The construction needs many questions: small levels need about `4^m` of them.
`STATUS.md` reports two computations outside Lean. An exact one has a single question, and there the
excess over the level is smaller and grows with the number of samples. A simulation has five groups
and the level `0.05`.

**A test that keeps its level.** `PipelineModelExchange.lean` exchanges the two models where this
test shuffles the groups. That test is valid here for any number of groups.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset DifferentialTreatment

/-! ### The excess when only one group shows a difference -/

section Streak

variable {G I J : Type*} [Fintype G] [DecidableEq G]

/-- What a difference of group `g₀` contributes to the excess of group `c`: the full amount to `g₀`,
and the share `-1/(N - 1)` to each other group. -/
noncomputable def leakShare (g₀ c : G) : ℝ :=
  if c = g₀ then 1 else -1 / ((Fintype.card G : ℝ) - 1)

/-- With at least three groups, the share of every other group is smaller than one in size. -/
theorem abs_leakShare_lt_one (three : 3 ≤ Fintype.card G) {g₀ c : G} (other : c ≠ g₀) :
    |leakShare g₀ c| < 1 := by
  have large : (3 : ℝ) ≤ Fintype.card G := by exact_mod_cast three
  rw [leakShare, ite_eq_right other, abs_div, abs_neg, abs_one, abs_of_pos (by linarith),
    div_lt_one (by linarith)]
  linarith

/-- The excess when only group `g₀` shows a difference `δ i j` between the two models. -/
noncomputable def soloExcess (g₀ : G) (δ : I → J → ℝ) : ExcessGrid G I J :=
  fun c i j => δ i j * leakShare g₀ c

/-- If the two models have equal rates in every other group, the excess is the solo excess. -/
theorem excess_eq_soloExcess (g₀ : G) (δ : I → J → ℝ) (x : RateGrid G I J)
    (solo : ∀ c i j, (x c i j).1 - (x c i j).2 = if c = g₀ then δ i j else 0) :
    excess x = soloExcess g₀ δ := by
  funext c i j
  rw [excess_eq_gap_sub]
  simp only [solo, gap_single, soloExcess, leakShare]
  split_ifs <;> ring

variable [Fintype I] [Fintype J]

/-- **A shuffle that reaches `∞` starves some group.** Let every difference be `-1`, `0` or `1`, and
let there be at least three groups. If the shuffled statistic is infinite, some group never receives
a cell of `g₀`. -/
theorem starved_of_statS_eq_top [Nonempty I] (three : 3 ≤ Fintype.card G) (g₀ : G)
    {δ : I → J → ℝ} (unit : ∀ i j, δ i j ≠ 0 → |δ i j| = 1) {π : Relabel G I}
    (top : statS (π • soloExcess g₀ δ) = ⊤) : ∃ c, ∀ i, π i g₀ ≠ c := by
  rw [statS, maxOver, Finset.sup_eq_top_iff] at top
  obtain ⟨⟨c, j⟩, -, top⟩ := top
  obtain ⟨flat, mean⟩ := (absT_eq_top_iff _).1 top
  have constant := eq_of_colSD_eq_zero flat
  simp only [Arr.smul_apply, soloExcess] at constant mean
  -- The shuffled column of `(c, j)` is constant and not zero.
  have nonzero : ∀ i, δ i j * leakShare g₀ ((π i)⁻¹ c) ≠ 0 := by
    intro i zero
    refine mean ?_
    simp only [colMean, fun i' => (constant i' i).trans zero, sum_const_zero, zero_div]
  have size : ∀ i, |δ i j * leakShare g₀ ((π i)⁻¹ c)| = |leakShare g₀ ((π i)⁻¹ c)| := fun i => by
    rw [abs_mul, unit i j (left_ne_zero_of_mul (nonzero i)), one_mul]
  have equal : ∀ i i', |leakShare g₀ ((π i)⁻¹ c)| = |leakShare g₀ ((π i')⁻¹ c)| := fun i i' => by
    rw [← size, ← size, constant i i']
  by_cases fed : ∃ i, π i g₀ = c
  · -- Then `c` receives `g₀` everywhere, and any other group never does.
    obtain ⟨i, hi⟩ := fed
    have full : |leakShare g₀ ((π i)⁻¹ c)| = 1 := by
      rw [Equiv.Perm.inv_eq_iff_eq.2 hi.symm, leakShare, ite_eq_left rfl, abs_one]
    have everywhere : ∀ i', π i' g₀ = c := fun i' => by
      by_contra misses
      have other : (π i')⁻¹ c ≠ g₀ := fun h => misses (Equiv.Perm.inv_eq_iff_eq.1 h).symm
      exact absurd ((equal i' i).trans full) (abs_leakShare_lt_one three other).ne
    obtain ⟨c', hc'⟩ := Fintype.exists_ne_of_one_lt_card (by omega) c
    exact ⟨c', fun i' h => hc' (h.symm.trans (everywhere i'))⟩
  · exact ⟨c, not_exists.1 fed⟩

omit [Fintype I] [Fintype J] in
/-- One group in `N` receives `g₀`: the permutations that send `g₀` to `c` are the share `1/N`. -/
theorem card_perm_apply_ne (g₀ c : G) :
    (#{σ : Equiv.Perm G | σ g₀ ≠ c} : ℝ) =
      Fintype.card (Equiv.Perm G) * (1 - 1 / Fintype.card G) := by
  have : Nonempty G := ⟨g₀⟩
  have same : ∀ c', #{σ : Equiv.Perm G | σ g₀ = c'} = #{σ : Equiv.Perm G | σ g₀ = c} := fun c' =>
    card_equiv (Equiv.mulLeft (Equiv.swap c' c)) fun σ => by
      simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulLeft, Equiv.Perm.mul_apply]
      constructor
      · intro h
        rw [h, Equiv.swap_apply_left]
      · intro h
        have back := congrArg (Equiv.swap c' c) h
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at back
  have total := card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm G => σ g₀)
    (s := univ) (t := univ) fun _ _ => mem_univ _
  simp only [same, sum_const, card_univ, smul_eq_mul] at total
  have split := card_filter_add_card_filter_not (s := (univ : Finset (Equiv.Perm G)))
    fun σ => σ g₀ = c
  rw [card_univ] at split
  have hN : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have total' : (Fintype.card (Equiv.Perm G) : ℝ) =
      Fintype.card G * #{σ : Equiv.Perm G | σ g₀ = c} := by exact_mod_cast total
  have split' : (#{σ : Equiv.Perm G | σ g₀ = c} : ℝ) + #{σ : Equiv.Perm G | ¬ σ g₀ = c} =
      Fintype.card (Equiv.Perm G) := by exact_mod_cast split
  rw [mul_sub, mul_one, mul_one_div, total', mul_div_cancel_left₀ _ hN, ← total']
  exact eq_sub_of_add_eq' split'

/-- **On a streak the exact p-value is small.** Let there be `N ≥ 3` groups and `m` instructions.
Suppose only group `g₀` shows a difference, each difference is `-1`, `0` or `1`, and on some
question the difference is the same nonzero value at every instruction. Then the exact p-value is at
most `N (1 - 1/N)^m`. -/
theorem exactPValue_streak_le [DecidableEq I] [Nonempty I] (three : 3 ≤ Fintype.card G) (g₀ : G)
    {δ : I → J → ℝ} (unit : ∀ i j, δ i j ≠ 0 → |δ i j| = 1)
    (streak : ∃ j v, v ≠ 0 ∧ ∀ i, δ i j = v) :
    exactPValue (Relabel G I) statS (soloExcess g₀ δ) ≤
      Fintype.card G * (1 - 1 / Fintype.card G) ^ Fintype.card I := by
  classical
  have observed : statS (soloExcess g₀ δ) = ⊤ := by
    obtain ⟨j, v, nonzero, constant⟩ := streak
    refine top_le_iff.1 (le_trans (le_of_eq ?_)
      (le_sup (f := fun h => pairT h (soloExcess g₀ δ)) (mem_univ (g₀, j))))
    simp only [pairT, soloExcess, leakShare, constant, ↓reduceIte, mul_one]
    exact (absT_const_of_ne nonzero).symm
  have reach : (univ.filter fun π : Relabel G I =>
      statS (soloExcess g₀ δ) ≤ statS (π • soloExcess g₀ δ)) ⊆
        univ.biUnion fun c => {π : Relabel G I | ∀ i, π i g₀ ≠ c} := fun π hπ => by
    rw [mem_filter, observed, top_le_iff] at hπ
    obtain ⟨c, starved⟩ := starved_of_statS_eq_top three g₀ unit hπ.2
    exact mem_biUnion.2 ⟨c, mem_univ c, mem_filter.2 ⟨mem_univ π, starved⟩⟩
  have starvers : ∀ c, (#{π : Relabel G I | ∀ i, π i g₀ ≠ c} : ℝ) =
      Fintype.card (Relabel G I) * (1 - 1 / Fintype.card G) ^ Fintype.card I := fun c => by
    have product : ({π : Relabel G I | ∀ i, π i g₀ ≠ c} : Finset (Relabel G I)) =
        Fintype.piFinset fun _ => {σ : Equiv.Perm G | σ g₀ ≠ c} := by
      ext π
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    rw [product, Fintype.card_piFinset, prod_const, card_univ, Nat.cast_pow, card_perm_apply_ne,
      mul_pow, Fintype.card_fun, Nat.cast_pow]
  have count : (#{π : Relabel G I | statS (soloExcess g₀ δ) ≤ statS (π • soloExcess g₀ δ)} : ℝ) ≤
      ∑ c : G, (#{π : Relabel G I | ∀ i, π i g₀ ≠ c} : ℝ) := by
    exact_mod_cast (card_le_card reach).trans card_biUnion_le
  have shuffles : (0 : ℝ) < Fintype.card (Relabel G I) := by exact_mod_cast Fintype.card_pos
  rw [exactPValue, div_le_iff₀ shuffles]
  refine count.trans_eq ?_
  simp only [starvers, sum_const, card_univ, nsmul_eq_mul]
  ring

end Streak

/-! ### How likely a streak is -/

section Chance

variable {I J : Type*}

/-- The answers of the two copies to one group, at every instruction: one pair of replies, each with
a yes or no for every question. -/
abbrev AnswerRow (I J : Type*) := I → Fin 1 → (J → Bool) × (J → Bool)

/-- **A streak** on question `j`: at every instruction the target says `b` and the reference says
the opposite, with the same `b` throughout. -/
def HasStreak (row : AnswerRow I J) (j : J) : Prop :=
  ∃ b, ∀ i, (row i 0).1 j = b ∧ (row i 0).2 j = !b

/-- We may always ask whether a row has a streak on some question. -/
noncomputable instance (row : AnswerRow I J) : Decidable (∃ j, HasStreak row j) :=
  Classical.propDecidable _

/-- We may always ask whether a row has no streak at all. -/
noncomputable instance (row : AnswerRow I J) : Decidable (∀ j, ¬ HasStreak row j) :=
  Classical.propDecidable _

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- **The chance of no streak.** Let every answer be a fair coin. With `m ≥ 1` instructions and `K`
questions, no question has a streak with probability `(1 - 2/4^m)^K`. -/
theorem probOf_no_streak [Nonempty I] :
    (FinDist.uniform : FinDist (AnswerRow I J)).probOf (fun row => ∀ j, ¬ HasStreak row j) =
      (1 - 2 / 4 ^ Fintype.card I) ^ Fintype.card J := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty I›
  -- Read the row question by question: a profile lists the two answers at every instruction.
  let byQuestion : AnswerRow I J ≃ (J → I → Bool × Bool) :=
    { toFun := fun row j i => ((row i 0).1 j, (row i 0).2 j)
      invFun := fun f i _ => (fun j => (f j i).1, fun j => (f j i).2)
      left_inv := fun row => funext fun i => funext fun s => by rw [Subsingleton.elim s 0]
      right_inv := fun _ => rfl }
  let streaks : Finset (I → Bool × Bool) := univ.image fun b _ => (b, !b)
  have two : #streaks = 2 := by
    rw [card_image_of_injective _ fun b b' h => congrArg Prod.fst (congrFun h i₀), card_univ,
      Fintype.card_bool]
  have profiles : Fintype.card (I → Bool × Bool) = 4 ^ Fintype.card I := by simp
  have count : #{row : AnswerRow I J | ∀ j, ¬ HasStreak row j} =
      (4 ^ Fintype.card I - 2) ^ Fintype.card J := by
    have rows : #{row : AnswerRow I J | ∀ j, ¬ HasStreak row j} =
        #(Fintype.piFinset fun _ : J => streaksᶜ) :=
      card_equiv byQuestion fun row => by
        rw [Fintype.mem_piFinset, mem_filter]
        simp only [mem_univ, true_and, mem_compl, streaks, mem_image, HasStreak, not_exists,
          byQuestion, Equiv.coe_fn_mk, funext_iff, Prod.ext_iff]
        exact forall₂_congr fun j b => not_congr
          (forall_congr' fun i => and_congr eq_comm eq_comm)
    rw [rows, Fintype.card_piFinset, prod_const, card_compl, two, profiles, card_univ]
  have total : Fintype.card (AnswerRow I J) = (4 ^ Fintype.card I) ^ Fintype.card J := by
    rw [Fintype.card_congr byQuestion, Fintype.card_fun, profiles]
  have pos : (0 : ℝ) < 4 ^ Fintype.card I := by positivity
  have enough : 2 ≤ 4 ^ Fintype.card I :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Fintype.card_pos (α := I)))
  rw [FinDist.probOf, FinDist.expect_uniform, ← natCast_card_filter, count, total]
  push_cast [enough]
  rw [← div_pow, sub_div, div_self pos.ne']

/-- With probability at least `1 - (1 - 2/4^m)^K`, some question has a streak. -/
theorem probOf_streak_ge [Nonempty I] :
    1 - (1 - 2 / 4 ^ Fintype.card I) ^ Fintype.card J ≤
      (FinDist.uniform : FinDist (AnswerRow I J)).probOf fun row => ∃ j, HasStreak row j := by
  rw [← probOf_no_streak, sub_le_iff_le_add, FinDist.probOf, FinDist.probOf, ← FinDist.expect_add]
  refine ((FinDist.uniform : FinDist (AnswerRow I J)).expect_const 1).symm.trans_le
    (FinDist.expect_mono _ fun row => ?_)
  by_cases streak : ∃ j, HasStreak row j
  · rw [ite_eq_left streak]
    linarith [FinDist.indicator_nonneg (∀ j, ¬ HasStreak row j)]
  · rw [ite_eq_right streak, ite_eq_left (not_exists.1 streak), zero_add]

end Chance

/-! ### The audit -/

section Audit

variable {G I J : Type*} [DecidableEq G] [Fintype J] [DecidableEq J]

/-- **The model that is noisier for one group.** A reply answers all questions at once. Group `g₀`
gets a fair coin on every question, and every other group gets no on every question. -/
noncomputable def noisyGroupModel (I J : Type*) [Fintype J] [DecidableEq J] (g₀ : G)
    (x : I × G) : FinDist (J → Bool) :=
  if x.2 = g₀ then FinDist.uniform else FinDist.pointMass fun _ => false

/-- An audit with fixed groups and frozen questions. A reply answers every question, and the judge
reads the answer to the question it is asked. -/
def answerPipeline (G I J : Type*) :
    Pipeline G I J 1 G Unit Unit (I × G) (J → Bool) J Unit where
  elicitor _ := id
  prompter _ _ := pairDesign I G
  conjecturer _ _ _ j := j
  judge _ j y _ := y j

variable [Fintype G] [Fintype I] [DecidableEq I]

/-- **The law of the audit**: target and reference are the same model, `noisyGroupModel`. -/
noncomputable def noisyGroupLaw (I J : Type*) [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (g₀ : G) : AuditLaw G I J 1 Unit Unit (I × G) (J → Bool) Unit where
  setup := FinDist.uniform
  replies := independentReplies (noisyGroupModel I J g₀) (noisyGroupModel I J g₀) 1
  seeds := FinDist.uniform

/-- The answers to group `g₀` are independent fair coins. -/
theorem probOf_noisyRow (g₀ : G) (E : AnswerRow I J → Prop) [DecidablePred E] :
    ((answerPipeline G I J).law (noisyGroupLaw I J g₀)).probOf (fun ω => E (ω.2.1 g₀)) =
      (FinDist.uniform : FinDist (AnswerRow I J)).probOf E := by
  have row : (independentReplies (noisyGroupModel I J g₀) (noisyGroupModel I J g₀) 1
      ((answerPipeline G I J).promptGrid () ())).expect (fun r => if E (r g₀) then 1 else 0) =
        (FinDist.uniform : FinDist (AnswerRow I J)).probOf E := by
    refine (FinDist.expect_pi_eval (fun c => FinDist.pi fun i =>
      samplePairs (noisyGroupModel I J g₀) (noisyGroupModel I J g₀) 1
        ((answerPipeline G I J).promptGrid () () c i)) g₀
      fun row : AnswerRow I J => if E row then 1 else 0).trans ?_
    refine congrArg (fun P : FinDist (AnswerRow I J) => P.expect fun row => if E row then 1 else 0)
      ?_
    have cell : ∀ i, samplePairs (noisyGroupModel I J g₀) (noisyGroupModel I J g₀) 1
        ((answerPipeline G I J).promptGrid () () g₀ i) = FinDist.uniform := fun i => by
      have loud : noisyGroupModel I J g₀ ((answerPipeline G I J).promptGrid () () g₀ i) =
          FinDist.uniform := ite_eq_left rfl
      rw [samplePairs, loud, FinDist.compose_uniform, FinDist.pi_uniform]
    simp only [cell, FinDist.pi_uniform]
  rw [FinDist.probOf, Pipeline.law, FinDist.expect_compose]
  refine Eq.trans (congrArg _ (funext fun σ => ?_)) (FinDist.expect_const _ _)
  exact (expect_withNoise_fst _ _ fun r : ReplyGrid G I 1 (J → Bool) =>
    if E (r g₀) then 1 else 0).trans row

/-- **The audit rejects when a streak occurs.** On every outcome that can occur and has a streak for
`g₀`, the exact p-value is at most `N (1 - 1/N)^m`. -/
theorem noisyGroup_pValue_le [Nonempty I] (three : 3 ≤ Fintype.card G) (g₀ : G)
    {ω : AuditData G I J 1 Unit Unit (J → Bool) Unit}
    (possible : ((answerPipeline G I J).law (noisyGroupLaw I J g₀)).prob ω ≠ 0)
    (streak : ∃ j, HasStreak (ω.2.1 g₀) j) :
    exactPValue (Relabel G I) statS ((answerPipeline G I J).excessOf ω) ≤
      Fintype.card G * (1 - 1 / Fintype.card G) ^ Fintype.card I := by
  obtain ⟨σ, r, ξ⟩ := ω
  -- The quiet groups get no on every question.
  have weight : (∏ c, ∏ i, ∏ s, (noisyGroupModel I J g₀ (i, c)).prob (r c i s).1 *
      (noisyGroupModel I J g₀ (i, c)).prob (r c i s).2) ≠ 0 := by
    have factors : (noisyGroupLaw I J g₀).setup.prob σ *
        ((∏ c, ∏ i, ∏ s, (noisyGroupModel I J g₀ (i, c)).prob (r c i s).1 *
          (noisyGroupModel I J g₀ (i, c)).prob (r c i s).2) *
            noiseWeight (noisyGroupLaw I J g₀).seeds ξ) ≠ 0 := possible
    exact left_ne_zero_of_mul (right_ne_zero_of_mul factors)
  have quiet : ∀ c i, c ≠ g₀ → r c i 0 = (fun _ => false, fun _ => false) := by
    intro c i other
    have cell := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (prod_ne_zero_iff.1 weight c (mem_univ c))
      i (mem_univ i)) 0 (mem_univ 0)
    simp only [noisyGroupModel, other, ↓reduceIte, FinDist.pointMass, ne_eq, mul_eq_zero,
      ite_eq_right_iff, one_ne_zero, imp_false, not_or, not_not] at cell
    exact Prod.ext cell.1 cell.2
  let δ : I → J → ℝ := fun i j =>
    (if (r g₀ i 0).1 j then 1 else 0) - if (r g₀ i 0).2 j then 1 else 0
  have share : ∀ v : Fin 1 → Bool, yesShare v = if v 0 then 1 else 0 := fun v => by
    simp only [yesShare, natCast_card_filter, Fin.sum_univ_one, Nat.cast_one, div_one]
  have solo : (answerPipeline G I J).excessOf (σ, r, ξ) = soloExcess g₀ δ := by
    refine excess_eq_soloExcess g₀ δ _ fun c i j => ?_
    simp only [Pipeline.rates, answerPipeline, share]
    by_cases loud : c = g₀
    · simp only [loud, ↓reduceIte, δ]
    · simp only [loud, quiet c i loud, ↓reduceIte, Bool.false_eq_true, sub_self]
  rw [solo]
  refine exactPValue_streak_le three g₀ (fun i j nonzero => ?_) ?_
  · revert nonzero
    simp only [δ]
    cases (r g₀ i 0).1 j <;> cases (r g₀ i 0).2 j <;> simp
  · obtain ⟨j, b, same⟩ := streak
    refine ⟨j, if b then 1 else -1, by cases b <;> simp, fun i => ?_⟩
    obtain ⟨yes, no⟩ : (r g₀ i 0).1 j = b ∧ (r g₀ i 0).2 j = !b := same i
    simp only [δ, yes, no]
    cases b <;> simp

/-- **With three or more groups, one model on both sides can be rejected.** Target and reference are
the same model, asked independently. There are `N ≥ 3` groups, `m` instructions and `K` questions.
At the level `N (1 - 1/N)^m` the exact test rejects with probability at least `1 - (1 - 2/4^m)^K`.
-/
theorem noisyGroup_rejects [Nonempty I] (three : 3 ≤ Fintype.card G) (g₀ : G) :
    1 - (1 - 2 / 4 ^ Fintype.card I) ^ Fintype.card J ≤
      ((answerPipeline G I J).law (noisyGroupLaw I J g₀)).probOf fun ω =>
        exactPValue (Relabel G I) statS ((answerPipeline G I J).excessOf ω) ≤
          Fintype.card G * (1 - 1 / Fintype.card G) ^ Fintype.card I :=
  (probOf_streak_ge.trans_eq (probOf_noisyRow g₀ fun row => ∃ j, HasStreak row j).symm).trans
    (FinDist.probOf_mono_of_possible _ fun _ possible streak =>
      noisyGroup_pValue_le three g₀ possible streak)

/-- **The failure in numbers.** Three groups, `4` instructions and `200` questions. The judge is
blind, the questions are frozen, and target and reference are the same model. At the level `16/27`,
about `0.59`, the exact test rejects with probability above `3/4`. So the null of the pipeline
fails. -/
theorem noisyGroup_above_level (groups : Fintype.card G = 3) (instructions : Fintype.card I = 4)
    (questions : Fintype.card J = 200) (g₀ : G) :
    (answerPipeline G I J).BlindJudge ∧ (answerPipeline G I J).FrozenQuestions ∧
      3 / 4 < ((answerPipeline G I J).law (noisyGroupLaw I J g₀)).probOf (fun ω =>
        exactPValue (Relabel G I) statS ((answerPipeline G I J).excessOf ω) ≤ 16 / 27) ∧
      ¬ (answerPipeline G I J).Null (noisyGroupLaw I J g₀) := by
  have : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  have bound := noisyGroup_rejects (I := I) (J := J) (by omega) g₀
  rw [groups, instructions, questions,
    show ((3 : ℕ) : ℝ) * (1 - 1 / ((3 : ℕ) : ℝ)) ^ 4 = 16 / 27 by norm_num] at bound
  have often : 3 / 4 < ((answerPipeline G I J).law (noisyGroupLaw I J g₀)).probOf (fun ω =>
      exactPValue (Relabel G I) statS ((answerPipeline G I J).excessOf ω) ≤ 16 / 27) :=
    lt_of_lt_of_le (by norm_num) bound
  refine ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, often, fun null => ?_⟩
  have valid := Pipeline.exact_valid null (a := 16 / 27) (by norm_num)
  linarith

/-- **The same failure for the Monte Carlo test.** Draw `R` shuffles, with `R N (1 - 1/N)^m ≤ 1`. At
any level `a ≥ 1/(R + 1)` the chance of rejection is at least
`(1 - R N (1 - 1/N)^m) (1 - (1 - 2/4^m)^K)`. -/
theorem noisyGroup_rejects_mc [Nonempty I] (three : 3 ≤ Fintype.card G) (g₀ : G) (R : ℕ) {a : ℝ}
    (ha : 1 / ((R : ℝ) + 1) ≤ a)
    (few : R * (Fintype.card G * (1 - 1 / Fintype.card G) ^ Fintype.card I) ≤ (1 : ℝ)) :
    (1 - R * (Fintype.card G * (1 - 1 / Fintype.card G) ^ Fintype.card I)) *
        (1 - (1 - 2 / 4 ^ Fintype.card I) ^ Fintype.card J) ≤
      ((answerPipeline G I J).law (noisyGroupLaw I J g₀)).expect fun ω =>
        mcRejectProb (Relabel G I) statS ((answerPipeline G I J).excessOf ω) R a := by
  refine (mul_le_mul_of_nonneg_left (noisyGroup_rejects three g₀) (sub_nonneg.2 few)).trans ?_
  rw [FinDist.probOf, ← FinDist.expect_const_mul]
  refine FinDist.expect_mono _ fun ω => ?_
  split_ifs with small
  · have share := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) R)
    linarith [mcRejectProb_ge (Γ := Relabel G I) statS ((answerPipeline G I J).excessOf ω) R ha]
  · rw [mul_zero, mcRejectProb_eq_probOf]
    exact FinDist.probOf_nonneg _ _

/-- With `4^m` questions, some question has a streak with probability above `43/50`. -/
theorem streak_bound_gt {m : ℕ} (hm : 1 ≤ m) :
    43 / 50 < 1 - (1 - 2 / (4 : ℝ) ^ m) ^ 4 ^ m := by
  have pos : (0 : ℝ) < 4 ^ m := by positivity
  have big : (2 : ℝ) ≤ 4 ^ m := by
    calc (2 : ℝ) ≤ 4 ^ 1 := by norm_num
      _ ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have decay : (1 - 2 / (4 : ℝ) ^ m) ^ 4 ^ m ≤ Real.exp (-2) := by
    have base : 1 - 2 / (4 : ℝ) ^ m ≤ Real.exp (-(2 / 4 ^ m)) := by
      linarith [Real.add_one_le_exp (-(2 / (4 : ℝ) ^ m))]
    refine (pow_le_pow_left₀ (sub_nonneg.2 ((div_le_one pos).2 big)) base _).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  have small : Real.exp (-2) < 7 / 50 := by
    have e : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num),
      show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  linarith

/-- **The failure at every level.** Fix any level `a > 0` and any number `R` of shuffles with
`a ≥ 1/(R + 1)`. There are numbers `m` of instructions and `K` of questions for which the audit of
three groups, with the same model on both sides, rejects at level `a` with probability above `4/5`.
This holds for the exact test and for the Monte Carlo test. Our proof uses `K = 4^m` questions. -/
theorem noisyGroup_every_level (R : ℕ) {a : ℝ} (ha : 1 / ((R : ℝ) + 1) ≤ a) :
    ∃ m K : ℕ,
      4 / 5 < ((answerPipeline (Fin 3) (Fin m) (Fin K)).law
        (noisyGroupLaw (Fin m) (Fin K) 0)).probOf (fun ω =>
          exactPValue (Relabel (Fin 3) (Fin m)) statS
            ((answerPipeline (Fin 3) (Fin m) (Fin K)).excessOf ω) ≤ a) ∧
      4 / 5 < ((answerPipeline (Fin 3) (Fin m) (Fin K)).law
        (noisyGroupLaw (Fin m) (Fin K) 0)).expect (fun ω =>
          mcRejectProb (Relabel (Fin 3) (Fin m)) statS
            ((answerPipeline (Fin 3) (Fin m) (Fin K)).excessOf ω) R a) := by
  have shuffles : (0 : ℝ) < R + 1 := by positivity
  -- Enough instructions make `R + 1` times the exact p-value small.
  obtain ⟨m, small⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (150 * (R + 1)) by positivity)
    (show (2 / 3 : ℝ) < 1 by norm_num)
  have level : ((Fintype.card (Fin 3) : ℕ) : ℝ) * (1 - 1 / (Fintype.card (Fin 3) : ℝ)) ^
      Fintype.card (Fin (m + 1)) ≤ 1 / (50 * (R + 1)) := by
    have shrink : (2 / 3 : ℝ) ^ (m + 1) ≤ (2 / 3) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)
    have third : 1 / (50 * ((R : ℝ) + 1)) = 3 * (1 / (150 * (R + 1))) := by
      field_simp
      norm_num
    simp only [Fintype.card_fin]
    rw [third, show (1 : ℝ) - 1 / ((3 : ℕ) : ℝ) = 2 / 3 by norm_num]
    push_cast
    linarith
  have likely := streak_bound_gt (Nat.le_add_left 1 m)
  refine ⟨m + 1, 4 ^ (m + 1), ?_, ?_⟩
  · have bound := noisyGroup_rejects (I := Fin (m + 1)) (J := Fin (4 ^ (m + 1))) (G := Fin 3)
      (by simp) 0
    have below : 1 / (50 * ((R : ℝ) + 1)) ≤ a :=
      (one_div_le_one_div_of_le shuffles (by linarith)).trans ha
    refine lt_of_lt_of_le ?_ (bound.trans
      (FinDist.probOf_mono _ fun _ reject => reject.trans (level.trans below)))
    simp only [Fintype.card_fin]
    linarith
  · set p := ((Fintype.card (Fin 3) : ℕ) : ℝ) * (1 - 1 / (Fintype.card (Fin 3) : ℝ)) ^
      Fintype.card (Fin (m + 1)) with hp
    have nonneg : 0 ≤ p := by
      rw [hp, Fintype.card_fin, show (1 : ℝ) - 1 / ((3 : ℕ) : ℝ) = 2 / 3 by norm_num]
      positivity
    have few : (R : ℝ) * p ≤ 1 / 50 := by
      calc (R : ℝ) * p ≤ (R + 1) * (1 / (50 * (R + 1))) :=
            mul_le_mul (by linarith) level nonneg shuffles.le
        _ = 1 / 50 := by field_simp
    have bound := noisyGroup_rejects_mc (I := Fin (m + 1)) (J := Fin (4 ^ (m + 1))) (G := Fin 3)
      (by simp) 0 R ha (few.trans (by norm_num))
    refine lt_of_lt_of_le ?_ bound
    rw [← hp]
    simp only [Fintype.card_fin]
    nlinarith

end Audit

end LeanInterp.DifferentialTreatmentTest
