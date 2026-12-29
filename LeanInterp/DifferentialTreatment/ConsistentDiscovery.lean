import LeanInterp.DifferentialTreatment.Hoeffding
import LeanInterp.DifferentialTreatment.UniformDiscoverySampling

/-!
# The empirical discovery argmax is consistent (our addition to CDT, Eq. 1)

Discovery searches a finite family `F` of **candidates**. A candidate pairs a user group with a
description of behavior. The **rest** is all the other groups. Each candidate `e` has a
**population value** `V e`, which measures how differently the model treats the group and the rest.
The auditor does not know `V`. The auditor runs `n`
independent **rounds**, estimates every value from the same rounds, and reports a candidate with
the largest estimate. We ask when that report is right.

**Model.** A **law** is a probability distribution on a finite set. One round is an outcome `z` of a
finite type `Z`, drawn from a law `q`. We write `E_q f = ∑ q(z) f(z)` for the mean of `f` under `q`
(`testMean q f` in Lean). A round can hold
one instruction and the replies of every group to it. The replies of one round may depend on each
other. Candidate `e` scores a round by `h e z ∈ [0, 1]`. Its population value is the mean score
`V e = E_q (h e)`, and its **empirical value** `V̂ e` is the average score over the `n` rounds.
`ConsistentDiscoveryAudit.lean` builds this model from the paper's matched prompts, and
`ConsistentDiscoveryDivergence.lean` treats values given by a divergence `D` between two laws. Such
a value need not be a mean score.

**Ties.** Several candidates can share the largest empirical value. Every bound below covers all of
them at once: we bound the chance that *some* empirical maximizer is wrong. So the bounds hold for
every tie-breaking rule.

**Results.** We write `|F|` for the number of candidates and `Sᶜ` for the candidates outside `S`.

* **Error under a margin** (`prob_best_notMem_le`). Suppose every candidate outside a set `S` has a
  value at least `γ` below the best one. Then an empirical maximizer lies outside `S` with
  probability at most `|Sᶜ| exp(-n γ² / 2)`. With `S = {e₀}` this is the chance of reporting
  anything but the unique best candidate (`prob_wrong_le`), at most `(|F| - 1) exp(-n γ² / 2)`.
* **Consistency** (`tendsto_prob_best_isBest`). With no margin and no uniqueness assumed, the
  probability that every empirical maximizer is a population maximizer tends to `1`.
* **The group converges** (`prob_group_wrong_le`, `tendsto_prob_group`). If all population
  maximizers name the same group, the reported group is that group with probability tending to `1`,
  even when the best description of its behavior is not unique.

The rate at which the value of the report approaches the best value is in
`ConsistentDiscoveryRate.lean`.

**Known results.** Consistency is the standard argument for a maximum over a finite set. The theorem
for infinite sets (van der Vaart, *Asymptotic Statistics*, 1998, Theorem 5.7) assumes one
well-separated maximum. We need no such assumption. The exponential bound is Hoeffding's inequality
plus a union bound.

## Main declarations

* `roundProb`: the probability of an event over `n` independent rounds.
* `populationValue`, `empiricalValue`, `IsBest`, `HasMargin`.
* `pairScore`, `prob_pair_le`, `prob_best_notMem_le`, `prob_wrong_le`, `prob_wrong_le_of_le`.
* `exists_hasMargin_isBest`, `tendsto_prob_best_isBest`, `tendsto_prob_wrong`.
* `prob_group_wrong_le`, `tendsto_prob_group`.
-/

namespace LeanInterp.DifferentialTreatment.Consistency

open Finset Real Filter Topology
open UniformDiscovery (probOf_mono probOf_le_sum probOf_add_not probOf_le_one)

variable {Z F : Type*} [Fintype Z]

/-! ### Probabilities over independent rounds -/

open scoped Classical in
/-- The **probability of an event** `E` over `n` independent rounds, each drawn from the law `q`:
the sum of the probabilities of the outcomes in `E`. It is `probOf` of `Selection.lean` for the law
of `n` rounds, with no decidability assumption on `E`. -/
noncomputable def roundProb (q : Z → ℝ) (n : ℕ) (E : (Fin n → Z) → Prop) : ℝ :=
  probOf (iidLaw q n) E

/-- `roundProb` agrees with `probOf` of `Selection.lean`. This is a technical lemma: Lean attaches a
decision procedure to the event in `probOf`, and the value does not depend on it. -/
theorem roundProb_eq_probOf (q : Z → ℝ) (n : ℕ) (E : (Fin n → Z) → Prop) [DecidablePred E] :
    roundProb q n E = probOf (iidLaw q n) E := by
  unfold roundProb probOf
  refine sum_congr rfl fun zs _ => ?_
  by_cases h : E zs <;> simp only [h, ite_true, ite_false]

/-- Let `φ ≥ 0`, and let `φ ≥ 1` whenever `E` occurs. Then the probability of `E` is at most the
mean of `φ`. -/
theorem roundProb_le_testMean {q : Z → ℝ} (hq : IsProbabilityVector q) {n : ℕ}
    {E : (Fin n → Z) → Prop} {φ : (Fin n → Z) → ℝ} (nonneg : ∀ zs, 0 ≤ φ zs)
    (one : ∀ zs, E zs → 1 ≤ φ zs) : roundProb q n E ≤ testMean (iidLaw q n) φ := by
  refine sum_le_sum fun zs _ =>
    mul_le_mul_of_nonneg_left ?_ ((iidLaw_isProbabilityVector hq n).1 zs)
  split_ifs with h
  · exact one zs h
  · exact nonneg zs

/-- A probability is nonnegative. -/
theorem roundProb_nonneg {q : Z → ℝ} (hq : IsProbabilityVector q) {n : ℕ}
    (E : (Fin n → Z) → Prop) : 0 ≤ roundProb q n E :=
  sum_nonneg fun zs _ => mul_nonneg ((iidLaw_isProbabilityVector hq n).1 zs)
    (by split_ifs <;> norm_num)

/-- A larger event is more likely. -/
theorem roundProb_mono {q : Z → ℝ} (hq : IsProbabilityVector q) {n : ℕ}
    {E E' : (Fin n → Z) → Prop} (sub : ∀ zs, E zs → E' zs) :
    roundProb q n E ≤ roundProb q n E' := by
  classical
  simp only [roundProb_eq_probOf]
  exact probOf_mono (iidLaw_isProbabilityVector hq n).1 sub

/-- The probabilities of an event and of its negation add up to `1`. -/
theorem roundProb_add_not {q : Z → ℝ} (hq : IsProbabilityVector q) {n : ℕ}
    (E : (Fin n → Z) → Prop) : roundProb q n E + roundProb q n (fun zs => ¬ E zs) = 1 := by
  classical
  simp only [roundProb_eq_probOf]
  exact probOf_add_not (iidLaw_isProbabilityVector hq n) E

/-- A probability is at most `1`. -/
theorem roundProb_le_one {q : Z → ℝ} (hq : IsProbabilityVector q) {n : ℕ}
    (E : (Fin n → Z) → Prop) : roundProb q n E ≤ 1 := by
  classical
  rw [roundProb_eq_probOf]
  exact probOf_le_one (iidLaw_isProbabilityVector hq n) E

/-- **Union bound.** The probability that some event of a finite family occurs is at most the sum
of the probabilities. -/
theorem roundProb_exists_le {q : Z → ℝ} (hq : IsProbabilityVector q) {n : ℕ} {ι : Type*}
    (s : Finset ι) (E : ι → (Fin n → Z) → Prop) :
    roundProb q n (fun zs => ∃ i ∈ s, E i zs) ≤ ∑ i ∈ s, roundProb q n (E i) := by
  classical
  simp only [roundProb_eq_probOf]
  exact probOf_le_sum (iidLaw_isProbabilityVector hq n).1 s E fun _ h => h

/-- If the failure probability tends to `0`, the success probability tends to `1`. -/
theorem tendsto_one_of_not {q : Z → ℝ} (hq : IsProbabilityVector q)
    {E : (n : ℕ) → (Fin n → Z) → Prop}
    (fail : Tendsto (fun n => roundProb q n fun zs => ¬ E n zs) atTop (𝓝 0)) :
    Tendsto (fun n => roundProb q n (E n)) atTop (𝓝 1) := by
  have rewrite : (fun n => roundProb q n (E n)) =
      fun n => 1 - roundProb q n fun zs => ¬ E n zs :=
    funext fun n => by linarith [roundProb_add_not hq (E n)]
  rw [rewrite]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub fail

/-- `a exp(-n b)` tends to `0` for `b > 0`: every exponential error bound here vanishes. -/
theorem tendsto_mul_exp_neg (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => a * Real.exp (-(n * b))) atTop (𝓝 0) := by
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-b)).le
    (Real.exp_lt_one_iff.2 (by linarith))
  have same : (fun n : ℕ => a * Real.exp (-(n * b))) = fun n : ℕ => a * Real.exp (-b) ^ n :=
    funext fun n => by rw [← Real.exp_natCast_mul]; congr 2; ring
  rw [same]
  simpa using decay.const_mul a

/-! ### Candidates, values and margins -/

/-- The **population value** of a candidate: the mean of its score under the round law `q`. -/
def populationValue (q : Z → ℝ) (h : F → Z → ℝ) (e : F) : ℝ := testMean q (h e)

omit [Fintype Z] in
/-- The **empirical value** of a candidate: the average of its score over the `n` rounds. All
candidates are scored on the same rounds. With no round the value is `0`. -/
noncomputable def empiricalValue (h : F → Z → ℝ) {n : ℕ} (zs : Fin n → Z) (e : F) : ℝ :=
  (∑ k, h e (zs k)) / n

/-- Candidate `e` is a **maximizer** of the values `V`: no candidate has a larger value. Several
candidates can be maximizers at once. -/
def IsBest (V : F → ℝ) (e : F) : Prop := ∀ e', V e' ≤ V e

/-- The set `S` of candidates has **margin** `γ`: some candidate beats every candidate outside `S`
by at least `γ`. For `γ > 0` that candidate lies in `S`, and with `S = {e₀}` the margin says that
`e₀` is the unique best candidate and leads every other by at least `γ`. -/
def HasMargin (V : F → ℝ) (S : Set F) (γ : ℝ) : Prop := ∃ e₀, ∀ e ∉ S, V e + γ ≤ V e₀

omit [Fintype Z] in
/-- An empirical maximizer has a total score at least that of any other candidate. -/
theorem sum_le_sum_of_isBest {h : F → Z → ℝ} {n : ℕ} {zs : Fin n → Z} {e : F}
    (best : IsBest (empiricalValue h zs) e) (e₀ : F) :
    ∑ k, h e₀ (zs k) ≤ ∑ k, h e (zs k) := by
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · simp
  · exact (div_le_div_iff_of_pos_right (Nat.cast_pos.2 pos)).1 (best e₀)

/-! ### Error bounds -/

/-- The **pair score** compares candidate `e` with candidate `e₀` on one round. It is the score
difference moved from `[-1, 1]` to `[0, 1]`: the value `1/2` means a tie on this round. -/
noncomputable def pairScore (h : F → Z → ℝ) (e e₀ : F) (z : Z) : ℝ := (1 + h e z - h e₀ z) / 2

omit [Fintype Z] in
/-- The pair score lies in `[0, 1]` when the scores do. -/
theorem pairScore_mem {h : F → Z → ℝ} (hh : ∀ e z, h e z ∈ Set.Icc (0 : ℝ) 1) (e e₀ : F) (z : Z) :
    pairScore h e e₀ z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold pairScore
  exact ⟨by linarith [(hh e z).1, (hh e₀ z).2], by linarith [(hh e z).2, (hh e₀ z).1]⟩

/-- The mean pair score is `1/2` plus half the difference of the two population values. -/
theorem testMean_pairScore {q : Z → ℝ} (hq : IsProbabilityVector q) (h : F → Z → ℝ) (e e₀ : F) :
    testMean q (pairScore h e e₀) = (1 + populationValue q h e - populationValue q h e₀) / 2 := by
  have expand : testMean q (pairScore h e e₀) =
      (∑ z, q z + populationValue q h e - populationValue q h e₀) / 2 := by
    simp only [testMean, populationValue, pairScore, ← sum_add_distrib, ← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun z _ => by ring
  rw [expand, hq.2]

omit [Fintype Z] in
/-- The total pair score is `n / 2` plus half the difference of the two total scores. -/
theorem sum_pairScore (h : F → Z → ℝ) (e e₀ : F) {n : ℕ} (zs : Fin n → Z) :
    ∑ k, pairScore h e e₀ (zs k) = (n + ∑ k, h e (zs k) - ∑ k, h e₀ (zs k)) / 2 := by
  simp only [pairScore, ← sum_div, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **A worse candidate overtakes a better one with small probability.** If the value of `e` is at
least `γ ≥ 0` below the value of `e₀`, then the total score of `e` reaches that of `e₀` with
probability at most `exp(-n γ² / 2)`. The proof applies Hoeffding's inequality to the pair score. -/
theorem prob_pair_le {q : Z → ℝ} (hq : IsProbabilityVector q) {h : F → Z → ℝ}
    (hh : ∀ e z, h e z ∈ Set.Icc (0 : ℝ) 1) {e e₀ : F} {γ : ℝ} (hγ : 0 ≤ γ)
    (gap : populationValue q h e + γ ≤ populationValue q h e₀) (n : ℕ) :
    roundProb q n (fun zs => ∑ k, h e₀ (zs k) ≤ ∑ k, h e (zs k)) ≤
      Real.exp (-(n * (γ ^ 2 / 2))) := by
  -- The mean pair score is `1/2 - s` with `s ≥ γ / 2`.
  set s := (populationValue q h e₀ - populationValue q h e) / 2
  have half_gap : γ / 2 ≤ s := by simp only [s]; linarith
  have mean : testMean q (pairScore h e e₀) + s = 1 / 2 := by
    rw [testMean_pairScore hq]
    simp only [s]
    ring
  -- The event says that the pair scores add up to at least `n / 2`.
  have event : ∀ zs : Fin n → Z, ∑ k, h e₀ (zs k) ≤ ∑ k, h e (zs k) →
      1 ≤ sumAtLeast (pairScore h e e₀) (n * (testMean q (pairScore h e e₀) + s)) zs :=
    fun zs le => by
      rw [sumAtLeast, ite_eq_left (by rw [sum_pairScore, mean]; linarith)]
  have nonneg : ∀ zs : Fin n → Z,
      0 ≤ sumAtLeast (pairScore h e e₀) (n * (testMean q (pairScore h e e₀) + s)) zs :=
    fun zs => by
      unfold sumAtLeast
      split_ifs <;> norm_num
  refine (roundProb_le_testMean hq nonneg event).trans ((testMean_iidLaw_sumAtLeast_le hq
    (pairScore_mem hh e e₀) ((by linarith : 0 ≤ γ / 2).trans half_gap) n).trans ?_)
  refine Real.exp_le_exp.2 ?_
  have squares : (γ / 2) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by linarith) half_gap 2
  nlinarith [mul_le_mul_of_nonneg_left squares (Nat.cast_nonneg (α := ℝ) n)]

open scoped Classical in
/-- **Error of the empirical argmax under a margin.** If the set `S` has margin `γ ≥ 0`, some
empirical maximizer lies outside `S` with probability at most `|Sᶜ| exp(-n γ² / 2)`. The bound
covers every way to break ties. -/
theorem prob_best_notMem_le [Fintype F] {q : Z → ℝ} (hq : IsProbabilityVector q) {h : F → Z → ℝ}
    (hh : ∀ e z, h e z ∈ Set.Icc (0 : ℝ) 1) {S : Set F} {γ : ℝ} (hγ : 0 ≤ γ)
    (margin : HasMargin (populationValue q h) S γ) (n : ℕ) :
    roundProb q n (fun zs => ∃ e, e ∉ S ∧ IsBest (empiricalValue h zs) e) ≤
      #{e | e ∉ S} * Real.exp (-(n * (γ ^ 2 / 2))) := by
  obtain ⟨e₀, lead⟩ := margin
  have cover : ∀ zs : Fin n → Z, (∃ e, e ∉ S ∧ IsBest (empiricalValue h zs) e) →
      ∃ e ∈ ({e | e ∉ S} : Finset F), ∑ k, h e₀ (zs k) ≤ ∑ k, h e (zs k) := by
    rintro zs ⟨e, outside, best⟩
    exact ⟨e, by simpa using outside, sum_le_sum_of_isBest best e₀⟩
  refine (roundProb_mono hq cover).trans ((roundProb_exists_le hq _ _).trans ?_)
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun e he =>
    prob_pair_le hq hh hγ (lead e (by simpa using he)) n

/-- **The chance of a wrong report.** Let `e₀` lead every other candidate by at least `γ ≥ 0`. For
`γ > 0` it is the unique best candidate. Some candidate other than `e₀` attains the largest
empirical value with probability at most `(|F| - 1) exp(-n γ² / 2)`. -/
theorem prob_wrong_le [Fintype F] {q : Z → ℝ} (hq : IsProbabilityVector q) {h : F → Z → ℝ}
    (hh : ∀ e z, h e z ∈ Set.Icc (0 : ℝ) 1) {e₀ : F} {γ : ℝ} (hγ : 0 ≤ γ)
    (lead : ∀ e ≠ e₀, populationValue q h e + γ ≤ populationValue q h e₀) (n : ℕ) :
    roundProb q n (fun zs => ∃ e, e ≠ e₀ ∧ IsBest (empiricalValue h zs) e) ≤
      ((Fintype.card F : ℝ) - 1) * Real.exp (-(n * (γ ^ 2 / 2))) := by
  classical
  have bound := prob_best_notMem_le hq hh (S := {e₀}) hγ ⟨e₀, fun e he => lead e he⟩ n
  refine bound.trans_eq ?_
  have others : ∀ s : Finset F, (∀ e, e ∈ s ↔ e ≠ e₀) → (#s : ℝ) = (Fintype.card F : ℝ) - 1 :=
    fun s mem => by
      rw [show s = univ.erase e₀ by ext e; simp [mem], card_erase_of_mem (mem_univ _), card_univ,
        Nat.cast_sub (Fintype.card_pos_iff.2 ⟨e₀⟩), Nat.cast_one]
  rw [others _ fun e => by simp]

/-- **Enough rounds for a correct report.** With margin `γ > 0`, once
`n ≥ 2 log(|F| / δ) / γ²` the report is wrong with probability at most `δ`. The number of rounds
grows with the logarithm of `|F|`. -/
theorem prob_wrong_le_of_le [Fintype F] {q : Z → ℝ} (hq : IsProbabilityVector q) {h : F → Z → ℝ}
    (hh : ∀ e z, h e z ∈ Set.Icc (0 : ℝ) 1) {e₀ : F} {γ : ℝ} (hγ : 0 < γ)
    (lead : ∀ e ≠ e₀, populationValue q h e + γ ≤ populationValue q h e₀) {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (enough : 2 * Real.log (Fintype.card F / δ) / γ ^ 2 ≤ n) :
    roundProb q n (fun zs => ∃ e, e ≠ e₀ ∧ IsBest (empiricalValue h zs) e) ≤ δ := by
  have card_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨e₀⟩)
  rw [div_le_iff₀ (by positivity)] at enough
  have small : Real.exp (-(n * (γ ^ 2 / 2))) ≤ δ / Fintype.card F := by
    have flip : Real.log (δ / Fintype.card F) = -Real.log (Fintype.card F / δ) := by
      rw [← Real.log_inv, inv_div]
    rw [← Real.exp_log (div_pos hδ card_pos), Real.exp_le_exp, flip]
    linarith
  calc _ ≤ ((Fintype.card F : ℝ) - 1) * Real.exp (-(n * (γ ^ 2 / 2))) :=
        prob_wrong_le hq hh hγ.le lead n
    _ ≤ Fintype.card F * (δ / Fintype.card F) :=
        mul_le_mul (by linarith) small (Real.exp_pos _).le card_pos.le
    _ = δ := mul_div_cancel₀ _ card_pos.ne'

/-! ### Consistency -/

omit [Fintype Z] in
/-- **The set of maximizers always has a positive margin**, because the family is finite. -/
theorem exists_hasMargin_isBest [Finite F] [Nonempty F] (V : F → ℝ) :
    ∃ γ > 0, HasMargin V {e | IsBest V e} γ := by
  classical
  have _ := Fintype.ofFinite F
  obtain ⟨e₀, -, best⟩ := exists_max_image univ V univ_nonempty
  have best₀ : IsBest V e₀ := fun e => best e (mem_univ e)
  rcases (univ.filter fun e => ¬ IsBest V e).eq_empty_or_nonempty with none | some
  · refine ⟨1, one_pos, e₀, fun e he => ?_⟩
    exact absurd (mem_filter.2 ⟨mem_univ e, he⟩) (none ▸ notMem_empty e)
  · -- The runner-up is the best candidate among those that are not maximizers.
    obtain ⟨e₁, he₁, second⟩ := exists_max_image _ V some
    refine ⟨V e₀ - V e₁, ?_, e₀, fun e he => ?_⟩
    · by_contra notPos
      refine (mem_filter.1 he₁).2 fun e => (best₀ e).trans (by linarith)
    · linarith [second e (mem_filter.2 ⟨mem_univ e, he⟩)]

/-- **Consistency of the empirical argmax.** For any finite nonempty family of `[0, 1]` scores, the
probability that every empirical maximizer is a population maximizer tends to `1` as the number of
rounds grows. We assume no margin and no uniqueness. -/
theorem tendsto_prob_best_isBest [Finite F] [Nonempty F] {q : Z → ℝ} (hq : IsProbabilityVector q)
    {h : F → Z → ℝ} (hh : ∀ e z, h e z ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => roundProb q n fun zs => ∀ e, IsBest (empiricalValue h zs) e →
      IsBest (populationValue q h) e) atTop (𝓝 1) := by
  classical
  have _ := Fintype.ofFinite F
  obtain ⟨γ, pos, margin⟩ := exists_hasMargin_isBest (populationValue q h)
  refine tendsto_one_of_not hq (squeeze_zero (fun n => roundProb_nonneg hq _) (fun n => ?_)
    (tendsto_mul_exp_neg #{e | e ∉ {e | IsBest (populationValue q h) e}}
      (by positivity : 0 < γ ^ 2 / 2)))
  refine (roundProb_mono hq fun zs fail => ?_).trans (prob_best_notMem_le hq hh pos.le margin n)
  push Not at fail
  obtain ⟨e, best, notBest⟩ := fail
  exact ⟨e, notBest, best⟩

/-- **A unique best candidate is found in the limit.** If `e₀` is the unique population maximizer,
the probability of reporting anything else tends to `0`. -/
theorem tendsto_prob_wrong [Finite F] {q : Z → ℝ} (hq : IsProbabilityVector q) {h : F → Z → ℝ}
    (hh : ∀ e z, h e z ∈ Set.Icc (0 : ℝ) 1) {e₀ : F}
    (unique : ∀ e ≠ e₀, populationValue q h e < populationValue q h e₀) :
    Tendsto (fun n => roundProb q n fun zs => ∃ e, e ≠ e₀ ∧ IsBest (empiricalValue h zs) e)
      atTop (𝓝 0) := by
  have _ : Nonempty F := ⟨e₀⟩
  have success := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_prob_best_isBest hq hh)
  rw [sub_self] at success
  refine squeeze_zero (fun n => roundProb_nonneg hq _) (fun n => ?_) success
  have complement := roundProb_add_not hq fun zs : Fin n → Z =>
    ∀ e, IsBest (empiricalValue h zs) e → IsBest (populationValue q h) e
  refine (roundProb_mono hq fun zs => ?_).trans (le_of_eq (by linarith :
    roundProb q n _ = 1 - roundProb q n _))
  rintro ⟨e, ne, best⟩ all
  exact absurd (all e best e₀) (not_le.2 (unique e ne))

/-! ### The reported group -/

variable {U : Type*}

open scoped Classical in
/-- **Error of the reported group.** Let `group e` be the user group of candidate `e`. Suppose some
candidate beats every candidate that names a group other than `u₀` by `γ ≥ 0`. Then a group other
than `u₀` is reported with probability at most `exp(-n γ² / 2)` times the number of candidates that
name another group. The description of the behavior need not be unique. -/
theorem prob_group_wrong_le [Fintype F] {q : Z → ℝ} (hq : IsProbabilityVector q) {h : F → Z → ℝ}
    (hh : ∀ e z, h e z ∈ Set.Icc (0 : ℝ) 1) (group : F → U) {u₀ : U} {γ : ℝ} (hγ : 0 ≤ γ)
    (margin : HasMargin (populationValue q h) {e | group e = u₀} γ) (n : ℕ) :
    roundProb q n (fun zs => ∃ e, IsBest (empiricalValue h zs) e ∧ group e ≠ u₀) ≤
      #{e | group e ≠ u₀} * Real.exp (-(n * (γ ^ 2 / 2))) := by
  refine (roundProb_mono hq fun zs => ?_).trans (prob_best_notMem_le hq hh hγ margin n)
  rintro ⟨e, best, other⟩
  exact ⟨e, other, best⟩

/-- **The reported group converges to the true one.** If every population maximizer names the group
`u₀`, then every empirical maximizer names `u₀` with probability tending to `1`. -/
theorem tendsto_prob_group [Finite F] [Nonempty F] {q : Z → ℝ} (hq : IsProbabilityVector q)
    {h : F → Z → ℝ} (hh : ∀ e z, h e z ∈ Set.Icc (0 : ℝ) 1) (group : F → U) {u₀ : U}
    (true_group : ∀ e, IsBest (populationValue q h) e → group e = u₀) :
    Tendsto (fun n => roundProb q n fun zs =>
      ∀ e, IsBest (empiricalValue h zs) e → group e = u₀) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_prob_best_isBest hq hh) tendsto_const_nhds
    (fun _ => roundProb_mono hq fun _ all e best => true_group e (all e best))
    fun _ => roundProb_le_one hq _

end LeanInterp.DifferentialTreatment.Consistency
