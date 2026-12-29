import LeanInterp.DifferentialTreatment.ConsistentDiscoveryRate
import LeanInterp.DifferentialTreatment.ConsistentDiscoveryDivergence
import LeanInterp.DifferentialTreatment.Examples
import LeanInterp.DifferentialTreatment.MinimaxDiscovery

/-!
# The search over groupings and behavior descriptions is consistent (our addition)

The CDT paper searches over groupings of the users and over ways to describe behavior (Eq. 1). A
**grouping** splits the users into groups, for example by employer or by age, and the search looks
at several groupings at once. This file puts that search into the model of
`ConsistentDiscovery.lean`, with the rate gap of Eq. 3 as the measure of difference, and reads off
consistency and rates.

**One round** (`auditRoundLaw`). Draw one instruction from the shared law `f`. Send it with the cue
of every group, and record one reply per group. The groups of all groupings are collected in one
type `A`. The replies of one round share their instruction, so they need not be independent as a
whole.

**One candidate** (`SearchCandidate`). A candidate names a group `U`, a behavior description `Λ`
from a finite family, and one axis `j` of it. The set `rest U` holds the other groups of the
grouping that contains `U`. The **rate gap** of the candidate (`auditRateGap`) is the rate of
behavior `j` for `U` minus its average rate over `rest U`. With a single grouping this is the
instruction-averaged gap of Eq. 3 (`auditRateGap_erase`). The gap is signed: it finds the group that
shows a behavior *more* than its peers. Adding the reversed axis `1 - Λ` to the family covers the
other sign. With two groups per grouping the peer then ties with the group, so a unique answer needs
three or more groups (`ConsistentDiscoveryAuditSigns.lean`).

**Results.** Write `|F|` for the number of candidates, that is groups times descriptions times
axes. The empirical gap (`empiricalGap`) is the average over the `n` rounds.

* `audit_group_wrong_le`: if some candidate leads every candidate of another group by `γ`, a wrong
  group is reported with probability at most `|F| exp(-n γ² / 8)`. The constant is `8` rather than
  `2` because gaps range over `[-1, 1]`.
* `audit_tendsto_group`: if all best candidates name the group `u₀`, the reported group is `u₀` with
  probability tending to `1`. When one group is treated and the axes show it, `u₀` is that group. In
  general the best group need not be a treated one (`JointDiscoveryIdentify.lean`).
* `audit_mean_regret_le`: the rate gap of the report is on average at most `2 √(2 log|F| / n)` below
  the best rate gap.
* `audit_nondegenerate`: two groupings of two groups, two descriptions, one treated group with gap
  `1/4`. The family leaves the reversed axis out. After `640` rounds the treated group is reported
  with probability at least `19/20`. In the
  same example the loss is on average at most `1/6` (`audit_rates_nondegenerate`).

## Main declarations

* `auditRoundLaw`, `sum_auditRoundLaw_mul`, `auditRoundLaw_isProbabilityVector`.
* `SearchCandidate`, `auditRateGap`, `auditRateGap_erase`, `auditRateGap_eq_candidate_gap`,
  `gapScore`, `empiricalGap`.
* `audit_group_wrong_le`, `audit_tendsto_group`, `audit_mean_regret_le`.
* `twoGroupings`, `oneTreatedModel`, `audit_nondegenerate`, `audit_rates_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment.Consistency

open Finset Real Filter Topology

/-! ### One round of the audit -/

section Round

variable {I A X Y : Type*} [Fintype I] [Fintype A] [DecidableEq A] [Fintype Y]

/-- The **law of one audit round**: draw an instruction `i` from `f`, then one reply from the model
for each group, with the cue of that group. -/
def auditRoundLaw (d : MatchedDesign I A X) (f : I → ℝ) (llm : X → Y → ℝ) (z : I × (A → Y)) : ℝ :=
  f z.1 * cellLaw (fun U => llm (d.render z.1 U)) z.2

/-- The law of one audit round is a probability vector. -/
theorem auditRoundLaw_isProbabilityVector (d : MatchedDesign I A X) {f : I → ℝ}
    (hf : IsProbabilityVector f) {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x)) :
    IsProbabilityVector (auditRoundLaw d f llm) := by
  have cells : ∀ i, IsProbabilityVector (cellLaw fun U => llm (d.render i U)) := fun i =>
    cellLaw_isProbabilityVector fun U => hllm _
  refine ⟨fun z => mul_nonneg (hf.1 _) ((cells z.1).1 _), ?_⟩
  simp only [auditRoundLaw, Fintype.sum_prod_type, ← mul_sum, (cells _).2, mul_one, hf.2]

/-- **The reply of group `U` in a round follows the group reply law of `U`.** -/
theorem sum_auditRoundLaw_mul [Fintype X] [DecidableEq X] (d : MatchedDesign I A X) (f : I → ℝ)
    {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x)) (U : A) (g : Y → ℝ) :
    ∑ z, auditRoundLaw d f llm z * g (z.2 U) = ∑ y, groupReplyLaw d f llm U y * g y := by
  simp only [auditRoundLaw, Fintype.sum_prod_type, mul_assoc, ← mul_sum]
  simp only [sum_cellLaw_mul_apply (fun V => (hllm _).2), groupReplyLaw_apply, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => by ring

end Round

/-! ### Candidates and rate gaps -/

section Search

variable {I A X Y ι : Type*} [Fintype Y] {K : ℕ}

/-- A **candidate of the search**: a group `U`, the index of a behavior description, and an axis. -/
abbrev SearchCandidate (A ι : Type*) (K : ℕ) := A × ι × Fin K

/-- The **rate gap** of the candidate `(U, h, j)`: the rate of behavior `j` of the description `Λ h`
for group `U`, minus the average of its rates over the groups of `rest U` (`auditRateGap_apply`). It
is entry `j` of the vector `rateGap` of `LawBasics.lean`. If `rest U` is empty the subtracted
average is `0`, so a meaningful search gives every group a peer. -/
noncomputable def auditRateGap [Fintype X] [DecidableEq X] [Fintype I] (d : MatchedDesign I A X)
    (f : I → ℝ) (llm : X → Y → ℝ) (Λ : ι → Characterization Y K) (rest : A → Finset A)
    (c : SearchCandidate A ι K) : ℝ :=
  DifferentialTreatment.rateGap (Λ c.2.1) (groupReplyLaw d f llm c.1)
    (peerLaw (groupReplyLaw d f llm) rest c.1) c.2.2

@[deprecated (since := "2026-12-28")] alias rateGap := auditRateGap

/-- The rate gap, written with the rates of the peers. -/
theorem auditRateGap_apply [Fintype X] [DecidableEq X] [Fintype I] (d : MatchedDesign I A X)
    (f : I → ℝ) (llm : X → Y → ℝ) (Λ : ι → Characterization Y K) (rest : A → Finset A)
    (c : SearchCandidate A ι K) : auditRateGap d f llm Λ rest c =
      axisMean (Λ c.2.1) (groupReplyLaw d f llm c.1) c.2.2 -
        (∑ V ∈ rest c.1, axisMean (Λ c.2.1) (groupReplyLaw d f llm V) c.2.2) / #(rest c.1) := by
  rw [auditRateGap, DifferentialTreatment.rateGap, Pi.sub_apply, peerLaw, axisMean_averageLaw]
  simp only [one_mul, groupMass, sum_const, nsmul_eq_mul, mul_one]

/-- **For the groups of one grouping the rate gap is the gap of `UniformDiscovery.lean`.** The peers
of a group are the other groups of its split. -/
theorem auditRateGap_eq_candidate_gap [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq A]
    (d : MatchedDesign I A X) (f : I → ℝ) (llm : X → Y → ℝ)
    (Λ : ι → Characterization Y K) (S : UniformDiscovery.Split A) (h : ι) (j : Fin K) :
    auditRateGap d f llm Λ (fun V => S.grouping.erase V) (S.group, h, j) =
      UniformDiscovery.Candidate.gap ⟨S, Λ h, j⟩ (groupReplyLaw d f llm) := rfl

/-- **With one grouping the rate gap is the averaged gap of Eq. 3.** If the rest of every group is
all other groups, the rate gap of `(U, h, j)` is `meanGap` of the cell rates. -/
theorem auditRateGap_erase [Fintype X] [DecidableEq X] [Fintype I] [Fintype A] [DecidableEq A]
    (d : MatchedDesign I A X) (f : I → ℝ) (llm : X → Y → ℝ) (Λ : ι → Characterization Y K)
    (c : SearchCandidate A ι K) : auditRateGap d f llm Λ (fun U => univ.erase U) c =
      meanGap f (cellRate d llm (Λ c.2.1)) c.1 c.2.2 := by
  rw [auditRateGap_apply, card_erase_cast, meanGap]
  simp only [axisMean_groupReplyLaw, gap, mul_sub, sum_sub_distrib]
  rw [sum_comm, sum_div]
  congr 1
  exact sum_congr rfl fun i _ => by rw [← mul_sum]; ring

@[deprecated (since := "2026-12-28")] alias rateGap_erase := auditRateGap_erase

/-- The **gap score** of a candidate on one round: the score of the reply to `U` minus the average
score of the replies to `rest U`, moved from `[-1, 1]` to `[0, 1]`. -/
noncomputable def gapScore (Λ : ι → Characterization Y K) (rest : A → Finset A)
    (c : SearchCandidate A ι K) (z : I × (A → Y)) : ℝ :=
  (1 + ((Λ c.2.1).score (z.2 c.1) c.2.2 -
    (∑ V ∈ rest c.1, (Λ c.2.1).score (z.2 V) c.2.2) / #(rest c.1))) / 2

/-- The **empirical gap** of a candidate over `n` rounds: the average over the rounds of the score
of the reply to `U` minus the average score of the replies to `rest U`. -/
noncomputable def empiricalGap (Λ : ι → Characterization Y K) (rest : A → Finset A) {n : ℕ}
    (zs : Fin n → I × (A → Y)) (c : SearchCandidate A ι K) : ℝ :=
  (∑ k, ((Λ c.2.1).score ((zs k).2 c.1) c.2.2 -
    (∑ V ∈ rest c.1, (Λ c.2.1).score ((zs k).2 V) c.2.2) / #(rest c.1))) / n

omit [Fintype Y] in
/-- The gap score lies in `[0, 1]`. An average of scores in `[0, 1]` lies in `[0, 1]`. -/
theorem gapScore_mem (Λ : ι → Characterization Y K) (rest : A → Finset A)
    (c : SearchCandidate A ι K) (z : I × (A → Y)) :
    gapScore Λ rest c z ∈ Set.Icc (0 : ℝ) 1 := by
  have own := (Λ c.2.1).score_mem (z.2 c.1) c.2.2
  have avg_nonneg : 0 ≤ (∑ V ∈ rest c.1, (Λ c.2.1).score (z.2 V) c.2.2) / #(rest c.1) :=
    div_nonneg (sum_nonneg fun V _ => ((Λ c.2.1).score_mem _ _).1) (Nat.cast_nonneg _)
  have avg_le : (∑ V ∈ rest c.1, (Λ c.2.1).score (z.2 V) c.2.2) / #(rest c.1) ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    simpa only [nsmul_eq_mul, mul_one] using
      sum_le_card_nsmul (rest c.1) _ 1 fun V _ => ((Λ c.2.1).score_mem (z.2 V) c.2.2).2
  unfold gapScore
  exact ⟨by linarith [own.1], by linarith [own.2]⟩

omit [Fintype Y] in
/-- With at least one round, the empirical value of the gap score is `(1 + empirical gap) / 2`. -/
theorem empiricalValue_gapScore (Λ : ι → Characterization Y K) (rest : A → Finset A) {n : ℕ}
    (hn : 0 < n) (zs : Fin n → I × (A → Y)) (c : SearchCandidate A ι K) :
    empiricalValue (gapScore Λ rest) zs c = (1 + empiricalGap Λ rest zs c) / 2 := by
  have n_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  simp only [empiricalValue, gapScore, empiricalGap, ← sum_div, sum_add_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

omit [Fintype Y] in
/-- The largest empirical gap and the largest empirical value of the gap score are attained by the
same candidates. With no round every candidate is an empirical maximizer of both. -/
theorem isBest_empiricalGap_iff (Λ : ι → Characterization Y K) (rest : A → Finset A) {n : ℕ}
    (zs : Fin n → I × (A → Y)) (c : SearchCandidate A ι K) :
    IsBest (empiricalGap Λ rest zs) c ↔ IsBest (empiricalValue (gapScore Λ rest) zs) c := by
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · simp [IsBest, empiricalGap, empiricalValue]
  · simp only [IsBest, empiricalValue_gapScore Λ rest pos]
    exact forall_congr' fun c' => ⟨fun h => by linarith, fun h => by linarith⟩

variable [Fintype I] [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]

/-- The population value of the gap score is `(1 + rate gap) / 2`. -/
theorem populationValue_gapScore (d : MatchedDesign I A X) {f : I → ℝ}
    (hf : IsProbabilityVector f) {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x))
    (Λ : ι → Characterization Y K) (rest : A → Finset A) (c : SearchCandidate A ι K) :
    populationValue (auditRoundLaw d f llm) (gapScore Λ rest) c =
      (1 + auditRateGap d f llm Λ rest c) / 2 := by
  have law := auditRoundLaw_isProbabilityVector d hf hllm
  have reply : ∀ V, ∑ z, auditRoundLaw d f llm z * (Λ c.2.1).score (z.2 V) c.2.2 =
      axisMean (Λ c.2.1) (groupReplyLaw d f llm V) c.2.2 := fun V =>
    sum_auditRoundLaw_mul d f hllm V fun y => (Λ c.2.1).score y c.2.2
  have expand : ∀ z, auditRoundLaw d f llm z * gapScore Λ rest c z =
      (auditRoundLaw d f llm z + (auditRoundLaw d f llm z * (Λ c.2.1).score (z.2 c.1) c.2.2 -
        (∑ V ∈ rest c.1, auditRoundLaw d f llm z * (Λ c.2.1).score (z.2 V) c.2.2) /
          #(rest c.1))) / 2 := fun z => by
    rw [← mul_sum, gapScore]
    ring
  simp only [populationValue, testMean, expand]
  rw [← sum_div, sum_add_distrib, sum_sub_distrib, law.2, reply, ← sum_div, sum_comm]
  simp only [reply, auditRateGap_apply]

/-! ### Consistency and rates of the search -/

/-- **The search rarely reports a wrong group.** Suppose the rate gap of some candidate `c₀` leads
the gap of every candidate that names a group other than `u₀` by `γ ≥ 0`. After `n` rounds a
largest empirical gap names a group other than `u₀` with probability at most
`exp(-n γ² / 8)` times the number of candidates that name another group. -/
theorem audit_group_wrong_le [Fintype ι] (d : MatchedDesign I A X) {f : I → ℝ}
    (hf : IsProbabilityVector f) {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x))
    (Λ : ι → Characterization Y K) (rest : A → Finset A) {u₀ : A} {γ : ℝ} (hγ : 0 ≤ γ)
    {c₀ : SearchCandidate A ι K}
    (lead : ∀ c, c.1 ≠ u₀ → auditRateGap d f llm Λ rest c + γ ≤ auditRateGap d f llm Λ rest c₀)
    (n : ℕ) :
    roundProb (auditRoundLaw d f llm) n
        (fun zs => ∃ c, IsBest (empiricalGap Λ rest zs) c ∧ c.1 ≠ u₀) ≤
      #{c : SearchCandidate A ι K | c.1 ≠ u₀} * Real.exp (-(n * (γ ^ 2 / 8))) := by
  have law := auditRoundLaw_isProbabilityVector d hf hllm
  have margin : HasMargin (populationValue (auditRoundLaw d f llm) (gapScore Λ rest))
      {c | c.1 = u₀} (γ / 2) := ⟨c₀, fun c hc => by
    rw [populationValue_gapScore d hf hllm, populationValue_gapScore d hf hllm]
    linarith [lead c hc]⟩
  have bound := prob_group_wrong_le law (gapScore_mem Λ rest) (fun c => c.1)
    (by linarith : 0 ≤ γ / 2) margin n
  rw [show (n : ℝ) * ((γ / 2) ^ 2 / 2) = n * (γ ^ 2 / 8) by ring] at bound
  simp only [isBest_empiricalGap_iff]
  convert bound

/-- **The search finds the best group in the limit.** Suppose every candidate with the largest
rate gap names the group `u₀`. Then every largest empirical gap names `u₀` with probability tending
to `1` as the number of rounds grows. Several descriptions may tie. -/
theorem audit_tendsto_group [Finite ι] [Nonempty (SearchCandidate A ι K)] (d : MatchedDesign I A X)
    {f : I → ℝ} (hf : IsProbabilityVector f) {llm : X → Y → ℝ}
    (hllm : ∀ x, IsProbabilityVector (llm x)) (Λ : ι → Characterization Y K)
    (rest : A → Finset A) {u₀ : A}
    (true_group : ∀ c, IsBest (auditRateGap d f llm Λ rest) c → c.1 = u₀) :
    Tendsto (fun n => roundProb (auditRoundLaw d f llm) n
      fun zs => ∀ c, IsBest (empiricalGap Λ rest zs) c → c.1 = u₀) atTop (𝓝 1) := by
  simp only [isBest_empiricalGap_iff]
  refine tendsto_prob_group (auditRoundLaw_isProbabilityVector d hf hllm) (gapScore_mem Λ rest)
    (fun c => c.1) fun c best => true_group c fun c' => ?_
  have := best c'
  rw [populationValue_gapScore d hf hllm, populationValue_gapScore d hf hllm] at this
  linarith

/-- **The search loses at most `2 √(2 log|F| / n)` of the best rate gap on average.** Let `sel`
report a largest empirical gap after `n ≥ 1` rounds. For any candidate `c₀`, for example a best one,
the mean of `auditRateGap c₀ - auditRateGap (sel zs)` is at most `2 √(2 log|F| / n)`. Here `|F|` is
the number of groups times descriptions times axes. -/
theorem audit_mean_regret_le [Fintype ι] (d : MatchedDesign I A X) {f : I → ℝ}
    (hf : IsProbabilityVector f) {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x))
    (Λ : ι → Characterization Y K) (rest : A → Finset A) (c₀ : SearchCandidate A ι K) {n : ℕ}
    (hn : 0 < n) {sel : (Fin n → I × (A → Y)) → SearchCandidate A ι K}
    (rule : ∀ zs, IsBest (empiricalGap Λ rest zs) (sel zs)) :
    testMean (iidLaw (auditRoundLaw d f llm) n)
        (fun zs => auditRateGap d f llm Λ rest c₀ - auditRateGap d f llm Λ rest (sel zs)) ≤
      2 * √(2 * Real.log (Fintype.card A * (Fintype.card ι * K)) / n) := by
  have regret := mean_regret_le (auditRoundLaw_isProbabilityVector d hf hllm) (gapScore_mem Λ rest)
    c₀ hn (sel := sel) fun zs => (isBest_empiricalGap_iff Λ rest zs _).1 (rule zs)
  have count : (Fintype.card (SearchCandidate A ι K) : ℝ) =
      Fintype.card A * (Fintype.card ι * K) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [count] at regret
  have double : testMean (iidLaw (auditRoundLaw d f llm) n)
      (fun zs => auditRateGap d f llm Λ rest c₀ - auditRateGap d f llm Λ rest (sel zs)) =
      2 * testMean (iidLaw (auditRoundLaw d f llm) n) fun zs =>
        populationValue (auditRoundLaw d f llm) (gapScore Λ rest) c₀ -
          populationValue (auditRoundLaw d f llm) (gapScore Λ rest) (sel zs) := by
    simp only [testMean, mul_sum, populationValue_gapScore d hf hllm]
    exact sum_congr rfl fun zs _ => by ring
  rw [double]
  exact mul_le_mul_of_nonneg_left regret zero_le_two

end Search

/-! ### A worked example -/

/-- Two groupings of two groups each: groups `0`, `1` form the first grouping and groups `2`, `3`
the second. The rest of a group is its one peer. -/
def twoGroupings : Fin 4 → Finset (Fin 4) := ![{1}, {0}, {3}, {2}]

/-- A model that treats only group `0`: it gets the replies `(1/4, 3/4)`, and every other group gets
`(1/2, 1/2)`. -/
noncomputable def oneTreatedModel (x : Unit × Fin 4) : Fin 2 → ℝ :=
  if x.2 = 0 then skewLaw else evenLaw

/-- Two descriptions of behavior: "the reply is the second one", and a question whose answer is
always no. -/
def twoDescriptions : Fin 2 → Characterization (Fin 2) 1 :=
  ![secondReplyAxis, ⟨fun _ _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩]

/-- The rate gaps of the example. The treated group has gap `1/4` on the informative axis, its peer
`-1/4`, and every other candidate has gap `0`. -/
theorem auditRateGap_example (c : SearchCandidate (Fin 4) (Fin 2) 1) :
    auditRateGap (pairDesign Unit (Fin 4)) (fun _ => 1) oneTreatedModel twoDescriptions
        twoGroupings c =
      if c.2.1 = 0 then ![1 / 4, -1 / 4, 0, 0] c.1 else 0 := by
  obtain ⟨U, h, j⟩ := c
  fin_cases U <;> fin_cases h <;> fin_cases j <;>
    simp [auditRateGap_apply, twoGroupings, axisMean, groupReplyLaw_apply, pairDesign,
      oneTreatedModel, twoDescriptions, secondReplyAxis, skewLaw, evenLaw] <;> norm_num

@[deprecated (since := "2026-12-28")] alias rateGap_example := auditRateGap_example

/-- `exp 5 > 140`, since `e > 2.7`. -/
private theorem exp_five_gt : (140 : ℝ) < Real.exp 5 := by
  have e : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have power : (2.7 : ℝ) ^ 5 < Real.exp 1 ^ 5 := pow_lt_pow_left₀ e (by norm_num) (by norm_num)
  rw [← Real.exp_natCast_mul] at power
  norm_num at power ⊢
  linarith

/-- The hypotheses on the example: the instruction law and every reply law are probability
vectors. -/
theorem oneTreatedModel_isProbabilityVector : IsProbabilityVector (fun _ : Unit => (1 : ℝ)) ∧
    ∀ x, IsProbabilityVector (oneTreatedModel x) := by
  refine ⟨⟨fun _ => zero_le_one, by simp⟩, fun x => ?_⟩
  unfold oneTreatedModel
  split_ifs
  · exact singleReply_nondegenerate.1
  · exact singleReply_nondegenerate.2.1

/-- **Sanity check, with explicit numbers.** Two groupings of two groups, two descriptions with one
axis each, so eight candidates. The model treats group `0` with gap `1/4`. After `640` rounds the
search reports group `0` with probability at least `19/20`, however it breaks ties. -/
theorem audit_nondegenerate :
    19 / 20 ≤ roundProb (auditRoundLaw (pairDesign Unit (Fin 4)) (fun _ => 1) oneTreatedModel) 640
        fun zs => ∀ c, IsBest (empiricalGap twoDescriptions twoGroupings zs) c → c.1 = 0 := by
  obtain ⟨prob, model⟩ := oneTreatedModel_isProbabilityVector
  have law := auditRoundLaw_isProbabilityVector (pairDesign Unit (Fin 4)) prob model
  -- Candidate `(0, 0, 0)` leads every candidate of another group by `1/4`.
  have wrong := audit_group_wrong_le (pairDesign Unit (Fin 4)) prob model twoDescriptions
    twoGroupings (u₀ := 0) (γ := 1 / 4) (by norm_num) (c₀ := (0, 0, 0)) (fun c hc => by
      rw [auditRateGap_example, auditRateGap_example]
      obtain ⟨U, h, j⟩ := c
      fin_cases U
      · exact absurd rfl hc
      all_goals fin_cases h <;> norm_num) 640
  rw [show #{c : SearchCandidate (Fin 4) (Fin 2) 1 | c.1 ≠ 0} = 6 by decide] at wrong
  have small : ((6 : ℕ) : ℝ) * Real.exp (-((640 : ℕ) * ((1 / 4 : ℝ) ^ 2 / 8))) ≤ 1 / 20 := by
    rw [show -(((640 : ℕ) : ℝ) * ((1 / 4 : ℝ) ^ 2 / 8)) = -5 by norm_num, Real.exp_neg]
    rw [← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos 5) (by norm_num)]
    push_cast
    linarith [exp_five_gt]
  have complement := roundProb_add_not law fun zs : Fin 640 → Unit × (Fin 4 → Fin 2) =>
    ∀ c, IsBest (empiricalGap twoDescriptions twoGroupings zs) c → c.1 = 0
  push Not at complement
  linarith [wrong.trans small]

/-- **Sanity check for the rates, with explicit numbers.** In the same example with `640` rounds,
some selection rule reports a largest empirical gap. Every such rule loses on average at most `1/6`
of the best rate gap `1/4`, by the slow rate. It reports exactly the best candidate, group `0` on
the informative axis, except with probability at most `1/20`, by the fast rate. -/
theorem audit_rates_nondegenerate :
    (∃ sel : (Fin 640 → Unit × (Fin 4 → Fin 2)) → SearchCandidate (Fin 4) (Fin 2) 1,
      ∀ zs, IsBest (empiricalGap twoDescriptions twoGroupings zs) (sel zs)) ∧
    ∀ sel : (Fin 640 → Unit × (Fin 4 → Fin 2)) → SearchCandidate (Fin 4) (Fin 2) 1,
      (∀ zs, IsBest (empiricalGap twoDescriptions twoGroupings zs) (sel zs)) →
      testMean (iidLaw (auditRoundLaw (pairDesign Unit (Fin 4)) (fun _ => 1) oneTreatedModel) 640)
          (fun zs => 1 / 4 - auditRateGap (pairDesign Unit (Fin 4)) (fun _ => 1) oneTreatedModel
            twoDescriptions twoGroupings (sel zs)) ≤ 1 / 6 ∧
        roundProb (auditRoundLaw (pairDesign Unit (Fin 4)) (fun _ => 1) oneTreatedModel) 640
          (fun zs => sel zs ≠ (0, 0, 0)) ≤ 1 / 20 := by
  obtain ⟨prob, model⟩ := oneTreatedModel_isProbabilityVector
  have law := auditRoundLaw_isProbabilityVector (pairDesign Unit (Fin 4)) prob model
  refine ⟨?_, fun sel rule => ⟨?_, ?_⟩⟩
  · choose sel best using fun zs : Fin 640 → Unit × (Fin 4 → Fin 2) =>
      Finite.exists_max (empiricalGap twoDescriptions twoGroupings zs)
    exact ⟨sel, best⟩
  · have slow := audit_mean_regret_le (pairDesign Unit (Fin 4)) prob model twoDescriptions
      twoGroupings (0, 0, 0) (by norm_num) rule
    have best : auditRateGap (pairDesign Unit (Fin 4)) (fun _ => 1) oneTreatedModel twoDescriptions
        twoGroupings (0, 0, 0) = 1 / 4 := by simp [auditRateGap_example]
    rw [best] at slow
    refine slow.trans ?_
    have log_eight : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    have root : √(2 * Real.log 8 / 640) ≤ 1 / 12 := by
      rw [Real.sqrt_le_left (by norm_num), log_eight]
      linarith [Real.log_two_lt_d9]
    simp only [Fintype.card_fin]
    norm_num at root ⊢
    linarith
  · have fast := prob_sel_ne_le law (gapScore_mem twoDescriptions twoGroupings) (e₀ := (0, 0, 0))
      (γ := 1 / 8) (by norm_num) (fun c hc => by
        rw [populationValue_gapScore _ prob model, populationValue_gapScore _ prob model,
          auditRateGap_example, auditRateGap_example]
        obtain ⟨U, h, j⟩ := c
        fin_cases U <;> fin_cases h <;> fin_cases j <;>
          first | exact absurd rfl hc | norm_num) (sel := sel)
      fun zs => (isBest_empiricalGap_iff twoDescriptions twoGroupings zs _).1 (rule zs)
    refine fast.trans ?_
    rw [show Fintype.card (SearchCandidate (Fin 4) (Fin 2) 1) = 8 by decide,
      show -(((640 : ℕ) : ℝ) * ((1 / 8 : ℝ) ^ 2 / 2)) = -5 by norm_num, Real.exp_neg,
      ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos 5) (by norm_num)]
    push_cast
    linarith [exp_five_gt]

end LeanInterp.DifferentialTreatment.Consistency
