import LeanInterp.DifferentialTreatment.ConsistentDiscovery
import LeanInterp.DifferentialTreatment.MinimaxDiscovery
import LeanInterp.DifferentialTreatment.Discovery
import LeanInterp.DifferentialTreatment.Examples
import LeanInterp.DifferentialTreatment.UniformDiscovery

/-!
# Discovery with a general divergence is consistent (our addition to CDT, Eq. 1)

Eq. 1 compares the behavior laws of a group `U` and of the rest under a divergence `D`. The auditor
does not know these laws. The natural estimate is the **plug-in** objective: replace each reply law
by the empirical law of the sampled replies, and apply `D`. Unlike a rate gap, the plug-in objective
is not an average of scores, so `ConsistentDiscovery.lean` does not apply directly.

**Model.** One round of sampling is an outcome `z` of a finite type `Z` with law `q`. A **readout**
`r : Z → Y` picks one reply from the round, for example the reply of group `U`. Its law is
`roundLaw q r`, and `empiricalLaw r zs` is the share of the `n` rounds that show each reply. A
candidate has two readouts, one for the group and one for the rest, and a behavior description `Λ`
(`DivergenceCandidate`).

**Results.**

* **Laws are learned** (`prob_mean_deviation_le`, `tendsto_prob_law_deviation`). Each single entry
  of an empirical law is within `s` of the truth, except with probability at most `2 exp(-2 n s²)`.
  All entries together converge in probability.
* **Consistency for every continuous divergence** (`tendsto_prob_plugin_isBest`). Suppose the
  objective of each candidate is continuous at the true pair of laws. Then every plug-in maximizer
  is a population maximizer with probability tending to `1`.
* **Eq. 1 itself** (`search_tendsto_isBest`). The auditor draws, for each group `U` of any of the
  groupings, replies from the law of `U` and from the law of its peers, and searches over all
  pairs `(U, Λ)`. The search finds a solution of Eq. 1 in the limit.
* **Continuity is needed** (`plugin_inconsistent_of_discontinuous`). The divergence that only asks
  whether two laws differ lets a wrong candidate attain the largest estimate with probability `1` at
  every odd number of rounds. So the conclusion of the consistency theorem fails there with
  probability `1` (`plugin_consistency_fails`). The right candidate ties with the wrong one unless
  its group and its rest give the same reply in every round. So only the claim that every maximizer
  is right fails.

`ConsistentDiscoveryTV.lean` shows that total variation meets the continuity hypothesis, and gives
an explicit rate for it. `ConsistentDiscoveryKL.lean` does the same for KL divergence at positive
laws, without a rate.

**Known results.** This is the consistency argument for a maximizer over a finite set, with the
continuous mapping theorem for the plug-in values. The textbook version for M-estimators (van der
Vaart, *Asymptotic Statistics*, 1998, Theorem 5.7) covers infinite sets and assumes a maximum that
is well separated from the rest. On a finite set we need no such assumption.

## Main declarations

* `roundLaw`, `empiricalLaw`, `DivergenceCandidate`, `populationObjective`, `pluginObjective`.
* `prob_mean_deviation_le`, `tendsto_prob_law_deviation`, `mem_of_isBest_of_close`.
* `tendsto_prob_plugin_isBest`.
* `peerLaw`, `peerLaw_groupReplyLaw`, `armLaw`, `roundLaw_cellLaw`, `searchCandidate`,
  `search_tendsto_isBest`.
* `differDivergence`, `plugin_inconsistent_of_discontinuous`, `plugin_consistency_fails`.
-/

namespace LeanInterp.DifferentialTreatment.Consistency

open Finset Real Filter Topology

variable {Z Y F : Type*} [Fintype Z] {K : ℕ}

/-! ### Laws of a readout -/

section Readout

variable {S : Type*} [DecidableEq S]

/-- The **law of a readout** `r`: the probability that a round drawn from `q` shows the value
`s`. -/
def roundLaw (q : Z → ℝ) (r : Z → S) (s : S) : ℝ := ∑ z, q z * if r z = s then 1 else 0

omit [Fintype Z] in
/-- The **empirical law of a readout** over `n` rounds: the share of rounds that show each value. It
is `sampleLaw` of `LawBasics.lean` for the values that the rounds show. -/
noncomputable abbrev empiricalLaw (r : Z → S) {n : ℕ} (zs : Fin n → Z) : S → ℝ :=
  sampleLaw fun k => r (zs k)

/-- Averaging over the law of a readout is averaging over rounds. -/
theorem sum_roundLaw_mul [Fintype S] (q : Z → ℝ) (r : Z → S) (g : S → ℝ) :
    ∑ s, roundLaw q r s * g s = ∑ z, q z * g (r z) := by
  simp only [roundLaw, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp [ite_mul]

/-- The law of a readout is a probability vector. -/
theorem roundLaw_isProbabilityVector [Fintype S] {q : Z → ℝ} (hq : IsProbabilityVector q)
    (r : Z → S) : IsProbabilityVector (roundLaw q r) := by
  refine ⟨fun s => sum_nonneg fun z _ => mul_nonneg (hq.1 z) (by split_ifs <;> norm_num), ?_⟩
  have total := sum_roundLaw_mul q r fun _ => 1
  simpa only [mul_one, hq.2] using total

end Readout

/-! ### Averages of rounds concentrate -/

/-- **An average over rounds is close to its mean.** For a `[0, 1]` score `g`, the average over `n`
rounds is `s ≥ 0` or more away from the mean with probability at most `2 exp(-2 n s²)`. This is the
two-sided Hoeffding inequality. -/
theorem prob_mean_deviation_le {q : Z → ℝ} (hq : IsProbabilityVector q) {g : Z → ℝ}
    (hg : ∀ z, g z ∈ Set.Icc (0 : ℝ) 1) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    roundProb q n (fun zs => s ≤ |(∑ k, g (zs k)) / n - testMean q g|) ≤
      2 * Real.exp (-(n * (2 * s ^ 2))) := by
  have exponent : Real.exp (-2 * n * s ^ 2) = Real.exp (-(n * (2 * s ^ 2))) := by
    congr 1
    ring
  have up := testMean_iidLaw_sumAtLeast_le hq hg hs n
  have down := testMean_iidLaw_sumAtMost_le hq hg hs n
  rw [exponent] at up down
  have indicator_nonneg : ∀ zs : Fin n → Z,
      0 ≤ sumAtLeast g (n * (testMean q g + s)) zs + sumAtMost g (n * (testMean q g - s)) zs :=
    fun zs => by
      unfold sumAtLeast sumAtMost
      split_ifs <;> norm_num
  have cover : ∀ zs : Fin n → Z, s ≤ |(∑ k, g (zs k)) / n - testMean q g| →
      1 ≤ sumAtLeast g (n * (testMean q g + s)) zs + sumAtMost g (n * (testMean q g - s)) zs :=
    fun zs far => by
      rcases Nat.eq_zero_or_pos n with rfl | pos
      · simp [sumAtLeast, sumAtMost]
      · have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 pos
        rcases le_abs.1 far with high | low
        · have reach : (n : ℝ) * (testMean q g + s) ≤ ∑ k, g (zs k) := by
            rw [mul_comm, ← le_div_iff₀ n_pos]
            linarith
          have other : 0 ≤ sumAtMost g (n * (testMean q g - s)) zs := by
            unfold sumAtMost
            split_ifs <;> norm_num
          rw [sumAtLeast, ite_eq_left reach]
          linarith
        · have fall : ∑ k, g (zs k) ≤ n * (testMean q g - s) := by
            rw [mul_comm, ← div_le_iff₀ n_pos]
            linarith
          have other : 0 ≤ sumAtLeast g (n * (testMean q g + s)) zs := by
            unfold sumAtLeast
            split_ifs <;> norm_num
          rw [sumAtMost, ite_eq_left fall]
          linarith
  refine (roundProb_le_testMean hq indicator_nonneg cover).trans ?_
  have split : testMean (iidLaw q n) (fun zs => sumAtLeast g (n * (testMean q g + s)) zs +
      sumAtMost g (n * (testMean q g - s)) zs) =
      testMean (iidLaw q n) (sumAtLeast g (n * (testMean q g + s))) +
        testMean (iidLaw q n) (sumAtMost g (n * (testMean q g - s))) := by
    simp only [testMean, mul_add, sum_add_distrib]
  rw [split]
  linarith

/-- **Empirical laws converge, entry by entry.** For a finite family of readouts and any `s > 0`,
the probability that some entry of some empirical law is `s` or more away from the true entry tends
to `0`. -/
theorem tendsto_prob_law_deviation [Finite Y] [DecidableEq Y] {ι : Type*} [Finite ι] {q : Z → ℝ}
    (hq : IsProbabilityVector q) (r : ι → Z → Y) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n => roundProb q n fun zs =>
      ∃ i, ∃ y, s ≤ |empiricalLaw (r i) zs y - roundLaw q (r i) y|) atTop (𝓝 0) := by
  have _ := Fintype.ofFinite ι
  have _ := Fintype.ofFinite Y
  refine squeeze_zero (fun n => roundProb_nonneg hq _) (fun n => ?_)
    (tendsto_mul_exp_neg (Fintype.card (ι × Y) * 2) (by positivity : 0 < 2 * s ^ 2))
  have cover : ∀ zs : Fin n → Z, (∃ i, ∃ y, s ≤ |empiricalLaw (r i) zs y - roundLaw q (r i) y|) →
      ∃ x ∈ (univ : Finset (ι × Y)),
        s ≤ |(∑ k, if r x.1 (zs k) = x.2 then (1 : ℝ) else 0) / n -
          testMean q fun z => if r x.1 z = x.2 then 1 else 0| := by
    rintro zs ⟨i, y, far⟩
    exact ⟨(i, y), mem_univ _, far⟩
  refine (roundProb_mono hq cover).trans ((roundProb_exists_le hq _ _).trans ?_)
  rw [mul_assoc, ← nsmul_eq_mul, ← card_univ]
  exact sum_le_card_nsmul _ _ _ fun x _ => prob_mean_deviation_le hq
    (g := fun z => if r x.1 z = x.2 then 1 else 0) (fun z => by split_ifs <;> norm_num) hs.le n

/-! ### Plug-in objectives -/

omit [Fintype Z] in
/-- **Close estimates find the best candidates.** If every estimate `V' e` is within `γ / 2` of the
true value `V e` and the set `S` has margin `γ`, every maximizer of the estimates lies in `S`. -/
theorem mem_of_isBest_of_close {V V' : F → ℝ} {S : Set F} {γ : ℝ} (margin : HasMargin V S γ)
    (close : ∀ e, |V' e - V e| < γ / 2) {e : F} (best : IsBest V' e) : e ∈ S := by
  obtain ⟨e₀, lead⟩ := margin
  by_contra outside
  have h₀ := abs_lt.1 (close e₀)
  have h := abs_lt.1 (close e)
  linarith [lead e outside, best e₀, h₀.1, h.2]

/-- A **candidate of Eq. 1 on sampled rounds**: which reply of a round belongs to the group, which
reply belongs to the rest, and how replies are described. -/
structure DivergenceCandidate (Z Y : Type*) (K : ℕ) where
  /-- The reply of the round that comes from the group `U`. -/
  groupReply : Z → Y
  /-- The reply of the round that comes from the rest of the grouping. -/
  restReply : Z → Y
  /-- The behavior description `Λ`. -/
  description : Characterization Y K

variable [Fintype Y] [DecidableEq Y]

/-- The **population objective** of a candidate: the objective of Eq. 1 at the true reply laws. -/
noncomputable def populationObjective (D : LawDivergence K) (q : Z → ℝ)
    (c : DivergenceCandidate Z Y K) : ℝ :=
  discoveryObjective D (roundLaw q c.groupReply) (roundLaw q c.restReply) c.description

omit [Fintype Z] in
/-- The **plug-in objective** of a candidate: the objective of Eq. 1 at the empirical reply laws of
the `n` rounds. -/
noncomputable def pluginObjective (D : LawDivergence K) {n : ℕ} (zs : Fin n → Z)
    (c : DivergenceCandidate Z Y K) : ℝ :=
  discoveryObjective D (empiricalLaw c.groupReply zs) (empiricalLaw c.restReply zs) c.description

/-- **Discovery with a continuous divergence is consistent.** Take a finite nonempty family of
candidates. Suppose the objective of each candidate, as a function of the two reply laws, is
continuous at the true laws. Then the probability that every maximizer of the plug-in objective is a
maximizer of the population objective tends to `1`. We assume no margin and no uniqueness. -/
theorem tendsto_prob_plugin_isBest [Finite F] [Nonempty F] {q : Z → ℝ}
    (hq : IsProbabilityVector q) (D : LawDivergence K) (cand : F → DivergenceCandidate Z Y K)
    (continuous : ∀ e, ContinuousAt
      (fun p : (Y → ℝ) × (Y → ℝ) => discoveryObjective D p.1 p.2 (cand e).description)
      (roundLaw q (cand e).groupReply, roundLaw q (cand e).restReply)) :
    Tendsto (fun n => roundProb q n fun zs =>
      ∀ e, IsBest (fun e' => pluginObjective D zs (cand e')) e →
        IsBest (fun e' => populationObjective D q (cand e')) e) atTop (𝓝 1) := by
  have _ := Fintype.ofFinite F
  obtain ⟨γ, γ_pos, margin⟩ :=
    exists_hasMargin_isBest fun e => populationObjective D q (cand e)
  -- Continuity turns closeness of laws into closeness of objectives, candidate by candidate.
  have radius : ∀ e, ∃ s > 0, ∀ pU pR : Y → ℝ,
      (∀ y, |pU y - roundLaw q (cand e).groupReply y| < s) →
      (∀ y, |pR y - roundLaw q (cand e).restReply y| < s) →
      |discoveryObjective D pU pR (cand e).description - populationObjective D q (cand e)| <
        γ / 2 := fun e => by
    obtain ⟨s, s_pos, near⟩ := Metric.continuousAt_iff.1 (continuous e) (γ / 2) (by linarith)
    refine ⟨s, s_pos, fun pU pR hU hR => ?_⟩
    have dist_lt : dist (pU, pR) (roundLaw q (cand e).groupReply, roundLaw q (cand e).restReply) <
        s := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨(dist_pi_lt_iff s_pos).2 fun y => by simpa only [Real.dist_eq] using hU y,
        (dist_pi_lt_iff s_pos).2 fun y => by simpa only [Real.dist_eq] using hR y⟩
    simpa only [Real.dist_eq, populationObjective] using near dist_lt
  choose s s_pos near using radius
  -- One radius serves all candidates, because there are finitely many.
  obtain ⟨e₁, -, smallest⟩ := exists_min_image univ s univ_nonempty
  set readout : F × Bool → Z → Y := fun x =>
    if x.2 then (cand x.1).groupReply else (cand x.1).restReply
  refine tendsto_one_of_not hq (squeeze_zero (fun n => roundProb_nonneg hq _) (fun n => ?_)
    (tendsto_prob_law_deviation hq readout (s_pos e₁)))
  refine roundProb_mono hq fun zs fail => ?_
  by_contra none
  push Not at none fail
  obtain ⟨e, best, notBest⟩ := fail
  refine notBest (mem_of_isBest_of_close margin (fun e' => ?_) best)
  have le := smallest e' (mem_univ e')
  exact near e' _ _ (fun y => (none (e', true) y).trans_le le)
    fun y => (none (e', false) y).trans_le le

/-! ### Eq. 1 over several groupings -/

section Search

variable {A ι : Type*} [Fintype A] [DecidableEq A]

omit [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A] in
/-- The **law of the peers** of a group: the equal average of the reply laws of the groups in
`rest U`. In a search over groupings `rest U` lists the other groups of the grouping that contains
`U`. The definition allows any set. An empty set gives the zero law, so the theorems below ask for a
peer. -/
noncomputable def peerLaw (law : A → Y → ℝ) (rest : A → Finset A) (U : A) : Y → ℝ :=
  averageLaw (fun _ => 1) law (rest U)

omit [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A] in
/-- The law of the peers, written as a plain average. -/
theorem peerLaw_apply (law : A → Y → ℝ) (rest : A → Finset A) (U : A) (y : Y) :
    peerLaw law rest U y = (∑ V ∈ rest U, law V y) / #(rest U) := averageLaw_one law _ y

omit [DecidableEq Y] [Fintype A] [DecidableEq A] in
/-- The law of a nonempty set of peers is a probability vector. -/
theorem peerLaw_isProbabilityVector {law : A → Y → ℝ} (hlaw : ∀ U, IsProbabilityVector (law U))
    {rest : A → Finset A} {U : A} (some_peer : (rest U).Nonempty) :
    IsProbabilityVector (peerLaw law rest U) :=
  averageLaw_isProbabilityVector (fun _ _ => zero_le_one) (by
    rw [groupMass, sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_pos.2 (card_pos.2 some_peer)) fun V _ => hlaw V

omit [Fintype Y] [DecidableEq Y] [Fintype A] in
/-- For the other groups of a grouping `S`, the law of the peers is the equal average `equalRest`,
by definition. With groups given as sets of prompts this is also `restLaw` with equal weights
(`restLaw_one`). -/
theorem peerLaw_erase_eq_equalRest (S : Finset A) (U : A) (law : A → Y → ℝ) :
    peerLaw law (fun V => S.erase V) U = equalRest S U law := rfl

omit [Fintype Y] [DecidableEq Y] in
/-- **With one grouping the law of the peers is the rest reply law.** If the rest of every group is
all other groups, `peerLaw` of the group reply laws is `restReplyLaw` of `Setting.lean`. -/
theorem peerLaw_groupReplyLaw {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    (d : MatchedDesign I A X) (f : I → ℝ) (llm : X → Y → ℝ) (U : A) :
    peerLaw (groupReplyLaw d f llm) (fun V => univ.erase V) U = restReplyLaw d f llm U := by
  funext y
  rw [restReplyLaw_apply, peerLaw_apply, card_erase_cast]
  ring

@[deprecated (since := "2026-12-28")] alias restLaw := peerLaw
@[deprecated (since := "2026-12-28")]
alias restLaw_isProbabilityVector := peerLaw_isProbabilityVector
@[deprecated (since := "2026-12-28")] alias restLaw_groupReplyLaw := peerLaw_groupReplyLaw

omit [Fintype Y] [DecidableEq Y] [Fintype A] in
/-- Old form of `peerLaw_erase_eq_equalRest`. -/
@[deprecated "use `peerLaw_erase_eq_equalRest`, which needs no membership" (since := "2026-12-28")]
theorem restLaw_erase_eq_pooledRest (S : Finset A) {U : A} (_ : U ∈ S) (law : A → Y → ℝ) :
    peerLaw law (fun V => S.erase V) U = equalRest S U law := rfl

omit [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A] in
/-- The laws of the **arms** of one round: arm `(U, true)` draws a reply to a prompt of group `U`,
and arm `(U, false)` draws a reply to a prompt of its peers. -/
noncomputable def armLaw (law : A → Y → ℝ) (rest : A → Finset A) (b : A × Bool) : Y → ℝ :=
  if b.2 then law b.1 else peerLaw law rest b.1

omit [DecidableEq Y] [Fintype A] [DecidableEq A] in
/-- Every arm draws from a probability vector. -/
theorem armLaw_isProbabilityVector {law : A → Y → ℝ} (hlaw : ∀ U, IsProbabilityVector (law U))
    {rest : A → Finset A} (some_peer : ∀ U, (rest U).Nonempty) (b : A × Bool) :
    IsProbabilityVector (armLaw law rest b) := by
  unfold armLaw
  split_ifs
  · exact hlaw _
  · exact peerLaw_isProbabilityVector hlaw (some_peer _)

@[deprecated (since := "2026-12-28")] alias pooledArmLaw := armLaw
@[deprecated (since := "2026-12-28")]
alias pooledArmLaw_isProbabilityVector := armLaw_isProbabilityVector

/-- **One arm of independent cells has its own law.** -/
theorem roundLaw_cellLaw {B : Type*} [Fintype B] [DecidableEq B] {p : B → Y → ℝ}
    (hp : ∀ b, IsProbabilityVector (p b)) (b : B) :
    roundLaw (cellLaw p) (fun ys => ys b) = p b := by
  funext y
  have each := sum_cellLaw_mul_apply (fun b' => (hp b').2) b fun y' => if y' = y then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at each
  simpa only [roundLaw, mul_ite, mul_one, mul_zero] using each

omit [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A] in
/-- The candidate `(U, h)` of the search: group `U` against its peers, described by `Λ h`. -/
def searchCandidate (Λ : ι → Characterization Y K) (c : A × ι) :
    DivergenceCandidate (A × Bool → Y) Y K where
  groupReply z := z (c.1, true)
  restReply z := z (c.1, false)
  description := Λ c.2

/-- The population objective of the candidate `(U, h)` is the objective of Eq. 1 at the law of `U`
and the law of its peers. -/
theorem populationObjective_searchCandidate (D : LawDivergence K) {law : A → Y → ℝ}
    (hlaw : ∀ U, IsProbabilityVector (law U)) {rest : A → Finset A}
    (some_peer : ∀ U, (rest U).Nonempty) (Λ : ι → Characterization Y K) (c : A × ι) :
    populationObjective D (cellLaw (armLaw law rest)) (searchCandidate Λ c) =
      discoveryObjective D (law c.1) (peerLaw law rest c.1) (Λ c.2) := by
  have arms := armLaw_isProbabilityVector hlaw some_peer
  simp only [populationObjective, searchCandidate, roundLaw_cellLaw arms]
  rfl

/-- **The search of Eq. 1 is consistent.** Let `A` collect the user groups of all groupings, let
`rest U` list the peers of `U`, and let `Λ` be a finite family of behavior descriptions. In each of
`n` rounds the auditor draws, for every group `U`, one reply from the law of `U` and one from the
law of its peers. Suppose `D` is continuous at the true pair of laws of every candidate.
Then every pair `(U, h)` that maximizes the plug-in divergence solves Eq. 1 with probability tending
to `1`. -/
theorem search_tendsto_isBest [Finite ι] [Nonempty (A × ι)] (D : LawDivergence K)
    {law : A → Y → ℝ} (hlaw : ∀ U, IsProbabilityVector (law U)) {rest : A → Finset A}
    (some_peer : ∀ U, (rest U).Nonempty) (Λ : ι → Characterization Y K)
    (continuous : ∀ c : A × ι, ContinuousAt
      (fun p : (Y → ℝ) × (Y → ℝ) => discoveryObjective D p.1 p.2 (Λ c.2))
      (law c.1, peerLaw law rest c.1)) :
    Tendsto (fun n => roundProb (cellLaw (armLaw law rest)) n fun zs =>
      ∀ c : A × ι, IsBest (fun c' => pluginObjective D zs (searchCandidate Λ c')) c →
        IsBest (fun c' : A × ι =>
          discoveryObjective D (law c'.1) (peerLaw law rest c'.1) (Λ c'.2)) c) atTop (𝓝 1) := by
  have arms := armLaw_isProbabilityVector hlaw some_peer
  have consistent := tendsto_prob_plugin_isBest (cellLaw_isProbabilityVector arms) D
    (searchCandidate (A := A) Λ) fun c => by
      simpa only [searchCandidate, roundLaw_cellLaw arms, armLaw, ite_true,
        Bool.false_eq_true, ite_false] using continuous c
  simpa only [populationObjective_searchCandidate D hlaw some_peer Λ] using consistent

end Search

/-! ### A discontinuous divergence breaks consistency -/

open scoped Classical in
/-- The **differ divergence**: `1` when the two laws differ and `0` when they are equal. It is a
divergence in the usual sense, zero exactly on equal laws, but it is not continuous. -/
noncomputable def differDivergence : LawDivergence K := fun P Q => if P = Q then 0 else 1

/-- The uniform law on four outcomes. -/
noncomputable def fourLaw (_ : Fin 4) : ℝ := 1 / 4

/-- Two candidates on a round with four equally likely outcomes. Candidate `0` compares a group that
gives the second reply with probability `3/4` with a rest that gives it with probability `1/2`.
Candidate `1` compares two groups that both give it with probability `1/2`. -/
def differCandidate : Fin 2 → DivergenceCandidate (Fin 4) (Fin 2) 1 :=
  ![⟨![0, 1, 1, 1], ![0, 1, 0, 1], secondReplyAxis⟩,
    ⟨![0, 1, 0, 1], ![1, 0, 1, 0], secondReplyAxis⟩]

/-- **Without continuity a wrong candidate can always look best.** Under the differ divergence,
candidate `0` has population objective `1` and candidate `1` has `0`. Yet at every odd number of
rounds candidate `1` is a plug-in maximizer with probability `1`. Candidate `0` can tie with it, so
whether the report is wrong depends on how ties are broken. The two samples of candidate `1` come
from the same law, but an odd number of rounds cannot split evenly, so the samples always differ a
little. -/
theorem plugin_inconsistent_of_discontinuous (m : ℕ) :
    IsProbabilityVector fourLaw ∧
      populationObjective differDivergence fourLaw (differCandidate 0) = 1 ∧
      populationObjective differDivergence fourLaw (differCandidate 1) = 0 ∧
      roundProb fourLaw (2 * m + 1) (fun zs =>
        IsBest (fun e => pluginObjective differDivergence zs (differCandidate e)) 1) = 1 := by
  have prob : IsProbabilityVector fourLaw :=
    ⟨fun _ => by norm_num [fourLaw], by norm_num [fourLaw, Fin.sum_univ_four]⟩
  -- The behavior law at the score vector `1` is the probability of the second reply.
  have atOne : ∀ p : Fin 2 → ℝ, behaviorLaw secondReplyAxis p (fun _ => 1) = p 1 := fun p => by
    have fiber : (univ.filter fun y => secondReplyAxis.score y = fun _ => 1) = {1} := by
      ext y
      fin_cases y <;> simp [secondReplyAxis, funext_iff]
    rw [behaviorLaw, fiber, sum_singleton]
  refine ⟨prob, ?_, ?_, ?_⟩
  · have differ : behaviorLaw secondReplyAxis (roundLaw fourLaw ![0, 1, 1, 1]) ≠
        behaviorLaw secondReplyAxis (roundLaw fourLaw ![0, 1, 0, 1]) := fun same => by
      have := congrFun same fun _ => 1
      rw [atOne, atOne] at this
      norm_num [roundLaw, fourLaw, Fin.sum_univ_four] at this
    simp [populationObjective, discoveryObjective, differDivergence, differCandidate, differ]
  · have same : roundLaw fourLaw (![0, 1, 0, 1] : Fin 4 → Fin 2) =
        roundLaw fourLaw ![1, 0, 1, 0] := by
      funext y
      fin_cases y <;> norm_num [roundLaw, fourLaw, Fin.sum_univ_four]
    simp [populationObjective, discoveryObjective, differDivergence, differCandidate, same]
  · -- Every plug-in value is at most `1`, and candidate `1` always reaches `1`.
    have always : ∀ zs : Fin (2 * m + 1) → Fin 4,
        IsBest (fun e => pluginObjective differDivergence zs (differCandidate e)) 1 := fun zs => by
      have differ : behaviorLaw secondReplyAxis (empiricalLaw ![0, 1, 0, 1] zs) ≠
          behaviorLaw secondReplyAxis (empiricalLaw ![1, 0, 1, 0] zs) := fun same => by
        have := congrFun same fun _ => 1
        rw [atOne, atOne, empiricalLaw, empiricalLaw, sampleLaw, sampleLaw,
          div_left_inj₀ (by positivity : ((2 * m + 1 : ℕ) : ℝ) ≠ 0)] at this
        -- The two counts add up to the odd number of rounds, so they are not equal.
        have total : (∑ k, if (![0, 1, 0, 1] : Fin 4 → Fin 2) (zs k) = 1 then (1 : ℝ) else 0) +
            (∑ k, if (![1, 0, 1, 0] : Fin 4 → Fin 2) (zs k) = 1 then (1 : ℝ) else 0) =
            ((2 * m + 1 : ℕ) : ℝ) := by
          rw [← sum_add_distrib]
          have one : ∀ x : Fin 4, ((if (![0, 1, 0, 1] : Fin 4 → Fin 2) x = 1 then (1 : ℝ) else 0) +
              if (![1, 0, 1, 0] : Fin 4 → Fin 2) x = 1 then (1 : ℝ) else 0) = 1 := fun x => by
            fin_cases x <;> simp
          simp only [one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [this, ← natCast_card_filter] at total
        have : 2 * #{k | (![1, 0, 1, 0] : Fin 4 → Fin 2) (zs k) = 1} = 2 * m + 1 := by
          have cast : ((2 * #{k | (![1, 0, 1, 0] : Fin 4 → Fin 2) (zs k) = 1} : ℕ) : ℝ) =
              ((2 * m + 1 : ℕ) : ℝ) := by
            rw [← total]
            push_cast
            ring
          exact_mod_cast cast
        omega
      have value : pluginObjective differDivergence zs (differCandidate 1) = 1 := by
        simp [pluginObjective, discoveryObjective, differDivergence, differCandidate, differ]
      intro e
      dsimp only
      rw [value]
      simp only [pluginObjective, discoveryObjective, differDivergence]
      split_ifs <;> norm_num
    unfold roundProb probOf
    simp only [always, ite_true, mul_one, (iidLaw_isProbabilityVector prob _).2]

/-- **The conclusion of `tendsto_prob_plugin_isBest` fails without continuity.** In the example
above, the event that every plug-in maximizer is a population maximizer has probability `0` at every
odd number of rounds. -/
theorem plugin_consistency_fails (m : ℕ) :
    roundProb fourLaw (2 * m + 1) (fun zs => ∀ e,
      IsBest (fun e' => pluginObjective differDivergence zs (differCandidate e')) e →
        IsBest (fun e' => populationObjective differDivergence fourLaw (differCandidate e')) e) =
      0 := by
  obtain ⟨prob, one, zero, always⟩ := plugin_inconsistent_of_discontinuous m
  have complement := roundProb_add_not prob fun zs : Fin (2 * m + 1) → Fin 4 =>
    IsBest (fun e => pluginObjective differDivergence zs (differCandidate e)) 1
  rw [always] at complement
  refine le_antisymm ((roundProb_mono prob fun zs all best => ?_).trans
    (by linarith : _ ≤ (0 : ℝ))) (roundProb_nonneg prob _)
  -- If candidate `1` is a plug-in maximizer, it would have to be a population maximizer.
  have wrong := all 1 best 0
  simp only [one, zero] at wrong
  linarith

end LeanInterp.DifferentialTreatment.Consistency
