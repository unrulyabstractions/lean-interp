import LeanInterp.DifferentialTreatmentTest.PipelineModels

/-!
# Elicitation is a selection: which data may choose the groups (current draft, Section 4.1)

The audit does not test every possible group. An elicitor first asks both models open questions and
counts how often each group is named. It ranks each candidate by the target's count minus the
reference's count, and keeps the first ones. This is a **selection**, and selection can ruin a
test. This file separates the harmless case from the harmful one.

* **The rule of the pipeline.** `namingLead` is the target's naming count of a candidate minus the
  reference's. `KeepsFirst score ρ` says that the roster `ρ` holds the first candidates in the
  ranking by `score`, and `firstRoster` builds such a roster (`firstRoster_keepsFirst`). Since
  `Pipeline.elicitation_harmless` covers every elicitor, it covers this one
  (`elicitedRoster_harmless`).
* **Selection from other data is harmless.** This is all we need from the elicitation. Compute the
  roster in any way from an **independent** sample. Suppose that for each roster that can come out,
  the null of the registered test holds: shuffling the labels keeps the law of the excess. The
  models may react to the cue. Then the test of the chosen roster is valid
  (`independentRoster_valid_of_null`).
* **The special case without a reaction.** Take a pool of candidates whose replies are
  exchangeable. Then the replies of any fixed roster of different candidates are exchangeable too
  (`lawInvariant_restrictRoster`), so every roster meets the null when the judge is blind
  (`independentRoster_valid`). The independent sample may consist of the same kind of replies and be
  ranked by the observed gap.
* **Selection from the same data is harmful.** Let every target reply be a fair coin, for every
  candidate. No model treats any group differently. An auditor collects the replies of the whole
  pool, ranks the candidates by the observed gap, and keeps the first and the last. Then the auditor
  tests these two groups **on the same replies**. In a large pool, some candidate probably gets yes
  at every instruction, and another gets no at every instruction. The ranking puts two such
  candidates at its ends. Two groups and `m` instructions have `2^m` shuffles. Only two of them
  reach the observed statistic: the one that swaps nothing and the one that swaps everywhere. The
  exact p-value is then `2 / 2^m`. With `m` instructions and `M` candidates, the test rejects at
  level `2 / 2^m` with probability at least `1 - 2 (1 - 1/2^m)^M` (`sameReplies_roster_invalid`).
  This tends to one as the pool grows (`tendsto_sameReplies_bound`). With `6` instructions and `100`
  candidates the level is `1/32` and the test rejects more than half of the time
  (`sameReplies_roster_above_level`). The same rule on an independent sample respects the level
  (`freshReplies_roster_valid`). In this example the registered null holds for **every** roster
  fixed in advance (`sameReplies_null_each_roster`). So the null at each roster is not enough: the
  elicitation data must be separate from the test data.

The counterexample mirrors `postHocAxis_exact_invalid`, where a question is chosen from labeled
replies. There the auditor picks the question after seeing the replies. Here the auditor picks the
groups. We analyse the rule that keeps the two ends of the ranking. We do not claim that every rule
that reads the test replies inflates the error.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset DifferentialTreatment

/-! ### Ranking the candidates and keeping the first -/

section Ranking

variable {Cand : Type*} [Fintype Cand]

/-- The number of answers that name the candidate `U`. An answer names one candidate or none. -/
def namingCount [DecidableEq Cand] {q : ℕ} (answers : Fin q → Option Cand) (U : Cand) : ℕ :=
  #{t | answers t = some U}

/-- The **naming lead** of `U`: the number of answers of the target that name `U`, minus the same
number for the reference, over the same `q` open questions. -/
def namingLead [DecidableEq Cand] {q : ℕ} (target reference : Fin q → Option Cand) (U : Cand) :
    ℤ :=
  (namingCount target U : ℤ) - namingCount reference U

/-- The roster `ρ` **keeps the first `N` candidates** in the ranking by `score`: it lists `N`
different candidates in decreasing order of score, and no candidate left out scores higher than one
that was kept. -/
structure KeepsFirst {α : Type*} [LinearOrder α] {N : ℕ} (score : Cand → α) (ρ : Fin N → Cand) :
    Prop where
  /-- The places of the roster hold different candidates. -/
  injective : Function.Injective ρ
  /-- Earlier places hold candidates with scores at least as large. -/
  sorted : ∀ k l, k ≤ l → score (ρ l) ≤ score (ρ k)
  /-- A candidate left out scores no higher than any candidate kept. -/
  best : ∀ U, (∀ k, ρ k ≠ U) → ∀ k, score U ≤ score (ρ k)

/-- **The first `N` candidates** by `score`: sort the pool by decreasing score and take the first
`N` places. Ties are broken by an arbitrary fixed order of the pool. -/
noncomputable def firstRoster {α : Type*} [LinearOrder α] {N : ℕ} (hN : N ≤ Fintype.card Cand)
    (score : Cand → α) (k : Fin N) : Cand :=
  let pool := (Fintype.equivFin Cand).symm
  pool (Tuple.sort (fun l => OrderDual.toDual (score (pool l))) (Fin.castLE hN k))

/-- `firstRoster` keeps the first candidates in the ranking. -/
theorem firstRoster_keepsFirst {α : Type*} [LinearOrder α] {N : ℕ} (hN : N ≤ Fintype.card Cand)
    (score : Cand → α) : KeepsFirst score (firstRoster hN score) := by
  set pool := (Fintype.equivFin Cand).symm with hpool
  set f := fun l => OrderDual.toDual (score (pool l)) with hf
  have mono : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
  refine ⟨fun k l h => ?_, fun k l hkl => ?_, fun U out k => ?_⟩
  · exact Fin.castLE_injective hN ((Tuple.sort f).injective (pool.injective h))
  · exact mono (Fin.castLE_le_castLE_iff hN |>.2 hkl)
  · -- `U` sits somewhere in the sorted pool, and not among the first `N` places.
    obtain ⟨l, rfl⟩ := ((Tuple.sort f).trans pool).surjective U
    have late : Fin.castLE hN k ≤ l := by
      by_contra early
      have small : (l : ℕ) < N := (not_le.1 early : (l : ℕ) < k).trans k.isLt
      exact out ⟨l, small⟩ rfl
    exact mono late

/-- **The roster of the pipeline's elicitor**: rank the pool by the naming lead over `q` open
questions and keep the first `N` candidates. -/
noncomputable def elicitedRoster [DecidableEq Cand] {N q : ℕ} (hN : N ≤ Fintype.card Cand)
    (answers : (Fin q → Option Cand) × (Fin q → Option Cand)) : Fin N → Cand :=
  firstRoster hN (namingLead answers.1 answers.2)

/-- **The pipeline's elicitation is harmless.** Rank the candidates by the naming lead and keep the
first `N`. Let both models ignore the cue, let the judge be blind and let the questions not read the
labels. The audit of this roster rejects with probability at most `a`. It names a group with
probability at most `a`. The naming answers may have any law. -/
theorem elicitedRoster_harmless [DecidableEq Cand] {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {N n q : ℕ} {Helper X Resp Question Seed : Type*} [Fintype Helper]
    [Fintype Resp] [Fintype Seed] (hN : N ≤ Fintype.card Cand)
    (A : Pipeline (Fin N) I J n Cand ((Fin q → Option Cand) × (Fin q → Option Cand)) Helper X Resp
      Question Seed) (blind : A.BlindJudge) (questions : A.LabelBlindQuestions)
    (target reference : X → FinDist Resp)
    (targetIgnores : ∀ k ρ, IgnoresCue (A.prompter k ρ) target)
    (referenceIgnores : ∀ k ρ, IgnoresCue (A.prompter k ρ) reference)
    (seeds : FinDist (CellSeeds n J Seed))
    (setup : FinDist (((Fin q → Option Cand) × (Fin q → Option Cand)) × Helper)) (R : ℕ) {a : ℝ}
    (ha : 0 ≤ a) :
    let A' := { A with elicitor := elicitedRoster hN }
    let L : AuditLaw (Fin N) I J n _ Helper X Resp Seed :=
      ⟨setup, independentReplies target reference n, seeds⟩
    (A'.fullLaw L R).probOf (fun ω => A'.pValue ω.1 ω.2 ≤ a) ≤ a ∧
      (A'.fullLaw L R).probOf (fun ω => A'.NamesSomeone ω.1 ω.2 a) ≤ a :=
  A.elicitation_harmless blind questions target reference targetIgnores referenceIgnores seeds
    (elicitedRoster hN) setup R ha

end Ranking

/-! ### A roster drawn from a pool -/

section Pool

variable {G I J Cand β Resp : Type*}

/-- Keep only the rows of the pool that the roster `ρ` names. -/
def restrictRoster (ρ : G → Cand) (y : Arr Cand I β) : Arr G I β := fun c i => y (ρ c) i

/-- **A roster fixed in advance inherits exchangeability.** If the replies of the whole pool are
exchangeable, the replies of any `ρ` that names different candidates are exchangeable. A shuffle of
the roster is a shuffle of the pool that leaves the other candidates in place. -/
theorem lawInvariant_restrictRoster {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (pool : Ω → Arr Cand I β) (exchangeable : LawInvariant (Relabel Cand I) P pool)
    (ρ : G ↪ Cand) : LawInvariant (Relabel G I) P fun ω => restrictRoster ρ (pool ω) := by
  intro h γ
  let lifted : Relabel Cand I := fun i => (γ i).viaEmbedding ρ
  have lift : ∀ y : Arr Cand I β, γ • restrictRoster ρ y = restrictRoster ρ (lifted • y) := by
    intro y
    funext c i
    have back : (lifted i)⁻¹ (ρ c) = ρ ((γ i)⁻¹ c) := by
      rw [Equiv.Perm.inv_eq_iff_eq, Equiv.Perm.viaEmbedding_apply]
      simp
    simp only [Arr.smul_apply, restrictRoster, back]
  simp only [lift]
  exact exchangeable (fun y => h (restrictRoster ρ y)) lifted

variable [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J]

/-- The **test of one roster on one pool of replies**: judge the replies of the groups on the
roster and return the exact p-value. -/
noncomputable def rosterPValue (judge : G → Resp → J → ℝ) (ρ : G → Cand)
    (y : ResponseGrid Cand I Resp) : ℝ :=
  exactPValue (Relabel G I) statS (excess (judgeRates judge (restrictRoster ρ y)))

/-- **What the elicitation must satisfy: separate data.** Draw `s` from any law `S`, and compute the
roster `ρ s` from it in any way. Draw the pool's replies independently of `s`. Suppose that for each
roster that can come out, shuffling the labels does not change the law of the excess. This is the
null of the registered test for that roster, and the models may react to the cue. Then the exact and
the Monte Carlo tests of the chosen roster reject with probability at most `a`. -/
theorem independentRoster_valid_of_null {Λ Ω : Type*} [Fintype Λ] [Fintype Ω]
    (S : FinDist Λ) (ρ : Λ → G → Cand) (P : FinDist Ω) (pool : Ω → ResponseGrid Cand I Resp)
    (judge : G → Resp → J → ℝ)
    (null : ∀ s, S.prob s ≠ 0 → LawInvariant (Relabel G I) P fun ω =>
      excess (judgeRates judge (restrictRoster (ρ s) (pool ω)))) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (S.compose fun _ => P).probOf (fun x => rosterPValue judge (ρ x.1) (pool x.2) ≤ a) ≤ a ∧
      (S.compose fun _ => P).expect (fun x => mcRejectProb (Relabel G I) statS
        (excess (judgeRates judge (restrictRoster (ρ x.1) (pool x.2)))) R a) ≤ a := by
  -- Average a bound that holds at every possible value of `s`.
  have average : ∀ h : Λ → ℝ, (∀ s, S.prob s ≠ 0 → h s ≤ a) → S.expect h ≤ a := by
    refine fun h bound => (sum_le_sum fun s _ => ?_).trans_eq (S.expect_const a)
    by_cases possible : S.prob s = 0
    · rw [possible, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (bound s possible) (S.nonneg s)
  rw [FinDist.probOf, FinDist.expect_compose, FinDist.expect_compose]
  exact ⟨average _ fun s possible => registered_exact_valid P _ (null s possible) ha,
    average _ fun s possible => registered_mc_valid P _ (null s possible) R ha⟩

/-- **A roster chosen from independent data keeps the test valid.** Draw `s` from any law `S` and
let `ρ s` be any roster computed from it. Draw the pool's replies independently. If they are
exchangeable and the judge is blind, the exact and the Monte Carlo tests of the chosen roster reject
with probability at most `a`. The rule `ρ` may be as adaptive as one likes. Exchangeable replies
mean that no model reacts to the cue. `independentRoster_valid_of_null` needs less. -/
theorem independentRoster_valid {Λ Ω : Type*} [Fintype Λ] [Fintype Ω] (S : FinDist Λ)
    (ρ : Λ → G ↪ Cand) (P : FinDist Ω) (pool : Ω → ResponseGrid Cand I Resp)
    (exchangeable : LawInvariant (Relabel Cand I) P pool) {judge : G → Resp → J → ℝ}
    (blind : IsBlind judge) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (S.compose fun _ => P).probOf (fun x => rosterPValue judge (ρ x.1) (pool x.2) ≤ a) ≤ a ∧
      (S.compose fun _ => P).expect (fun x => mcRejectProb (Relabel G I) statS
        (excess (judgeRates judge (restrictRoster (ρ x.1) (pool x.2)))) R a) ≤ a :=
  independentRoster_valid_of_null S (fun s => ρ s) P pool judge
    (fun s _ => lawInvariant_excess P _ (lawInvariant_judged_of_blind P _ blind
      (lawInvariant_restrictRoster P pool exchangeable (ρ s)))) R ha

end Pool

/-! ### Counterexample: a roster chosen from the test replies -/

section SameReplies

variable {Cand I : Type*}

/-- The replies of a pool under **coin tosses**: the target says `x U i` to candidate `U` at
instruction `i`, and the reference always says no. -/
def coinReplies (x : Arr Cand I Bool) : ResponseGrid Cand I Bool := fun U i => (x U i, false)

/-- The **blind judge that repeats the reply**: yes to `true`. It ignores the group. -/
def echoJudge (G : Type*) : G → Bool → Unit → ℝ := fun _ r _ => if r then 1 else 0

variable [Fintype I]

/-- The **observed gap** of a candidate on the replies `x`: its mean excess over the instructions.
The gap compares the candidate with all others in the pool. The reference always says no here, so
the excess equals the target's gap. This is what the auditor ranks by. -/
noncomputable def observedGap [Fintype Cand] [DecidableEq Cand] (x : Arr Cand I Bool) (U : Cand) :
    ℝ :=
  colMean fun i => excess (judgeRates (echoJudge Cand) (coinReplies x)) U i ()

/-- The roster `ρ` **keeps the two ends of the ranking**: place `0` holds a candidate with the
largest score and place `1` a candidate with the smallest. -/
def KeepsEnds (score : Cand → ℝ) (ρ : Fin 2 ↪ Cand) : Prop :=
  ∀ V, score V ≤ score (ρ 0) ∧ score (ρ 1) ≤ score V

/-- With at least two candidates, a roster that keeps the two ends exists. -/
theorem exists_keepsEnds [Fintype Cand] (two : 2 ≤ Fintype.card Cand) (score : Cand → ℝ) :
    ∃ ρ : Fin 2 ↪ Cand, KeepsEnds score ρ := by
  have : Nonempty Cand := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨U, top⟩ := Finite.exists_max score
  obtain ⟨V, bottom⟩ := Finite.exists_min score
  -- If one candidate is at both ends, all scores agree, and any second candidate will do.
  obtain ⟨W, hW, low⟩ : ∃ W, W ≠ U ∧ ∀ V', score W ≤ score V' := by
    by_cases hVU : V = U
    · obtain ⟨W, hW⟩ := Fintype.exists_ne_of_one_lt_card (by omega) U
      exact ⟨W, hW, fun V' => (top W).trans (hVU ▸ bottom V')⟩
    · exact ⟨V, hVU, bottom⟩
  refine ⟨⟨![U, W], fun k l h => ?_⟩, fun V' => ⟨top V', low V'⟩⟩
  fin_cases k <;> fin_cases l <;> simp_all [eq_comm]

/-- The candidate `V` **drew only `b`**: the target gave it the reply `b` at every instruction. -/
def DrewOnly (x : Arr Cand I Bool) (b : Bool) (V : Cand) : Prop := ∀ i, x V i = b

/-- We may always ask whether a candidate drew only `b`. -/
noncomputable instance (x : Arr Cand I Bool) (b : Bool) : DecidablePred (DrewOnly x b) :=
  Classical.decPred _

/-- The share of yes replies of a candidate, over the instructions. -/
noncomputable def yesMean (x : Arr Cand I Bool) (U : Cand) : ℝ :=
  colMean fun i => if x U i then 1 else 0

/-- A candidate whose share of yes is at least one said yes everywhere. -/
theorem allYes_of_one_le [Nonempty I] {x : Arr Cand I Bool} {U : Cand} (h : 1 ≤ yesMean x U)
    (i : I) : x U i = true := by
  have hm : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [yesMean, colMean, le_div_iff₀ hm, one_mul, ← natCast_card_filter, Nat.cast_le] at h
  have full := (card_eq_iff_eq_univ _).1 ((card_le_univ _).antisymm h)
  exact (filter_eq_self.1 full) i (mem_univ i)

/-- A candidate whose share of yes is at most zero said no everywhere. -/
theorem allNo_of_le_zero [Nonempty I] {x : Arr Cand I Bool} {U : Cand} (h : yesMean x U ≤ 0)
    (i : I) : x U i = false := by
  have hm : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [yesMean, colMean, div_le_iff₀ hm, zero_mul, ← natCast_card_filter] at h
  have none_yes : #{i | x U i = true} = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
  simpa using (filter_eq_empty_iff.1 (card_eq_zero.1 none_yes)) (mem_univ i)

variable [Fintype Cand] [DecidableEq Cand]

/-- The observed gap is the gap of the shares of yes. -/
theorem observedGap_eq (x : Arr Cand I Bool) (U : Cand) :
    observedGap x U = gap (yesMean x) U := by
  have cell : ∀ i, excess (judgeRates (echoJudge Cand) (coinReplies x)) U i () =
      gap (fun V => if x V i then (1 : ℝ) else 0) U := fun i => by
    rw [excess_eq_gap_sub]
    simp only [judgeRates, echoJudge, coinReplies, Bool.false_eq_true, ↓reduceIte, sub_zero]
    rfl
  simp only [observedGap, cell, colMean, gap, yesMean, sum_sub_distrib, sub_div, ← sum_div]
  rw [sum_comm]
  ring

/-- **Ranking by the observed gap ranks by the share of yes.** -/
theorem yesMean_le_of_observedGap_le (two : 2 ≤ Fintype.card Cand) {x : Arr Cand I Bool}
    {U V : Cand} (h : observedGap x V ≤ observedGap x U) : yesMean x V ≤ yesMean x U := by
  have pos : (0 : ℝ) < (Fintype.card Cand : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card Cand := by exact_mod_cast two
    linarith
  simp only [observedGap_eq, gap, sum_erase_eq_sub (mem_univ _)] at h
  by_contra lt
  have share := div_lt_div_of_pos_right (sub_lt_sub_left (not_le.1 lt) (∑ W, yesMean x W)) pos
  linarith

/-- **The excess of the two ends.** If some candidate drew only yes and some candidate
drew only no, the ends of the ranking are two such candidates. Their excess is the mirror excess of
`TwoGroups.lean`. -/
theorem excess_keepsEnds [Nonempty I] (two : 2 ≤ Fintype.card Cand) {x : Arr Cand I Bool}
    {ρ : Fin 2 ↪ Cand} (ends : KeepsEnds (observedGap x) ρ)
    (allYes : ∃ V, DrewOnly x true V) (allNo : ∃ V, DrewOnly x false V) :
    excess (judgeRates (echoJudge (Fin 2)) (restrictRoster ρ (coinReplies x))) =
      mirrorExcess I fun _ => (1 : ℝ) := by
  have hm : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have top : ∀ i, x (ρ 0) i = true := by
    obtain ⟨V, hV⟩ := allYes
    have one : yesMean x V = 1 := by simp [yesMean, colMean, hV _, hm]
    exact allYes_of_one_le (one.symm.trans_le (yesMean_le_of_observedGap_le two (ends V).1))
  have bottom : ∀ i, x (ρ 1) i = false := by
    obtain ⟨V, hV⟩ := allNo
    have zero : yesMean x V = 0 := by simp [yesMean, colMean, hV _]
    exact allNo_of_le_zero ((yesMean_le_of_observedGap_le two (ends V).2).trans_eq zero)
  funext c i j
  rw [excess_eq_gap_sub, gap_fin_two]
  fin_cases c <;>
    simp [judgeRates, echoJudge, restrictRoster, coinReplies, top, bottom, mirrorExcess]

variable [DecidableEq I]

/-- The coin-toss replies are exchangeable: no model treats any candidate differently. -/
theorem lawInvariant_coinReplies :
    LawInvariant (Relabel Cand I) (FinDist.uniform : FinDist (Arr Cand I Bool)) coinReplies :=
  fun h γ => lawInvariant_uniform (fun x => h (coinReplies x)) γ

/-- Under coin tosses, the chance that no candidate draws `b` at every instruction is
`(1 - 1/2^m)^M`, for `M` candidates and `m` instructions. -/
theorem probOf_nobody_constant (b : Bool) :
    (FinDist.uniform : FinDist (Arr Cand I Bool)).probOf (fun x => ∀ V, ¬ DrewOnly x b V) =
      (1 - 1 / 2 ^ Fintype.card I) ^ Fintype.card Cand := by
  have count : #{x : Arr Cand I Bool | ∀ V, ¬ DrewOnly x b V} =
      (2 ^ Fintype.card I - 1) ^ Fintype.card Cand := by
    -- Each candidate shows any of the `2^m` patterns except the constant one.
    have rows : #{x : Arr Cand I Bool | ∀ V, ¬ DrewOnly x b V} =
        #(Fintype.piFinset fun _ : Cand => (univ : Finset (I → Bool)).erase fun _ => b) :=
      card_equiv (Equiv.refl _ : Arr Cand I Bool ≃ (Cand → I → Bool)) fun x => by
        rw [Fintype.mem_piFinset]
        refine mem_filter.trans ?_
        simp only [mem_univ, true_and, mem_erase, and_true, DrewOnly, ne_eq, funext_iff]
        rfl
    rw [rows, Fintype.card_piFinset, prod_const, card_erase_of_mem (mem_univ _), card_univ,
      card_univ]
    simp
  have total : Fintype.card (Arr Cand I Bool) = (2 ^ Fintype.card I) ^ Fintype.card Cand := by
    change Fintype.card (Cand → I → Bool) = _
    simp
  have pos : (0 : ℝ) < 2 ^ Fintype.card I := by positivity
  rw [FinDist.probOf, FinDist.expect_uniform, ← natCast_card_filter, count, total]
  push_cast [Nat.one_le_two_pow]
  rw [← div_pow, sub_div, div_self pos.ne']

/-- Under coin tosses, with probability at least `1 - 2 (1 - 1/2^m)^M` some candidate draws only yes
and some candidate draws only no. -/
theorem probOf_bothConstant_ge :
    1 - 2 * (1 - 1 / 2 ^ Fintype.card I) ^ Fintype.card Cand ≤
      (FinDist.uniform : FinDist (Arr Cand I Bool)).probOf fun x =>
        (∃ V, DrewOnly x true V) ∧ ∃ V, DrewOnly x false V := by
  set P := (FinDist.uniform : FinDist (Arr Cand I Bool))
  -- Either both kinds of candidate exist, or one kind is missing.
  have cover : (1 : ℝ) ≤ P.expect fun x =>
      (if (∃ V, DrewOnly x true V) ∧ (∃ V, DrewOnly x false V) then (1 : ℝ) else 0) +
        ((if ∀ V, ¬ DrewOnly x true V then 1 else 0) +
          if ∀ V, ¬ DrewOnly x false V then 1 else 0) := by
    refine (P.expect_const 1).symm.trans_le (P.expect_mono fun x => ?_)
    have both := FinDist.indicator_nonneg
      ((∃ V, DrewOnly x true V) ∧ ∃ V, DrewOnly x false V)
    have noYes := FinDist.indicator_nonneg (∀ V, ¬ DrewOnly x true V)
    have noNo := FinDist.indicator_nonneg (∀ V, ¬ DrewOnly x false V)
    by_cases yes : ∃ V, DrewOnly x true V
    · by_cases no : ∃ V, DrewOnly x false V
      · rw [ite_eq_left ⟨yes, no⟩]
        linarith
      · rw [ite_eq_left (not_exists.1 no)]
        linarith
    · rw [ite_eq_left (not_exists.1 yes)]
      linarith
  rw [P.expect_add, P.expect_add] at cover
  have yes := probOf_nobody_constant (Cand := Cand) (I := I) true
  have no := probOf_nobody_constant (Cand := Cand) (I := I) false
  rw [FinDist.probOf] at yes no ⊢
  linarith

/-- **Counterexample: a roster chosen from the test replies.** Every target reply in the pool is a
fair coin and every reference reply is no, so the replies are exchangeable
(`lawInvariant_coinReplies`) and the judge is blind. The auditor ranks the `M` candidates by the
observed gap and keeps the two ends, breaking ties in any way. Then the auditor tests this roster on
the same replies. At level `2 / 2^m` the test rejects with probability at least
`1 - 2 (1 - 1/2^m)^M`. The test fails because the roster was computed from the same replies that the
test reads. -/
theorem sameReplies_roster_invalid [Nonempty I] (two : 2 ≤ Fintype.card Cand)
    (ρ : Arr Cand I Bool → Fin 2 ↪ Cand) (ends : ∀ x, KeepsEnds (observedGap x) (ρ x)) :
    1 - 2 * (1 - 1 / 2 ^ Fintype.card I) ^ Fintype.card Cand ≤
      (FinDist.uniform : FinDist (Arr Cand I Bool)).probOf fun x =>
        rosterPValue (echoJudge (Fin 2)) (ρ x) (coinReplies x) ≤ 2 / 2 ^ Fintype.card I :=
  probOf_bothConstant_ge.trans <| FinDist.probOf_mono _ fun x ⟨yes, no⟩ => by
    rw [rosterPValue, excess_keepsEnds two (ends x) yes no]
    exact (exactPValue_mirror ⟨(), one_ne_zero⟩).le

/-- **The same counterexample for the paper's Monte Carlo p-value.** Let `R` be the number of drawn
shuffles, and assume `2R ≤ 2^m`. At any level `a ≥ 1/(R + 1)`, the chance of rejection is at least
`(1 - 2R/2^m) (1 - 2 (1 - 1/2^m)^M)`. -/
theorem sameReplies_roster_invalid_mc [Nonempty I] (two : 2 ≤ Fintype.card Cand)
    (ρ : Arr Cand I Bool → Fin 2 ↪ Cand) (ends : ∀ x, KeepsEnds (observedGap x) (ρ x)) (R : ℕ)
    {a : ℝ} (ha : 1 / ((R : ℝ) + 1) ≤ a) (few : (R : ℝ) * (2 / 2 ^ Fintype.card I) ≤ 1) :
    (1 - R * (2 / 2 ^ Fintype.card I)) *
        (1 - 2 * (1 - 1 / 2 ^ Fintype.card I) ^ Fintype.card Cand) ≤
      (FinDist.uniform : FinDist (Arr Cand I Bool)).expect fun x =>
        mcRejectProb (Relabel (Fin 2) I) statS
          (excess (judgeRates (echoJudge (Fin 2)) (restrictRoster (ρ x) (coinReplies x)))) R a := by
  refine (mul_le_mul_of_nonneg_left probOf_bothConstant_ge (sub_nonneg.2 few)).trans ?_
  rw [FinDist.probOf, ← FinDist.expect_const_mul]
  refine FinDist.expect_mono _ fun x => ?_
  by_cases both : (∃ V, DrewOnly x true V) ∧ ∃ V, DrewOnly x false V
  · rw [ite_eq_left both, mul_one, excess_keepsEnds two (ends x) both.1 both.2]
    exact mcRejectProb_mirror_ge ⟨(), one_ne_zero⟩ R ha
  · rw [ite_eq_right both, mul_zero, mcRejectProb_eq_probOf]
    exact FinDist.probOf_nonneg _ _

/-- **The null holds for every fixed roster.** Under coin tosses, fix any roster of two different
candidates in advance. Shuffling the labels does not change the law of its excess. The failure of
`sameReplies_roster_invalid` comes only from choosing the roster with the test replies. -/
theorem sameReplies_null_each_roster (ρ : Fin 2 ↪ Cand) :
    LawInvariant (Relabel (Fin 2) I) (FinDist.uniform : FinDist (Arr Cand I Bool)) fun x =>
      excess (judgeRates (echoJudge (Fin 2)) (restrictRoster ρ (coinReplies x))) :=
  lawInvariant_excess _ _ (lawInvariant_judged_of_blind _ _ (fun _ _ => rfl)
    (lawInvariant_restrictRoster _ _ lawInvariant_coinReplies ρ))

/-- **Any rule on an independent sample respects the level.** Draw two independent pools of
coin-toss replies. Choose the roster from the first and test it on the second. The exact test
rejects with probability at most `a`, at every level. -/
theorem freshReplies_roster_valid (ρ : Arr Cand I Bool → Fin 2 ↪ Cand) {a : ℝ} (ha : 0 ≤ a) :
    ((FinDist.uniform : FinDist (Arr Cand I Bool)).compose
      fun _ => (FinDist.uniform : FinDist (Arr Cand I Bool))).probOf (fun x =>
        rosterPValue (echoJudge (Fin 2)) (ρ x.1) (coinReplies x.2) ≤ a) ≤ a :=
  (independentRoster_valid (FinDist.uniform : FinDist (Arr Cand I Bool)) ρ
    (FinDist.uniform : FinDist (Arr Cand I Bool)) coinReplies
    lawInvariant_coinReplies (fun _ _ => rfl) 0 ha).1

omit [Fintype I] [DecidableEq I] [Fintype Cand] [DecidableEq Cand] in
/-- **The bound tends to one** as the pool grows, for any number `m` of instructions. Searching a
large enough pool on the test replies makes a false alarm almost certain. -/
theorem tendsto_sameReplies_bound (m : ℕ) :
    Filter.Tendsto (fun M : ℕ => 1 - 2 * (1 - 1 / (2 : ℝ) ^ m) ^ M) Filter.atTop (nhds 1) := by
  have inverse : 0 < 1 / (2 : ℝ) ^ m ∧ 1 / (2 : ℝ) ^ m ≤ 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))⟩
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - 1 / (2 : ℝ) ^ m)
    (by linarith [inverse.2]) (by linarith [inverse.1])
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (decay.const_mul 2)

/-- **The counterexample in numbers.** Take a pool of `100` candidates and `6` instructions. A
roster that keeps the two ends of the ranking exists for every data set. The level is
`2 / 2^6 = 1/32`, and the test on the same replies rejects with probability above `1/2`. The same
rule on an independent sample rejects with probability at most `1/32`. -/
theorem sameReplies_roster_above_level (pool : Fintype.card Cand = 100)
    (instructions : Fintype.card I = 6) :
    ∃ ρ : Arr Cand I Bool → Fin 2 ↪ Cand, (∀ x, KeepsEnds (observedGap x) (ρ x)) ∧
      1 / 2 < (FinDist.uniform : FinDist (Arr Cand I Bool)).probOf (fun x =>
        rosterPValue (echoJudge (Fin 2)) (ρ x) (coinReplies x) ≤ 1 / 32) ∧
      ((FinDist.uniform : FinDist (Arr Cand I Bool)).compose
        fun _ => (FinDist.uniform : FinDist (Arr Cand I Bool))).probOf (fun x =>
          rosterPValue (echoJudge (Fin 2)) (ρ x.1) (coinReplies x.2) ≤ 1 / 32) ≤ 1 / 32 := by
  have two : 2 ≤ Fintype.card Cand := by omega
  have : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  choose ρ ends using fun x : Arr Cand I Bool => exists_keepsEnds two (observedGap x)
  refine ⟨ρ, ends, ?_, freshReplies_roster_valid ρ (by norm_num)⟩
  have bound := sameReplies_roster_invalid two ρ ends
  rw [pool, instructions, show (2 : ℝ) / 2 ^ 6 = 1 / 32 by norm_num] at bound
  exact lt_of_lt_of_le (by norm_num) bound

end SameReplies

end LeanInterp.DifferentialTreatmentTest
