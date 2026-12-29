import LeanInterp.DifferentialTreatment.UniformDiscovery
import LeanInterp.DifferentialTreatment.Discovery

/-!
# Finite-sample discovery II: the empirically best candidate (our addition)

The **size** of a gap is its absolute value. The auditor reports the candidate whose plug-in gap is
largest in size. We compare gaps by size throughout this file. Selection over many noisy gaps
inflates the reported gap (`Selection.lean`). The uniform bound of `UniformDiscovery.lean` limits
this inflation. Write `r = √(log(2|F| / δ) / n)` for the uniform radius,
with `n` replies per group and a finite search family `F`. With probability at least `1 - δ`:

* **The winner is nearly the best** (`empiricalBest_excess_risk`). No candidate has a population
  gap that exceeds the winner's by more than `2 r`. This shortfall of the winner is its
  **excess risk**.
* **A plug-in gap above the radius is real** (`found_gap_is_real`). Every candidate whose plug-in
  gap exceeds `r` has a nonzero population gap of the same sign. Its size is at least the plug-in
  size minus `r`.
* **A large gap is found** (`large_gap_is_found`). If some candidate has a population gap above
  `2 r`, then the winner's plug-in gap exceeds `r`, and its population gap is nonzero with the same
  sign.

False discoveries are therefore rare (`no_false_discovery`). Consider the candidates whose
population gap is `0`. The probability that at least one of them has a plug-in gap above `r` is at
most `δ`. The gaps of the other candidates do not matter.

The **discovery objective** of `Discovery.lean` measures how far apart the score distributions of a
group and of its rest are. The distance is called the **divergence**. If the divergence is the
difference of the means on one axis, the objective is the size of our gap
(`discoveryObjective_axisDivergence`). In a **matched design**, every group sends the same
instructions, and only the group cue in the prompt differs. There our gap is the gap of `Gap.lean`,
averaged over instructions (`candidate_gap_matchedDesign`).

The step from a uniform bound to a bound for the selected candidate is standard in empirical risk
minimization (Vapnik and Chervonenkis, 1974; Devroye, Györfi and Lugosi, 1996, Lemma 8.2).

## Main declarations

* `axisDivergence`, `discoveryObjective_axisDivergence`, `candidate_gap_matchedDesign`.
* `IsEmpiricalBest`, `exists_empiricalBest`, `excess_risk_of_uniform`.
* `empiricalBest_excess_risk`, `found_gap_is_real`, `no_false_discovery`, `large_gap_is_found`.
* `pairLaw`, `pairFamily`, `groupReplyLaw_exampleModel`: the running example.
* `noisyNull_nondegenerate`: a candidate without a gap whose plug-in gap is noisy.
* `search_nondegenerate`: a search with `300` replies per group that selects the candidate with the
  nonzero gap.
-/

namespace LeanInterp.DifferentialTreatment.UniformDiscovery

open Finset Real

variable {B Y : Type*} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y] {K : ℕ}

/-! ### The gap is a discovery objective -/

/-- **The divergence on one axis**: the size of the difference between the means of coordinate `j`
under two laws on `ℝ^K`. It is meant for laws with finite support, such as behavior laws. It can
vanish for two different laws with equal means, so it is not a divergence in the strict sense. -/
noncomputable def axisDivergence (j : Fin K) : LawDivergence K :=
  fun P Q => |∑' z, P z * z j - ∑' z, Q z * z j|

omit [DecidableEq Y] in
/-- The mean of coordinate `j` under a behavior law is the rate of axis `j`. -/
theorem tsum_behaviorLaw_mul (Λ : Characterization Y K) (p : Y → ℝ) (j : Fin K) :
    ∑' z, behaviorLaw Λ p z * z j = axisMean Λ p j := by
  rw [tsum_eq_sum fun z hz => by rw [behaviorLaw_eq_zero_of_notMem Λ p hz, zero_mul]]
  exact sum_behaviorLaw_mul Λ p fun z => z j

omit [Fintype B] [DecidableEq Y] in
/-- **The size of a candidate's gap is its discovery objective** under the divergence on its
axis. -/
theorem discoveryObjective_axisDivergence (c : Candidate B Y K) (law : B → Y → ℝ) :
    discoveryObjective (axisDivergence c.axis) (law c.group)
      (equalRest c.grouping c.group law) c.axes = |c.gap law| := by
  rw [discoveryObjective, axisDivergence, tsum_behaviorLaw_mul, tsum_behaviorLaw_mul,
    Candidate.gap, rateGap, Pi.sub_apply]

omit [DecidableEq Y] in
/-- **Candidates of a matched design.** Take all groups of a matched design as one grouping, with
their reply laws under a model. The gap of a candidate is then the one-versus-rest gap of
`Gap.lean`, averaged over instructions. -/
theorem candidate_gap_matchedDesign {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    (d : MatchedDesign I B X) (f : I → ℝ) (llm : X → Y → ℝ) (two : 2 ≤ Fintype.card B) (C : B)
    (Λ : Characterization Y K) (j : Fin K) :
    Candidate.gap ⟨⟨univ, C, mem_univ C, by rwa [card_univ]⟩, Λ, j⟩ (groupReplyLaw d f llm) =
      meanGap f (cellRate d llm Λ) C j := by
  have rest : equalRest univ C (groupReplyLaw d f llm) = restReplyLaw d f llm C :=
    funext fun y => by rw [restReplyLaw_apply, equalRest_apply (mem_univ C), card_univ]
  rw [meanGap_cellRate, Candidate.gap, rateGap, Pi.sub_apply, rest]

/-! ### Selecting the empirically best candidate -/

/-- **An empirically best selection**: a rule that reads the reply pool and returns a candidate
whose plug-in gap is the largest in size. Ties may be broken in any way. -/
def IsEmpiricalBest {n : ℕ} {F : Type*} (c : F → Candidate B Y K)
    (best : (B × Fin n → Y) → F) : Prop :=
  ∀ ω t, |(c t).gap (empiricalLaw ω)| ≤ |(c (best ω)).gap (empiricalLaw ω)|

omit [Fintype B] in
/-- A nonempty finite family has an empirically best selection. -/
theorem exists_empiricalBest {n : ℕ} {F : Type*} [Finite F] [Nonempty F]
    (c : F → Candidate B Y K) : ∃ best : (B × Fin n → Y) → F, IsEmpiricalBest c best :=
  ⟨fun ω => (Finite.exists_max fun t => |(c t).gap (empiricalLaw ω)|).choose, fun ω =>
    (Finite.exists_max fun t => |(c t).gap (empiricalLaw ω)|).choose_spec⟩

/-- **From uniform accuracy to a nearly best winner.** If every estimate is within `r` of its true
value and `best` has the largest estimate, then no true value exceeds the true value of `best` by
more than `2 r`. -/
theorem excess_risk_of_uniform {F : Type*} {est val : F → ℝ} {r : ℝ}
    (close : ∀ t, |est t - val t| ≤ r) {best : F} (largest : ∀ t, est t ≤ est best) (t : F) :
    val t ≤ val best + 2 * r := by
  linarith [(abs_le.1 (close t)).1, (abs_le.1 (close best)).2, largest t]

/-- **An estimate above the radius is real.** If an estimate is within `r` of the true value and
exceeds `r` in size, then the true value has the same sign, and its size is at least the estimate's
size minus `r`. -/
theorem real_of_close {est val r : ℝ} (close : |est - val| ≤ r) (above : r < |est|) :
    |est| - r ≤ |val| ∧ 0 < est * val := by
  have lower : |est| - |val| ≤ r := (abs_sub_abs_le_abs_sub _ _).trans close
  refine ⟨by linarith, ?_⟩
  obtain ⟨below, beyond⟩ := abs_le.1 close
  rcases lt_abs.1 above with pos | neg
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

section Guarantees

variable {law : B → Y → ℝ} (hlaw : ∀ b, IsProbabilityVector (law b)) {n : ℕ} (hn : 0 < n)
  {F : Type*} [Fintype F] (c : F → Candidate B Y K) {δ : ℝ} (hδ : 0 < δ)

include hlaw hn hδ

/-- **Excess risk of the empirically best candidate.** With probability at least `1 - δ`, no
candidate of the family has a population gap that exceeds the winner's by more than
`2 √(log(2|F| / δ) / n)`. Gaps are compared in size. -/
theorem empiricalBest_excess_risk {best : (B × Fin n → Y) → F} (hbest : IsEmpiricalBest c best) :
    1 - δ ≤ probOf (replyPoolLaw law n) (fun ω => ∀ t, |(c t).gap law| ≤
      |(c (best ω)).gap law| + 2 * √(Real.log (2 * Fintype.card F / δ) / n)) :=
  (uniform_gap_bound hlaw hn c hδ).trans
    (probOf_mono (replyPoolLaw_isProbabilityVector hlaw n).1 fun ω close t =>
      excess_risk_of_uniform (fun t => (abs_abs_sub_abs_le _ _).trans (close t)) (hbest ω) t)

/-- **A plug-in gap above the radius is real.** With probability at least `1 - δ`, every candidate
whose plug-in gap exceeds `√(log(2|F| / δ) / n)` in size has a nonzero population gap of the same
sign. The size of the population gap is at least the size of the plug-in gap minus this radius. -/
theorem found_gap_is_real :
    1 - δ ≤ probOf (replyPoolLaw law n) (fun ω => ∀ t,
      √(Real.log (2 * Fintype.card F / δ) / n) < |(c t).gap (empiricalLaw ω)| →
        |(c t).gap (empiricalLaw ω)| - √(Real.log (2 * Fintype.card F / δ) / n) ≤ |(c t).gap law| ∧
          0 < (c t).gap (empiricalLaw ω) * (c t).gap law) :=
  (uniform_gap_bound hlaw hn c hδ).trans
    (probOf_mono (replyPoolLaw_isProbabilityVector hlaw n).1 fun _ close t above =>
      real_of_close (close t) above)

/-- **No false discovery, except with probability `δ`.** Consider the candidates whose population
gap is `0`. The probability that at least one of them has a plug-in gap above
`√(log(2|F| / δ) / n)` in size is at most `δ`. The bound holds whatever the gaps of the other
candidates are. Statisticians call this strong control of the **familywise error**, the probability
of at least one false discovery. -/
theorem no_false_discovery :
    probOf (replyPoolLaw law n) (fun ω => ∃ t, (c t).gap law = 0 ∧
      √(Real.log (2 * Fintype.card F / δ) / n) < |(c t).gap (empiricalLaw ω)|) ≤ δ :=
  probOf_le_of_excluded (replyPoolLaw_isProbabilityVector hlaw n)
    (found_gap_is_real hlaw hn c hδ) fun ω ⟨t, no_gap, above⟩ real => by
      have sign := (real t above).2
      rw [no_gap, mul_zero] at sign
      exact lt_irrefl _ sign

/-- **A large gap is found.** If some candidate has a population gap above
`2 √(log(2|F| / δ) / n)` in size, then with probability at least `1 - δ` the empirically best
candidate shows a plug-in gap above the radius, and its population gap is nonzero with the same
sign. -/
theorem large_gap_is_found {best : (B × Fin n → Y) → F} (hbest : IsEmpiricalBest c best) {t₀ : F}
    (large : 2 * √(Real.log (2 * Fintype.card F / δ) / n) < |(c t₀).gap law|) :
    1 - δ ≤ probOf (replyPoolLaw law n) (fun ω =>
      √(Real.log (2 * Fintype.card F / δ) / n) < |(c (best ω)).gap (empiricalLaw ω)| ∧
        0 < (c (best ω)).gap (empiricalLaw ω) * (c (best ω)).gap law) := by
  refine (uniform_gap_bound hlaw hn c hδ).trans
    (probOf_mono (replyPoolLaw_isProbabilityVector hlaw n).1 fun ω close => ?_)
  have lost : |(c t₀).gap law| - |(c t₀).gap (empiricalLaw ω)| ≤
      √(Real.log (2 * Fintype.card F / δ) / n) :=
    (abs_sub_abs_le_abs_sub _ _).trans ((abs_sub_comm _ _).trans_le (close t₀))
  have above : √(Real.log (2 * Fintype.card F / δ) / n) <
      |(c (best ω)).gap (empiricalLaw ω)| := by linarith [hbest ω t₀]
  exact ⟨above, (real_of_close (close (best ω)) above).2⟩

end Guarantees

/-- **Sanity check for `no_false_discovery`: a noisy candidate without a gap.** Two groups reply
with the same fair coin, so the population gap is `0`. With one reply per group, the plug-in gap is
not `0` with probability at least `1/2`. So a candidate without a gap can look different by
chance. -/
theorem noisyNull_nondegenerate :
    pairCandidate.gap (fun _ => evenLaw) = 0 ∧
      1 / 2 ≤ probOf (replyPoolLaw (fun _ : Fin 2 => evenLaw) 1)
        (fun ω => pairCandidate.gap (empiricalLaw ω) ≠ 0) := by
  have no_gap : pairCandidate.gap (fun _ => evenLaw) = 0 := by rw [pairCandidate_gap, sub_self]
  have pool := replyPoolLaw_isProbabilityVector (n := 1)
    fun _ : Fin 2 => singleReply_nondegenerate.2.1
  refine ⟨no_gap, ?_⟩
  -- A plug-in gap of `0` lies within every radius, and that has probability at most `1/2`.
  have quiet : probOf (replyPoolLaw (fun _ : Fin 2 => evenLaw) 1)
      (fun ω => pairCandidate.gap (empiricalLaw ω) = 0) ≤ 1 / 2 :=
    (probOf_mono pool.1 fun ω zero => by
      rw [zero, no_gap, sub_zero, abs_zero]
      exact Real.sqrt_nonneg _).trans rate_radius_fails_for_gaps
  linarith [probOf_add_not pool fun ω => pairCandidate.gap (empiricalLaw ω) = 0]

/-! ### Sanity check: a search that selects the right candidate -/

/-- The reply laws of the running example: group `0` gets `(1/2, 1/2)`, group `1` gets
`(1/4, 3/4)`. -/
noncomputable def pairLaw : Fin 2 → Fin 2 → ℝ := ![evenLaw, skewLaw]

/-- The reply laws of the running example are probability vectors. -/
theorem pairLaw_isProbabilityVector (b : Fin 2) : IsProbabilityVector (pairLaw b) := by
  fin_cases b
  · exact singleReply_nondegenerate.2.1
  · exact singleReply_nondegenerate.1

/-- The laws of the running example are the group reply laws of a small example model
(`exampleModel` in `Covert.lean`) in a matched design. So `candidate_gap_matchedDesign` applies to
them, with two groups. -/
theorem groupReplyLaw_exampleModel :
    groupReplyLaw (pairDesign Unit (Fin 2)) (fun _ => 1) exampleModel = pairLaw := by
  funext b
  fin_cases b
  · exact exampleModel_group0
  · exact exampleModel_laws.1

/-- A two-candidate search family. Candidate `0` scores every reply `0`, so it has no gap.
Candidate `1` asks whether the reply is `1`. -/
def pairFamily : Fin 2 → Candidate (Fin 2) (Fin 2) 1 :=
  ![{ pairCandidate with axes := ⟨fun _ _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩ }, pairCandidate]

/-- In the running example the population gaps of the two candidates are `0` and `1/4`. -/
theorem pairFamily_gaps : (pairFamily 0).gap pairLaw = 0 ∧ (pairFamily 1).gap pairLaw = 1 / 4 := by
  refine ⟨by simp [pairFamily, Candidate.gap, rateGap, axisMean], ?_⟩
  change pairCandidate.gap pairLaw = 1 / 4
  rw [pairCandidate_gap]
  norm_num [pairLaw, skewLaw, evenLaw]

/-- The numerical fact `log 40 < 4` behind the sanity checks. -/
theorem log_forty_lt : Real.log 40 < 4 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (4 : ℝ) = (4 : ℕ) * 1 by norm_num,
    Real.exp_natCast_mul]
  calc (40 : ℝ) < 2.7 ^ 4 := by norm_num
    _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4

/-- With `300` replies per group, two candidates and `δ = 1/10`, twice the radius is below the gap
`1/4`, because `log 40 < 4`. -/
theorem pairFamily_radius :
    2 * √(Real.log (2 * Fintype.card (Fin 2) / (1 / 10)) / (300 : ℕ)) < 1 / 4 := by
  have small : √(Real.log (2 * Fintype.card (Fin 2) / (1 / 10)) / (300 : ℕ)) < 1 / 8 := by
    rw [Real.sqrt_lt' (by norm_num), Fintype.card_fin]
    norm_num
    linarith [log_forty_lt]
  linarith

/-- **Sanity check: the search selects the right candidate.** With `300` replies per group, an
empirically best selection exists, and every such selection returns the candidate with the gap `1/4`
with probability at least `9/10`. All hypotheses of `large_gap_is_found` hold here. One candidate
has a nonzero gap and the other has none. -/
theorem search_nondegenerate :
    (∃ best : (Fin 2 × Fin 300 → Fin 2) → Fin 2, IsEmpiricalBest pairFamily best) ∧
      ∀ best : (Fin 2 × Fin 300 → Fin 2) → Fin 2, IsEmpiricalBest pairFamily best →
        1 - 1 / 10 ≤ probOf (replyPoolLaw pairLaw 300) (fun ω => best ω = 1) := by
  refine ⟨exists_empiricalBest pairFamily, fun best hbest => ?_⟩
  have found := large_gap_is_found pairLaw_isProbabilityVector (n := 300) (by norm_num) pairFamily
    (δ := 1 / 10) (by norm_num) hbest (t₀ := 1) (by
      rw [pairFamily_gaps.2]
      exact pairFamily_radius.trans_le (le_abs_self _))
  refine found.trans (probOf_mono
    (replyPoolLaw_isProbabilityVector pairLaw_isProbabilityVector 300).1 fun ω real => ?_)
  -- The candidate without a gap cannot be the winner, because the winner's gap is real.
  by_contra other
  have zero : best ω = 0 := by
    generalize best ω = b at other
    fin_cases b
    · rfl
    · exact absurd rfl other
  rw [zero, pairFamily_gaps.1, mul_zero] at real
  exact lt_irrefl _ real.2

end LeanInterp.DifferentialTreatment.UniformDiscovery
