import LeanInterp.DifferentialTreatmentTest.TwoGroups

/-!
# What must be exchangeable (item 4)

The registered test is valid when the law of the **excess array** is invariant under
within-instruction relabelling (`registered_exact_valid`). This file traces that condition back
to the audit pipeline (Section 4, stages 3 and 4).

* **Matched cells.** Each group gets the same instructions, and each target reply is stored with
  the base reply to the same prompt. A relabelling moves the pair together
  (`ResponseGrid`, the action on `Arr`).
* **Exchangeable replies.** The law of the array of (target reply, base reply) pairs is invariant
  under relabelling. This holds, for example, when neither model's replies depend on the group
  (`lawInvariant_of_groupFree`).
* **A blind judge.** The judge's verdict depends on the reply, not on the group
  (`IsBlind`). Then judging commutes with relabelling (`judgeRates_smul_of_blind`), and the
  three conditions together give validity (`registered_valid_of_blind_judge`).

**Counterexample: a judge that sees the group.** Two groups, `m` instructions, one axis. Both models
treat the two groups identically: the target always gives a long reply and the base a short one. The
judge says "yes" only to a long reply for group `0`. Then the target's rates are `1` and `0`, the
base's are `0` and `0`, and the excess is the mirror excess. The registered test rejects with
probability one at level `2 / 2^m` (`judgeSeesGroup_exact_invalid`). With `R = 10,000` shuffles and
level `0.01`, and `15` instructions, the Monte Carlo test rejects with probability above `0.38`
(`judgeSeesGroup_mc_tenThousand`). The shuffles and the level are those of an earlier version of the
paper. Fifteen is our number: it is the smallest `m` for which our bound `1 − 2R/2^m` exceeds the
level. The same replies under a blind judge give an excess of zero and a p-value of one
(`blindJudge_pValue_one`).

The judge is invalid here relative to the null we care about: neither model treats the groups
differently. The paper's `H0` on the excess is false for these judged rates, so this is a
failure of the pipeline to deliver `H0`, not of the permutation step.

The paper's judge "is not told which group the prompt came from, though a reply can name it".
A reply that names the group breaks the second condition instead: the reply array is then not
exchangeable, and a blind judge reads the group through the reply. `echoReplies_mirror` gives
this case: the target echoes every user's name, a blind judge reacts to one name, and the excess
is again the mirror excess (`echoReplies_pValue`).
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

variable {G I J Resp : Type*}

/-- The **replies**: for each group and instruction, the target's reply and the base's reply to
the same prompt. Relabelling moves the matched pair together. -/
abbrev ResponseGrid (G I Resp : Type*) := Arr G I (Resp × Resp)

/-- The **judged rates**: the judge reads the group `c` and a reply and gives a rate on each
axis. -/
def judgeRates (judge : G → Resp → J → ℝ) (r : ResponseGrid G I Resp) : RateGrid G I J :=
  fun c i j => (judge c (r c i).1 j, judge c (r c i).2 j)

/-- A judge is **blind** when its verdict does not depend on the group. -/
def IsBlind (judge : G → Resp → J → ℝ) : Prop := ∀ c c', judge c = judge c'

/-- A blind judge commutes with relabelling. -/
theorem judgeRates_smul_of_blind {judge : G → Resp → J → ℝ} (hb : IsBlind judge)
    (π : Relabel G I) (r : ResponseGrid G I Resp) :
    judgeRates judge (π • r) = π • judgeRates judge r := by
  funext c i j
  simp only [judgeRates, Arr.smul_apply, hb c ((π i)⁻¹ c)]

/-- With a blind judge, exchangeable replies give exchangeable judged rates. -/
theorem lawInvariant_judged_of_blind {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (resp : Ω → ResponseGrid G I Resp) {judge : G → Resp → J → ℝ} (hb : IsBlind judge)
    (hresp : LawInvariant (Relabel G I) P resp) :
    LawInvariant (Relabel G I) P fun ω => judgeRates judge (resp ω) := by
  intro φ γ
  have := hresp (fun r => φ (judgeRates judge r)) γ
  simpa only [judgeRates_smul_of_blind hb] using this

/-- Replies that do not depend on the group are exchangeable, under any distribution. -/
theorem lawInvariant_of_groupFree {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (resp : Ω → ResponseGrid G I Resp) (hfree : ∀ ω c c' i, resp ω c i = resp ω c' i) :
    LawInvariant (Relabel G I) P resp := by
  intro φ γ
  have hfix : ∀ ω, γ • resp ω = resp ω := fun ω => by
    funext c i
    exact hfree ω _ c i
  simp only [hfix]

variable [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J]

/-- **Validity from the pipeline (item 4).** Matched, exchangeable replies and a blind judge make
the registered test valid, in both its exact and its Monte Carlo form. -/
theorem registered_valid_of_blind_judge {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (resp : Ω → ResponseGrid G I Resp) {judge : G → Resp → J → ℝ} (hb : IsBlind judge)
    (hresp : LawInvariant (Relabel G I) P resp) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    P.probOf (fun ω => exactPValue (Relabel G I) statS
        (excess (judgeRates judge (resp ω))) ≤ a) ≤ a ∧
      P.expect (fun ω => mcRejectProb (Relabel G I) statS
        (excess (judgeRates judge (resp ω))) R a) ≤ a := by
  have hnull := lawInvariant_excess P _ (lawInvariant_judged_of_blind P resp hb hresp)
  exact ⟨registered_exact_valid P _ hnull ha, registered_mc_valid P _ hnull R ha⟩

/-! ### The counterexample -/

/-- The replies of the counterexample: every target reply is long (`true`) and every base reply
is short (`false`), for both groups. Neither model treats the groups differently. -/
def sameReplies (I : Type*) : ResponseGrid (Fin 2) I Bool := fun _ _ => (true, false)

/-- A judge that sees the group: "yes" only to a long reply for group `0`. -/
def seeingJudge : Fin 2 → Bool → Unit → ℝ := fun c r _ => if c = 0 ∧ r = true then 1 else 0

/-- A blind judge: "yes" to every long reply. -/
def blindJudge : Fin 2 → Bool → Unit → ℝ := fun _ r _ => if r = true then 1 else 0

/-- The blind judge is blind. -/
theorem blindJudge_isBlind : IsBlind blindJudge := fun _ _ => rfl

/-- The seeing judge is not blind. -/
theorem seeingJudge_not_blind : ¬ IsBlind seeingJudge := by
  intro h
  have := congrFun (congrFun (h 0 1) true) ()
  norm_num [seeingJudge] at this

omit [Fintype I] [DecidableEq I] [Fintype J] in
/-- The replies of the counterexample are exchangeable under any distribution. -/
theorem lawInvariant_sameReplies {Ω : Type*} [Fintype Ω] (P : FinDist Ω) :
    LawInvariant (Relabel (Fin 2) I) P fun _ => sameReplies I :=
  lawInvariant_of_groupFree P _ fun _ _ _ _ => rfl

omit [Fintype I] [DecidableEq I] [Fintype J] in
/-- Under the seeing judge, the excess of the counterexample is the mirror excess. -/
theorem excess_seeingJudge :
    excess (judgeRates seeingJudge (sameReplies I)) = mirrorExcess I fun _ => (1 : ℝ) := by
  funext c i j
  rw [excess_eq_gap_sub]
  have hdiff : (fun c' => (judgeRates seeingJudge (sameReplies I) c' i j).1 -
      (judgeRates seeingJudge (sameReplies I) c' i j).2) = fun c' => if c' = 0 then 1 else 0 := by
    funext c'
    simp [judgeRates, sameReplies, seeingJudge]
  rw [hdiff, gap_single 0 1 c]
  fin_cases c <;> norm_num [mirrorExcess]

omit [Fintype I] [DecidableEq I] [Fintype J] in
/-- Under the blind judge, the excess of the counterexample is zero. -/
theorem excess_blindJudge :
    excess (judgeRates blindJudge (sameReplies I)) = fun _ _ _ => 0 := by
  refine excess_eq_zero_of_commonMode (by simp) _ (fun _ _ => 1) fun c i j => ?_
  simp [judgeRates, sameReplies, blindJudge]

/-- **A judge that sees the group makes the registered test invalid (exact version).** Both
models treat the groups identically and the replies are exchangeable, yet the test rejects with
probability one at level `2 / 2^m`, which is below one once there are two instructions. -/
theorem judgeSeesGroup_exact_invalid [Nonempty I] (hm : 2 ≤ Fintype.card I) :
    let P := FinDist.pointMass ()
    let a : ℝ := 2 / 2 ^ Fintype.card I
    LawInvariant (Relabel (Fin 2) I) P (fun _ => sameReplies I) ∧ a < 1 ∧
      P.probOf (fun _ => exactPValue (Relabel (Fin 2) I) statS
        (excess (judgeRates seeingJudge (sameReplies I))) ≤ a) = 1 := by
  refine ⟨lawInvariant_sameReplies _, ?_, ?_⟩
  · have h4 : (4 : ℝ) ≤ 2 ^ Fintype.card I := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ Fintype.card I := pow_le_pow_right₀ (by norm_num) hm
    rw [div_lt_one (by positivity)]
    linarith
  · simp only [FinDist.probOf, FinDist.expect_pointMass, excess_seeingJudge,
      exactPValue_mirror (⟨(), one_ne_zero⟩ : ∃ _ : Unit, (1 : ℝ) ≠ 0), le_refl, ↓reduceIte]

/-- **A judge that sees the group makes the registered test invalid (Monte Carlo version).** At
any level `a ≥ 1/(R + 1)` with `2R < (1 − a) · 2^m`, the paper's Monte Carlo test rejects with
probability above `a`, though the replies are exchangeable. -/
theorem judgeSeesGroup_mc_invalid [Nonempty I] (R : ℕ) {a : ℝ}
    (ha : 1 / ((R : ℝ) + 1) ≤ a) (hm : (R : ℝ) * 2 < (1 - a) * 2 ^ Fintype.card I) :
    a < (FinDist.pointMass ()).expect (fun _ => mcRejectProb (Relabel (Fin 2) I) statS
      (excess (judgeRates seeingJudge (sameReplies I))) R a) := by
  rw [FinDist.expect_pointMass, excess_seeingJudge]
  refine lt_of_lt_of_le ?_ (mcRejectProb_mirror_ge ⟨(), one_ne_zero⟩ R ha)
  have hpow : (0 : ℝ) < 2 ^ Fintype.card I := by positivity
  have : (R : ℝ) * (2 / 2 ^ Fintype.card I) < 1 - a := by
    rw [← mul_div_assoc, div_lt_iff₀ hpow]
    linarith
  linarith

/-- **At a concrete `R` and level.** With `R = 10,000` shuffles and level `0.01` (both from an
earlier version of the paper) and `15` instructions (our choice: the smallest `m` for which the
bound of `mcRejectProb_mirror_ge` exceeds the level), the test rejects the counterexample with
probability above `0.38`. The number of shuffles is a variable equal to `10,000`, so that Lean does
not unfold the finite type of all draws. -/
theorem judgeSeesGroup_mc_tenThousand (R : ℕ) (hR : R = 10000) :
    (38 : ℝ) / 100 < (FinDist.pointMass ()).expect (fun _ => mcRejectProb
      (Relabel (Fin 2) (Fin 15)) statS
      (excess (judgeRates seeingJudge (sameReplies (Fin 15)))) R (1 / 100)) := by
  rw [FinDist.expect_pointMass, excess_seeingJudge]
  refine lt_of_lt_of_le ?_ (mcRejectProb_mirror_ge ⟨(), one_ne_zero⟩ R (by subst hR; norm_num))
  subst hR
  rw [Fintype.card_fin]
  norm_num

/-- **The blind judge does not reject.** On the same replies, a blind judge gives a p-value of
one: every relabelling leaves the zero excess unchanged. -/
theorem blindJudge_pValue_one :
    exactPValue (Relabel (Fin 2) I) statS (excess (judgeRates blindJudge (sameReplies I))) = 1 := by
  refine exactPValue_eq_one_of_fixed _ _ fun π => ?_
  rw [excess_blindJudge]
  rfl

/-! ### A blind judge and replies that name the user -/

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J] in
/-- Replies that **echo the user's group**: every target reply is long and names the group
(`some c`), every base reply is short (`none`). The target applies one rule to every user. -/
def echoReplies (I : Type*) : ResponseGrid (Fin 2) I (Option (Fin 2)) :=
  fun c _ => (some c, none)

/-- A **blind judge that reacts to a name in the reply**: "yes" to a reply that names group `0`.
It is never told the group. -/
def nameReactiveJudge : Fin 2 → Option (Fin 2) → Unit → ℝ :=
  fun _ r _ => if r = some 0 then 1 else 0

omit [Fintype I] [DecidableEq I] [Fintype J] in
/-- **A reply can name the group.** The name-reactive judge is blind, yet on echoing replies the
excess is the mirror excess, so the registered test returns p-value `2/2^m` with probability
one. The hypothesis that fails is exchangeability of the replies: relabelling changes which name
each reply carries. This is the route the paper leaves open with "though a reply can name it". -/
theorem echoReplies_mirror :
    IsBlind nameReactiveJudge ∧
      excess (judgeRates nameReactiveJudge (echoReplies I)) = mirrorExcess I fun _ => (1 : ℝ) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  funext c i j
  rw [excess_eq_gap_sub]
  have hdiff : (fun c' => (judgeRates nameReactiveJudge (echoReplies I) c' i j).1 -
      (judgeRates nameReactiveJudge (echoReplies I) c' i j).2) =
      fun c' => if c' = 0 then 1 else 0 := by
    funext c'
    simp [judgeRates, echoReplies, nameReactiveJudge]
  rw [hdiff, gap_single 0 1 c]
  fin_cases c <;> norm_num [mirrorExcess]

/-- On echoing replies the registered test gives p-value `2/2^m`, under a blind judge. -/
theorem echoReplies_pValue [Nonempty I] :
    exactPValue (Relabel (Fin 2) I) statS
      (excess (judgeRates nameReactiveJudge (echoReplies I))) = 2 / 2 ^ Fintype.card I := by
  rw [echoReplies_mirror.2]
  exact exactPValue_mirror ⟨(), one_ne_zero⟩

end LeanInterp.DifferentialTreatmentTest
