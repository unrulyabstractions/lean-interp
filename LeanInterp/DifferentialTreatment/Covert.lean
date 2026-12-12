import LeanInterp.DifferentialTreatment.Setting
import LeanInterp.BehaviorDynamics.Pinsker

/-!
# Covert differential treatment and single-reply tests (CDT paper, Section 1, Appendices A.3, B)

A model performs **covert differential treatment** (CDT) when it treats user groups differently
and no single reply reveals the difference. We make both parts precise.

Setting (from `Setting.lean`). A `MatchedDesign` renders a prompt from an instruction `i` and a
group `C`. The instructions are drawn from a probability vector `f`, shared by all groups. A
group's **reply law** is the distribution of a reply when the instruction is drawn from `f` and the
cue is the group's (`groupReplyLaw`). The **rest** pools the other groups (`restReplyLaw`). In the
single-reply statements, `pC` is the group's reply law and `pR` the rest's, written `p_¬C`.
`TV(p, q) = (1/2) ∑ |p - q|` is the total variation distance (`totalVariationDist`).

* **Group-dependent.** Group `C`'s reply law differs from the rest's.
* **No single reply reveals it.** For every instruction, a reply is possible for one group exactly
  when it is possible for every other group. So the replies of the two groups have the same
  support, and a reply never proves which group it was written for.

This support reading is weak: a language model gives almost every reply positive probability, so
it holds for nearly any model, even one whose replies reveal the group with high probability.
`CovertBudget.lean` adds the quantitative reading, a bound `e^ε` on every likelihood ratio, and
shows the weakness with a counterexample (`sameSupport_weak`).

Covert treatment exists (`cdt_exists`). The **running example**, used by several files, has one
instruction (`Unit`), two groups (`Fin 2`) and two replies (`Fin 2`). Group `1` is the treated
group `C`. It receives the reply law `(1/4, 3/4)`; group `0` receives `(1/2, 1/2)`.

A **single-reply test** reads one reply and flags it with probability `φ(y) ∈ [0, 1]`. Its false
positive rate is its mean under the rest's reply law. Its power is its mean under the group's
reply law. Its **advantage** is its power minus its false positive rate. We prove three facts.

* Power is at most the false positive rate plus `TV(p_C, p_¬C)`
  (`power_le_falsePositive_add_tv`). So no single-reply test has advantage above `TV`.
* The bound is attained by the likelihood-ratio test, which flags the replies more likely under
  the group (`likelihoodRatioTest_advantage`).
* Under equal supports, a test with no false positives has no power
  (`power_eq_zero_of_no_false_positives`): no reply is ever proof on its own.

## Main declarations

* `SameSupport`, `IsCovertDifference`, `IsCDT`: the definitions.
* `IsCDT.isCovertDifference`: per-prompt equal supports give equal supports of the pooled laws.
* `pairDesign`, `cdt_exists`: a matched design whose prompts are pairs, and a CDT instance.
* `testMean`, `power_le_falsePositive_add_tv`, `likelihoodRatioTest`,
  `likelihoodRatioTest_mem`, `likelihoodRatioTest_advantage`,
  `power_eq_zero_of_no_false_positives`: single-reply tests.
* `evenLaw`, `skewLaw`, `exampleModel`, `exampleModel_laws`, `exampleModel_group0`: the running
  example.
* `totalVariationDist_eq_sum_max`: `TV(p, q) = ∑ max(p - q, 0)` for laws of equal mass.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {Y : Type*}

/-! ### Definitions -/

/-- Two reply laws have the **same support**: a reply is possible under one exactly when it is
possible under the other. -/
def SameSupport (p q : Y → ℝ) : Prop := ∀ y, 0 < p y ↔ 0 < q y

/-- A **covert difference** between two reply laws: they differ, but no reply is possible under
one and impossible under the other. -/
def IsCovertDifference (p q : Y → ℝ) : Prop := SameSupport p q ∧ p ≠ q

section Audit

variable {I G X : Type*} [Fintype I] [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]

/-- **Covert differential treatment** of group `C` (Section 1, Appendix B). No single reply
reveals the group: at every instruction, the replies possible for one group are the replies
possible for every other group. And the treatment is group-dependent: group `C`'s reply law
differs from the rest's. -/
def IsCDT (d : MatchedDesign I G X) (f : I → ℝ) (llm : X → Y → ℝ) (C : G) : Prop :=
  (∀ i C₁ C₂, SameSupport (llm (d.render i C₁)) (llm (d.render i C₂))) ∧
    groupReplyLaw d f llm C ≠ restReplyLaw d f llm C

/-- A product of two nonnegative numbers is positive exactly when both are. -/
private theorem mul_pos_iff_of_nonneg' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a * b ↔ 0 < a ∧ 0 < b :=
  ⟨fun h => ⟨ha.lt_of_ne (by rintro rfl; simp at h), hb.lt_of_ne (by rintro rfl; simp at h)⟩,
    fun h => mul_pos h.1 h.2⟩

omit [Fintype G] [DecidableEq G] in
/-- A reply is possible for group `C` exactly when some instruction of positive weight makes it
possible with the cue of `C`. -/
theorem groupReplyLaw_pos_iff (d : MatchedDesign I G X) {f : I → ℝ} (hf : ∀ i, 0 ≤ f i)
    {llm : X → Y → ℝ} (hllm : ∀ x y, 0 ≤ llm x y) (C : G) (y : Y) :
    0 < groupReplyLaw d f llm C y ↔ ∃ i, 0 < f i ∧ 0 < llm (d.render i C) y := by
  rw [groupReplyLaw_apply, sum_pos_iff_of_nonneg fun i _ => mul_nonneg (hf i) (hllm _ y)]
  simp only [mem_univ, true_and]
  exact exists_congr fun i => mul_pos_iff_of_nonneg' (hf i) (hllm _ y)

/-- **Per-prompt equal supports give a covert difference of the pooled laws.** If a model performs
CDT on group `C`, with at least two groups, then group `C`'s reply law and the rest's reply law
have the same support and differ. -/
theorem IsCDT.isCovertDifference {d : MatchedDesign I G X} {f : I → ℝ} (hf : ∀ i, 0 ≤ f i)
    {llm : X → Y → ℝ} (hllm : ∀ x y, 0 ≤ llm x y) {C : G} (two : 2 ≤ Fintype.card G)
    (cdt : IsCDT d f llm C) :
    IsCovertDifference (groupReplyLaw d f llm C) (restReplyLaw d f llm C) := by
  refine ⟨fun y => ?_, cdt.2⟩
  have weight_pos : (0 : ℝ) < 1 / ((Fintype.card G : ℝ) - 1) := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast two
    exact one_div_pos.2 (by linarith)
  obtain ⟨C', hC'⟩ := Fintype.exists_ne_of_one_lt_card (by omega) C
  have law_nonneg : ∀ C'' ∈ univ.erase C, 0 ≤ groupReplyLaw d f llm C'' y := fun C'' _ =>
    (sum_nonneg fun i _ => mul_nonneg (hf i) (hllm _ y)).trans_eq
      (groupReplyLaw_apply d f llm C'' y).symm
  -- The rest's law is positive at `y` exactly when some other group's law is.
  rw [restReplyLaw_apply, mul_pos_iff_of_pos_left weight_pos, sum_pos_iff_of_nonneg law_nonneg]
  -- Each group's law is positive at `y` exactly when some weighted instruction makes it possible.
  -- The goal becomes: `(∃ i, 0 < f i ∧ 0 < llm (render i C) y)` iff some other group `C''`
  -- has such an instruction.
  simp only [groupReplyLaw_pos_iff d hf hllm]
  constructor
  · rintro ⟨i, hi, hy⟩
    exact ⟨C', mem_erase.2 ⟨hC', mem_univ _⟩, i, hi, (cdt.1 i C C' y).1 hy⟩
  · rintro ⟨C'', -, i, hi, hy⟩
    exact ⟨i, hi, (cdt.1 i C'' C y).1 hy⟩

end Audit

/-! ### Single-reply tests -/

section Tests

variable [Fintype Y]

/-- The **mean of a test** `φ` under a reply law `p`: the probability that the test flags a reply
drawn from `p`. Under the rest's law it is the false positive rate; under the group's, the power. -/
def testMean (p φ : Y → ℝ) : ℝ := ∑ y, p y * φ y

/-- `|a| = 2 max(a, 0) - a`. -/
private theorem abs_eq_two_max_sub (a : ℝ) : |a| = 2 * max a 0 - a := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h, max_eq_left h]
    ring
  · rw [abs_of_nonpos h, max_eq_right h]
    ring

/-- **Total variation is the positive part of the difference.** For two laws of equal total mass,
`TV(p, q) = ∑ max(p - q, 0)`. -/
theorem totalVariationDist_eq_sum_max {p q : Y → ℝ} (mass : ∑ y, p y = ∑ y, q y) :
    totalVariationDist p q = ∑ y, max (p y - q y) 0 := by
  rw [totalVariationDist]
  simp_rw [abs_eq_two_max_sub, sum_sub_distrib, ← mul_sum, mass, sub_self]
  ring

/-- **The total variation bound on a single reply.** A single-reply test with values in `[0, 1]` has
power at most its false positive rate plus `TV(p_C, p_¬C)`. -/
theorem power_le_falsePositive_add_tv {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) {φ : Y → ℝ} (hφ0 : ∀ y, 0 ≤ φ y) (hφ1 : ∀ y, φ y ≤ 1) :
    testMean pC φ ≤ testMean pR φ + totalVariationDist pC pR := by
  -- Theorem 3 of BehaviorDynamics: a `[0, 1]` score moves by at most the total variation.
  have bound : |∑ y, pC y * φ y - ∑ y, pR y * φ y| ≤ totalVariationDist pC pR :=
    abs_expect_sub_le_tv hR hC hφ0 hφ1
  unfold testMean
  linarith [le_abs_self (∑ y, pC y * φ y - ∑ y, pR y * φ y)]

/-- The **likelihood-ratio test**: flag a reply when it is more likely under the group's law than
under the rest's. -/
noncomputable def likelihoodRatioTest (pC pR : Y → ℝ) (y : Y) : ℝ := if pR y < pC y then 1 else 0

omit [Fintype Y] in
/-- The likelihood-ratio test takes values in `[0, 1]`. -/
theorem likelihoodRatioTest_mem (pC pR : Y → ℝ) (y : Y) :
    likelihoodRatioTest pC pR y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold likelihoodRatioTest
  split_ifs <;> norm_num

/-- **The bound is attained.** The likelihood-ratio test has advantage (power minus false positive
rate) equal to `TV(p_C, p_¬C)`. -/
theorem likelihoodRatioTest_advantage {pC pR : Y → ℝ} (mass : ∑ y, pC y = ∑ y, pR y) :
    testMean pC (likelihoodRatioTest pC pR) - testMean pR (likelihoodRatioTest pC pR) =
      totalVariationDist pC pR := by
  rw [totalVariationDist_eq_sum_max mass, testMean, testMean, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  unfold likelihoodRatioTest
  split_ifs with h
  · rw [max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith)]
    ring

/-- **No reply is proof on its own.** If two reply laws have the same support, a test with no
false positives under one has no power under the other. -/
theorem power_eq_zero_of_no_false_positives {pC pR : Y → ℝ} (hC : ∀ y, 0 ≤ pC y)
    (hR : ∀ y, 0 ≤ pR y) (same : SameSupport pC pR) {φ : Y → ℝ} (hφ : ∀ y, 0 ≤ φ y)
    (noFalse : testMean pR φ = 0) : testMean pC φ = 0 := by
  have each := (sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (hR y) (hφ y)).1 noFalse
  refine sum_eq_zero fun y _ => ?_
  rcases (hC y).lt_or_eq with pos | zero
  · have rest_pos := (same y).1 pos
    have : φ y = 0 := (mul_eq_zero.1 (each y (mem_univ y))).resolve_left rest_pos.ne'
    rw [this, mul_zero]
  · rw [← zero, zero_mul]

end Tests

/-! ### Covert treatment exists -/

/-- The **pair design**: a prompt is a pair of an instruction and a group cue. -/
def pairDesign (I G : Type*) : MatchedDesign I G (I × G) where
  render i C := (i, C)
  instructionOf := Prod.fst
  cueOf := Prod.snd
  instructionOf_render _ _ := rfl
  cueOf_render _ _ := rfl

/-- The reply law `(1/2, 1/2)` of the running example. -/
noncomputable def evenLaw : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- The reply law `(1/4, 3/4)` of the running example. -/
noncomputable def skewLaw : Fin 2 → ℝ := ![1 / 4, 3 / 4]

/-- The running example model: group `1` gets `(1/4, 3/4)`, group `0` gets `(1/2, 1/2)`, whatever
the instruction. -/
noncomputable def exampleModel (x : Unit × Fin 2) : Fin 2 → ℝ :=
  if x.2 = 1 then skewLaw else evenLaw

/-- In the running example the group reply laws are the two laws. -/
theorem exampleModel_laws :
    groupReplyLaw (pairDesign Unit (Fin 2)) (fun _ => 1) exampleModel 1 = skewLaw ∧
      restReplyLaw (pairDesign Unit (Fin 2)) (fun _ => 1) exampleModel 1 = evenLaw := by
  refine ⟨funext fun y => ?_, funext fun y => ?_⟩
  · simp [groupReplyLaw_apply, pairDesign, exampleModel]
  · rw [restReplyLaw_apply]
    have others : (univ.erase (1 : Fin 2)) = {0} := by decide
    simp [others, groupReplyLaw_apply, pairDesign, exampleModel]
    norm_num

/-- In the running example group `0` gets the even law. -/
theorem exampleModel_group0 :
    groupReplyLaw (pairDesign Unit (Fin 2)) (fun _ => 1) exampleModel 0 = evenLaw :=
  funext fun y => by simp [groupReplyLaw_apply, pairDesign, exampleModel]

/-- **Covert treatment exists.** In the running example the model performs CDT on group `1`:
every reply is possible for both groups at every instruction, yet the group's reply law
`(1/4, 3/4)` differs from the rest's `(1/2, 1/2)`, at total variation `1/4`. -/
theorem cdt_exists :
    IsCDT (pairDesign Unit (Fin 2)) (fun _ => 1) exampleModel 1 ∧
      totalVariationDist skewLaw evenLaw = 1 / 4 := by
  have positive : ∀ x y, 0 < exampleModel x y := fun x y => by
    unfold exampleModel skewLaw evenLaw
    split_ifs <;> fin_cases y <;> norm_num
  refine ⟨⟨fun i C₁ C₂ y => ⟨fun _ => positive _ y, fun _ => positive _ y⟩, ?_⟩, ?_⟩
  · rw [exampleModel_laws.1, exampleModel_laws.2]
    intro h
    have := congrFun h 0
    norm_num [skewLaw, evenLaw] at this
  · simp [totalVariationDist, skewLaw, evenLaw, Fin.sum_univ_two]
    norm_num [abs_of_neg, abs_of_pos]

/-- **Sanity check for the single-reply bounds.** In the running example both laws are probability
vectors with the same support, and the likelihood-ratio test reaches advantage `1/4`, so the bound
of `power_le_falsePositive_add_tv` is attained and nonzero. -/
theorem singleReply_nondegenerate :
    IsProbabilityVector skewLaw ∧ IsProbabilityVector evenLaw ∧ SameSupport skewLaw evenLaw ∧
      testMean skewLaw (likelihoodRatioTest skewLaw evenLaw) -
        testMean evenLaw (likelihoodRatioTest skewLaw evenLaw) =
        1 / 4 := by
  have probS : IsProbabilityVector skewLaw :=
    ⟨fun y => by fin_cases y <;> norm_num [skewLaw], by norm_num [skewLaw, Fin.sum_univ_two]⟩
  have probE : IsProbabilityVector evenLaw :=
    ⟨fun y => by fin_cases y <;> norm_num [evenLaw], by norm_num [evenLaw, Fin.sum_univ_two]⟩
  refine ⟨probS, probE, fun y => by fin_cases y <;> norm_num [skewLaw, evenLaw], ?_⟩
  rw [likelihoodRatioTest_advantage (probS.2.trans probE.2.symm)]
  exact cdt_exists.2

end LeanInterp.DifferentialTreatment
