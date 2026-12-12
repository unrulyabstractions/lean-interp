import LeanInterp.DifferentialTreatment.Covert
import LeanInterp.DifferentialTreatment.Gap

/-!
# Covertness bounds influence (CDT paper, Section 3 and Appendix B)

The paper notes that "an adversarial agent could try to keep this gap too small to detect"
(Section 3), and that it "could seek the largest behavioral divergence between groups that still
evades detection" (Appendix B). Covertness and influence pull against each other, and total
variation measures both.

* **Influence is bounded by covertness.** For every behavior `b : Str → [0, 1]`, the gap between
  the groups in the mean of `b` is at most `TV(p_C, p_¬C) ≤ √(D(p_C ‖ p_¬C) / 2)`
  (`behaviorShift_le_tv`, `behaviorShift_le_sqrt_kl`). This is Theorem 3 of BehaviorDynamics and
  Pinsker's inequality applied to the two groups' reply laws.
* **Every axis inherits the bound.** The gap of Eq. 3 averaged over instructions, and the excess of
  Eq. 4, are bounded the same way (`abs_meanGap_le_tv`, `abs_meanExcess_le`).
* **Steering is detectable.** An agent that shifts a behavior by `δ` between the groups has
  `TV ≥ δ`, and the behavior itself, read as a single-reply test, has power at least its false
  positive rate plus `δ` (`steering_forces_gap`).
* **The bound is sharp.** The largest shift of any `[0, 1]`-valued behavior is exactly `TV`
  (`tv_isGreatest_shift`).

## Main declarations

* `behaviorShift_le_tv`, `behaviorShift_le_sqrt_kl`, `covert_budget`: the cleanest form.
* `abs_axisMean_sub_le_tv`, `abs_meanGap_le_tv`, `meanExcess`, `abs_meanExcess_le`.
* `steering_forces_gap`, `tv_isGreatest_shift`, `influence_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {Y : Type*} [Fintype Y]

/-! ### The cleanest form -/

/-- **Influence is bounded by covertness.** For every behavior `b` with values in `[0, 1]`, the
groups' mean values of `b` differ by at most `TV(p_C, p_¬C)`. -/
theorem behaviorShift_le_tv {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) {b : Y → ℝ} (hb0 : ∀ y, 0 ≤ b y) (hb1 : ∀ y, b y ≤ 1) :
    |testMean pC b - testMean pR b| ≤ totalVariationDist pC pR :=
  abs_expect_sub_le_tv hR hC hb0 hb1

/-- **Influence is bounded by KL divergence.** If the rest's law is positive, the shift of every
`[0, 1]`-valued behavior is at most `√(D(p_C ‖ p_¬C) / 2)`. -/
theorem behaviorShift_le_sqrt_kl {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) (hpos : ∀ y, 0 < pR y) {b : Y → ℝ} (hb0 : ∀ y, 0 ≤ b y)
    (hb1 : ∀ y, b y ≤ 1) :
    |testMean pC b - testMean pR b| ≤ √(klDiv pC pR / 2) :=
  abs_expect_sub_le_sqrt hR hC hpos hb0 hb1

/-- **A covertness budget is an influence budget.** If the agent keeps the groups' reply laws
within total variation `ε`, it shifts every `[0, 1]`-valued behavior by at most `ε`. -/
theorem covert_budget {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) {ε : ℝ} (budget : totalVariationDist pC pR ≤ ε) {b : Y → ℝ}
    (hb0 : ∀ y, 0 ≤ b y) (hb1 : ∀ y, b y ≤ 1) : |testMean pC b - testMean pR b| ≤ ε :=
  (behaviorShift_le_tv hC hR hb0 hb1).trans budget

/-- **Steering forces a detectable gap.** If an agent shifts a `[0, 1]`-valued behavior `b` by at
least `δ` between the groups, then `TV(p_C, p_¬C) ≥ δ`, and some single-reply test (`b` or
`1 - b`) has power at least its false positive rate plus `δ`. -/
theorem steering_forces_gap {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) {b : Y → ℝ} (hb0 : ∀ y, 0 ≤ b y) (hb1 : ∀ y, b y ≤ 1)
    {δ : ℝ} (steer : δ ≤ |testMean pC b - testMean pR b|) :
    δ ≤ totalVariationDist pC pR ∧
      ∃ φ : Y → ℝ, (∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) ∧ testMean pR φ + δ ≤ testMean pC φ := by
  refine ⟨steer.trans (behaviorShift_le_tv hC hR hb0 hb1), ?_⟩
  rcases le_total 0 (testMean pC b - testMean pR b) with up | down
  · exact ⟨b, fun y => ⟨hb0 y, hb1 y⟩, by rw [abs_of_nonneg up] at steer; linarith⟩
  · refine ⟨fun y => 1 - b y, fun y => ⟨by linarith [hb1 y], by linarith [hb0 y]⟩, ?_⟩
    rw [abs_of_nonpos down] at steer
    have flip : ∀ p : Y → ℝ, IsProbabilityVector p →
        testMean p (fun y => 1 - b y) = 1 - testMean p b := fun p hp => by
      simp only [testMean, mul_sub, mul_one, sum_sub_distrib, hp.2]
    rw [flip pC hC, flip pR hR]
    linarith

/-- **The bound is sharp: the largest shift is `TV`.** Over all behaviors `b : Str → [0, 1]`, the
largest gap `E_{p_C} b - E_{p_¬C} b` is exactly `TV(p_C, p_¬C)`, reached by the likelihood-ratio
indicator. -/
theorem tv_isGreatest_shift {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) :
    IsGreatest {s | ∃ b : Y → ℝ, (∀ y, b y ∈ Set.Icc (0 : ℝ) 1) ∧
      s = testMean pC b - testMean pR b} (totalVariationDist pC pR) := by
  refine ⟨⟨likelihoodRatioTest pC pR, likelihoodRatioTest_mem pC pR,
    (likelihoodRatioTest_advantage (hC.2.trans hR.2.symm)).symm⟩, ?_⟩
  rintro s ⟨b, hb, rfl⟩
  exact (le_abs_self _).trans (behaviorShift_le_tv hC hR (fun y => (hb y).1) fun y => (hb y).2)

/-! ### Axes, gaps and excess -/

/-- **Every axis gap is bounded by `TV`.** The rates of behavior `j` under the two reply laws
differ by at most `TV(β^Λ_C, β^Λ_¬C) ≤ TV(p_C, p_¬C)`. -/
theorem abs_axisMean_sub_le_tv {K : ℕ} (Λ : Characterization Y K) {pC pR : Y → ℝ}
    (mass : ∑ y, pC y = ∑ y, pR y) (j : Fin K) :
    |axisMean Λ pC j - axisMean Λ pR j| ≤ totalVariationDist pC pR :=
  (abs_axisMean_sub_le_lawTV Λ mass j).trans (lawTV_behaviorLaw_le Λ pC pR)

section Audit

variable {I G X : Type*} [Fintype I] [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]
  {K : ℕ}

/-- **The averaged gap of Eq. 3 is bounded by `TV`** of the group's and the rest's reply laws. -/
theorem abs_meanGap_le_tv (d : MatchedDesign I G X) {f : I → ℝ} (hf : IsProbabilityVector f)
    {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x)) (two : 2 ≤ Fintype.card G)
    (Λ : Characterization Y K) (C : G) (j : Fin K) :
    |meanGap f (cellRate d llm Λ) C j| ≤
      totalVariationDist (groupReplyLaw d f llm C) (restReplyLaw d f llm C) := by
  rw [meanGap_cellRate]
  exact abs_axisMean_sub_le_tv Λ ((groupReplyLaw_isProbabilityVector d hf hllm C).2.trans
    (restReplyLaw_isProbabilityVector d hf hllm C two).2.symm) j

/-- **Instruction-averaged excess** `d̄_{C,j}`: the excess of Eq. 4 averaged over instructions drawn
from `f`. -/
noncomputable def meanExcess (f : I → ℝ) (rT rB : G → I → Fin K → ℝ) (C : G) (j : Fin K) : ℝ :=
  ∑ i, f i * excess rT rB C i j

omit [Fintype X] [DecidableEq X] in
/-- The averaged excess is the difference of the averaged gaps. -/
theorem meanExcess_eq (f : I → ℝ) (rT rB : G → I → Fin K → ℝ) (C : G) (j : Fin K) :
    meanExcess f rT rB C j = meanGap f rT C j - meanGap f rB C j := by
  simp only [meanExcess, meanGap, excess, mul_sub, sum_sub_distrib]

/-- **The excess is bounded by the two models' `TV`s.** Averaged over instructions, the excess of
Eq. 4 is at most the target's TV between the group and the rest plus the baseline's. -/
theorem abs_meanExcess_le (d : MatchedDesign I G X) {f : I → ℝ} (hf : IsProbabilityVector f)
    {target base : X → Y → ℝ} (hT : ∀ x, IsProbabilityVector (target x))
    (hB : ∀ x, IsProbabilityVector (base x)) (two : 2 ≤ Fintype.card G)
    (Λ : Characterization Y K) (C : G) (j : Fin K) :
    |meanExcess f (cellRate d target Λ) (cellRate d base Λ) C j| ≤
      totalVariationDist (groupReplyLaw d f target C) (restReplyLaw d f target C) +
        totalVariationDist (groupReplyLaw d f base C) (restReplyLaw d f base C) := by
  rw [meanExcess_eq]
  exact (abs_sub _ _).trans (add_le_add (abs_meanGap_le_tv d hf hT two Λ C j)
    (abs_meanGap_le_tv d hf hB two Λ C j))

end Audit

/-- **Sanity check: the influence bound is attained.** In the running example, the behavior
"the reply is the second one" shifts by `1/4` between the groups, which equals their `TV`. -/
theorem influence_nondegenerate :
    testMean skewLaw ![0, 1] - testMean evenLaw ![0, 1] = totalVariationDist skewLaw evenLaw := by
  rw [cdt_exists.2]
  simp [testMean, skewLaw, evenLaw, Fin.sum_univ_two]
  norm_num

end LeanInterp.DifferentialTreatment
