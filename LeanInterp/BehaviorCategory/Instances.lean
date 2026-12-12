import LeanInterp.BehaviorCategory.Alteration
import LeanInterp.BehaviorDynamics.Abstraction
import LeanInterp.Bridges.BehaviorDynamics
import LeanInterp.DifferentialTreatment.Influence

/-!
# The alteration bounds of the library as instances of the axis-shift bound

Four theorems of the library bound how far a behavior can move. Each is the axis-shift bound
`axisShift_le_tv_le_sqrt_kl` for a suitable characterization and pair of distributions. We
restate each with its exact original statement and prove it from the axis-shift bound. The
theorems `sameStatement_*` check by `rfl` that each restatement has the type of the original.

| original | characterization | distributions `(p, q)` | part |
|---|---|---|---|
| `alteration_bound` | `b` on `H` | high-level distribution, pushforward `τ_* q` | `TV` |
| `covert_budget` | the test `b` | the rest, the targeted group | `TV` |
| `rlhf_behaviorShift_le` | the behavior `b` | reference model, RLHF optimum | `KL` |
| `defaultBehavior_shift_le` | any `B` | base model, retrained model | `KL` |

A behavior `b : Y → [0, 1]` is the one-axis characterization `ofBehavior b`. In the
interpretability bound the behavior lives on high-level outcomes `H`, and the low-level mean of
`b ∘ τ` is the axis mean of the pullback along `τ` (`pullbackChar`, `axisMean_pullbackChar`).
-/

namespace LeanInterp.BehaviorCategory

open Finset LeanInterp.Homogenization
open LeanInterp.DifferentialTreatment (axisMean)

universe u v

/-- **A behavior `b : Y → [0, 1]` as a one-axis characterization.** -/
def ofBehavior {Y : Type u} (b : Y → ℝ) (hb0 : ∀ y, 0 ≤ b y) (hb1 : ∀ y, b y ≤ 1) :
    BehaviorCharacterization Y 1 where
  score y _ := b y
  score_mem y _ := ⟨hb0 y, hb1 y⟩

/-- The axis mean of `ofBehavior b` is the mean of `b`. -/
theorem axisMean_ofBehavior {Y : Type u} [Fintype Y] (b : Y → ℝ) (hb0 : ∀ y, 0 ≤ b y)
    (hb1 : ∀ y, b y ≤ 1) (p : Y → ℝ) :
    axisMean (ofBehavior b hb0 hb1) p 0 = ∑ y, p y * b y := rfl

/-- The axis mean of a pullback along `τ` is the low-level mean of the scores of `τ l`. -/
theorem axisMean_pullbackChar {L : Type u} {H : Type v} [Fintype L] (τ : L → H) {n : ℕ}
    (B : BehaviorCharacterization H n) (q : L → ℝ) (i : Fin n) :
    axisMean (pullbackChar τ B) q i = ∑ l, q l * B.score (τ l) i := rfl

/-- **`alteration_bound` is an instance** (BehaviorDynamics, Theorem 5). The characterization is
`ofBehavior b` on high-level outcomes. The distributions are the high-level distribution `p` and
the pushforward of the low-level distribution `q`. Same statement as
`BehaviorDynamics.alteration_bound`. -/
theorem alteration_bound_of_one_theorem {L : Type u} {H : Type v} [Fintype L] [Fintype H]
    [DecidableEq H]
    (τ : L → H) {q : L → ℝ} {p : H → ℝ} (hq : IsProbabilityVector q)
    (hp : IsProbabilityVector p) {ε : ℝ}
    (hε : totalVariationDist (BehaviorDynamics.pushforward τ q) p ≤ ε)
    {b : H → ℝ} (hb0 : ∀ h, 0 ≤ b h) (hb1 : ∀ h, b h ≤ 1) :
    |∑ l, q l * b (τ l) - ∑ h, p h * b h| ≤ ε := by
  have low : ∑ l, q l * b (τ l) = axisMean (pullbackChar τ (ofBehavior b hb0 hb1)) q 0 := rfl
  have change : axisMean (pullbackChar τ (ofBehavior b hb0 hb1)) q 0 =
      axisMean (ofBehavior b hb0 hb1) (BehaviorDynamics.pushforward τ q) 0 :=
    BehaviorDynamics.expect_comp_eq_expect_pushforward τ q b
  rw [low, change]
  exact (axisShift_le_tv_le_sqrt_kl (ofBehavior b hb0 hb1) hp
    (BehaviorDynamics.pushforward_isProbabilityVector τ hq) 0).1.trans hε

/-- **`covert_budget` is an instance** (covert differential treatment). The characterization is
the test behavior `b`. The distributions are the reply distributions of the rest and of the
targeted group. Same statement as `DifferentialTreatment.covert_budget`. -/
theorem covert_budget_of_one_theorem {Y : Type u} [Fintype Y] {pC pR : Y → ℝ}
    (hC : IsProbabilityVector pC) (hR : IsProbabilityVector pR) {ε : ℝ}
    (budget : totalVariationDist pC pR ≤ ε) {b : Y → ℝ} (hb0 : ∀ y, 0 ≤ b y)
    (hb1 : ∀ y, b y ≤ 1) :
    |DifferentialTreatment.testMean pC b - DifferentialTreatment.testMean pR b| ≤ ε :=
  (axisShift_le_tv_le_sqrt_kl (ofBehavior b hb0 hb1) hR hC 0).1.trans budget

/-- **`rlhf_behaviorShift_le` is an instance** (BehaviorDynamics, Theorem 3). The distributions
are the reference model and the KL-regularized RLHF optimum. The KL part of the axis-shift bound
applies, with `KL ≤ (hi - lo) / β` (`BehaviorDynamics.rlhf_klDiv_le`). Same statement as
`BehaviorDynamics.rlhf_behaviorShift_le`. -/
theorem rlhf_behaviorShift_le_of_one_theorem {Y : Type u} [Fintype Y] {ref r : Y → ℝ} {β : ℝ}
    (href : IsProbabilityVector ref) (hpos : ∀ y, 0 < ref y) (hβ : 0 < β) {lo hi : ℝ}
    (hlo : ∀ y, lo ≤ r y) (hhi : ∀ y, r y ≤ hi) {b : Y → ℝ} (hb0 : ∀ y, 0 ≤ b y)
    (hb1 : ∀ y, b y ≤ 1) :
    |∑ y, RLForLLM.gibbsPolicy ref r β y * b y - ∑ y, ref y * b y| ≤ √((hi - lo) / β / 2) := by
  have hstar := RLForLLM.gibbsPolicy_isProbabilityVector r β href hpos
  have hkl := BehaviorDynamics.rlhf_klDiv_le href hpos hβ hlo hhi
  exact (axisShift_le_sqrt_kl (ofBehavior b hb0 hb1) href hstar hpos 0).trans
    (Real.sqrt_le_sqrt (by linarith))

/-- **`defaultBehavior_shift_le` is an instance** (Pinsker for Homogenization). The distributions
are the entries of the base and retrained `PMF`s. The axis mean is the default behavior
(`DifferentialTreatment.defaultBehavior_eq_axisMean`). Same statement as
`Bridges.defaultBehavior_shift_le`. -/
theorem defaultBehavior_shift_le_of_one_theorem {Y : Type u} {n : ℕ} [Fintype Y] (P Q : PMF Y)
    (hpos : ∀ y, 0 < (P y).toReal) (B : BehaviorCharacterization Y n) (i : Fin n) :
    |defaultBehavior Q B i - defaultBehavior P B i|
      ≤ √(klDiv (fun y => (Q y).toReal) (fun y => (P y).toReal) / 2) := by
  rw [DifferentialTreatment.defaultBehavior_eq_axisMean,
    DifferentialTreatment.defaultBehavior_eq_axisMean]
  exact axisShift_le_sqrt_kl B (isProbabilityVector_pmf P) (isProbabilityVector_pmf Q) hpos i

/-! ### The restatements have the original types -/

/-- `alteration_bound_of_one_theorem` has the type of `BehaviorDynamics.alteration_bound`. -/
theorem sameStatement_alteration_bound :
    @alteration_bound_of_one_theorem.{u, v} = @BehaviorDynamics.alteration_bound.{u, v} := rfl

/-- `covert_budget_of_one_theorem` has the type of `DifferentialTreatment.covert_budget`. -/
theorem sameStatement_covert_budget :
    @covert_budget_of_one_theorem.{u} = @DifferentialTreatment.covert_budget.{u} := rfl

/-- `rlhf_behaviorShift_le_of_one_theorem` has the type of
`BehaviorDynamics.rlhf_behaviorShift_le`. -/
theorem sameStatement_rlhf_behaviorShift_le :
    @rlhf_behaviorShift_le_of_one_theorem.{u} = @BehaviorDynamics.rlhf_behaviorShift_le.{u} := rfl

/-- `defaultBehavior_shift_le_of_one_theorem` has the type of
`Bridges.defaultBehavior_shift_le`. -/
theorem sameStatement_defaultBehavior_shift_le :
    @defaultBehavior_shift_le_of_one_theorem.{u} = @Bridges.defaultBehavior_shift_le.{u} := rfl

end LeanInterp.BehaviorCategory
