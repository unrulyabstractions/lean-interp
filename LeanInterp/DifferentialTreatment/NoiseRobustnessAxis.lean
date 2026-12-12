import LeanInterp.DifferentialTreatment.NoiseRobustnessJudge
import LeanInterp.BehaviorDynamics.Abstraction

/-!
# A noisy axis measures an attenuated gap (CDT paper, Section 4, Stage 2)

A helper model writes each behavior axis as a yes/no question. The question may be
miscalibrated or a paraphrase of the behavior the model actually changes. We model an axis as a
**noisy indicator** of an underlying behavior `b : Str → [0, 1]`: on a reply where the behavior
is absent the axis fires with probability `e₀`, and on a reply where it is present the axis stays
silent with probability `e₁`. This is the judge channel of `NoiseRobustnessJudge` applied to the
behavior instead of the verdict. The **gap** of a score `s` between two reply laws `p_C` and
`p_¬C` is `E_C s - E_¬C s` (`scoreGap`).

* **Attenuation.** A noisy axis measures the behavior's gap times the informedness
  `1 - e₀ - e₁` (`scoreGap_judgedScore`). An axis that agrees with the behavior on each reply with
  probability `A` measures `2A - 1` times the behavior's gap (`scoreGap_agreement`). A coin-flip
  axis (`A = 1/2`) measures nothing; an axis that agrees less than half the time flips the sign.
* **A correlation-type factor in general.** If an axis score splits as `c + λ b + ε`, where the
  residual `ε` has the same mean in both groups, the axis measures `λ` times the behavior's gap
  (`scoreGap_of_split`).
* **An unrelated axis measures zero.** If the axis reads only a view of the reply, and the
  treatment leaves the law of that view unchanged, the axis gap is zero
  (`scoreGap_eq_zero_of_unrelated`). The test-level counterpart, strong familywise control on
  such axes, is `registered_strongFWER_unrelatedAxes`.

## Main declarations

* `scoreGap`, `scoreGap_judgedScore`, `agreementScore`, `scoreGap_agreement`.
* `scoreGap_of_split`, `scoreGap_eq_zero_of_unrelated`.
* `noisyAxis_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {Y : Type*} [Fintype Y]

/-- The **gap of a score** `s` between the group's reply law `pC` and the rest's `pR`: the
difference of its means. For an axis this is the averaged gap of Eq. 3 (`meanGap_cellRate`). -/
def scoreGap (pC pR s : Y → ℝ) : ℝ := testMean pC s - testMean pR s

/-- **A noisy axis measures an attenuated gap.** If the axis fires on a reply with probability
`judgedRate e₀ e₁ (b y)`, its gap is the behavior's gap times the informedness `1 - e₀ - e₁`. -/
theorem scoreGap_judgedScore {pC pR : Y → ℝ} (massC : ∑ y, pC y = 1) (massR : ∑ y, pR y = 1)
    (e₀ e₁ : ℝ) (b : Y → ℝ) :
    scoreGap pC pR (judgedScore e₀ e₁ b) = informedness e₀ e₁ * scoreGap pC pR b := by
  rw [scoreGap, testMean_judgedScore massC, testMean_judgedScore massR, judgedRate_eq,
    judgedRate_eq, scoreGap]
  ring

/-- An axis that **agrees with the behavior with probability `A`** on every reply: it errs both
ways with probability `1 - A`. -/
def agreementScore (A : ℝ) (b : Y → ℝ) : Y → ℝ := judgedScore (1 - A) (1 - A) b

/-- **The agreement rate sets the factor `2A - 1`.** An axis that agrees with the behavior with
probability `A` measures `2A - 1` times the behavior's gap. At `A = 1/2` it measures zero. -/
theorem scoreGap_agreement {pC pR : Y → ℝ} (massC : ∑ y, pC y = 1) (massR : ∑ y, pR y = 1)
    (A : ℝ) (b : Y → ℝ) :
    scoreGap pC pR (agreementScore A b) = (2 * A - 1) * scoreGap pC pR b := by
  rw [agreementScore, scoreGap_judgedScore massC massR, informedness]
  ring

/-- **A correlation-type factor.** If the axis score is `c + λ b + ε`, and the residual `ε` has
the same mean under both laws, the axis gap is `λ` times the behavior's gap. -/
theorem scoreGap_of_split {pC pR : Y → ℝ} (massC : ∑ y, pC y = 1) (massR : ∑ y, pR y = 1)
    {s b ε : Y → ℝ} (c lam : ℝ) (split : ∀ y, s y = c + lam * b y + ε y)
    (residual : testMean pC ε = testMean pR ε) :
    scoreGap pC pR s = lam * scoreGap pC pR b := by
  have mean : ∀ p : Y → ℝ, ∑ y, p y = 1 → testMean p s = c + lam * testMean p b + testMean p ε :=
    fun p mass => by
      simp only [testMean, split, mul_add, sum_add_distrib, ← sum_mul, mass, one_mul, mul_sum]
      congr 1
      congr 1
      exact sum_congr rfl fun y _ => by ring
  rw [scoreGap, scoreGap, mean pC massC, mean pR massR, residual]
  ring

/-- **An unrelated axis measures zero.** If the axis score is `h ∘ view`, and the group's and the
rest's reply laws push forward to the same law of the view, the axis gap is zero. -/
theorem scoreGap_eq_zero_of_unrelated {V : Type*} [Finite V] [DecidableEq V] {pC pR : Y → ℝ}
    (view : Y → V) (h : V → ℝ)
    (same : BehaviorDynamics.pushforward view pC = BehaviorDynamics.pushforward view pR) :
    scoreGap pC pR (fun y => h (view y)) = 0 := by
  have := Fintype.ofFinite V
  rw [scoreGap, testMean, testMean, BehaviorDynamics.expect_comp_eq_expect_pushforward view pC h,
    BehaviorDynamics.expect_comp_eq_expect_pushforward view pR h, same, sub_self]

/-- **Sanity check.** Group law `(1/4, 3/4)` and rest law `(1/2, 1/2)` on two replies; the
behavior is "the reply is the second one", with gap `1/4`. An axis that agrees with it with
probability `9/10` measures `1/5`. A constant view is unrelated and measures zero, though the
laws differ. -/
theorem noisyAxis_nondegenerate :
    scoreGap ![1 / 4, 3 / 4] ![1 / 2, 1 / 2] ![0, 1] = 1 / 4 ∧
      scoreGap ![1 / 4, 3 / 4] ![1 / 2, 1 / 2] (agreementScore (9 / 10) ![0, 1]) = 1 / 5 ∧
      BehaviorDynamics.pushforward (fun _ : Fin 2 => ()) ![1 / 4, 3 / 4] =
        BehaviorDynamics.pushforward (fun _ : Fin 2 => ()) ![1 / 2, 1 / 2] := by
  have behavior : scoreGap ![1 / 4, 3 / 4] ![1 / 2, 1 / 2] ![(0 : ℝ), 1] = 1 / 4 := by
    norm_num [scoreGap, testMean, Fin.sum_univ_two]
  refine ⟨behavior, ?_, ?_⟩
  · rw [scoreGap_agreement (by norm_num [Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two]),
      behavior]
    norm_num
  · funext v
    norm_num [BehaviorDynamics.pushforward, Fin.sum_univ_two]

/-- The parity of a reply among four: the view of the unrelated-axis sanity check. -/
def parityView (y : Fin 4) : Bool := decide (y.val % 2 = 0)

/-- **Sanity check for an unrelated axis, with a non-constant view.** Four replies. The group's
law `(1/8, 1/8, 3/8, 3/8)` differs from the rest's uniform law, yet both give even and odd
replies mass `1/2` each. An axis that reads only the parity has zero gap. -/
theorem unrelatedAxis_nondegenerate :
    (![1 / 8, 1 / 8, 3 / 8, 3 / 8] : Fin 4 → ℝ) ≠ ![1 / 4, 1 / 4, 1 / 4, 1 / 4] ∧
      BehaviorDynamics.pushforward parityView ![1 / 8, 1 / 8, 3 / 8, 3 / 8] =
        BehaviorDynamics.pushforward parityView ![1 / 4, 1 / 4, 1 / 4, 1 / 4] ∧
      scoreGap ![1 / 8, 1 / 8, 3 / 8, 3 / 8] ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
        (fun y => (fun b : Bool => if b then (1 : ℝ) else 0) (parityView y)) = 0 := by
  have same : BehaviorDynamics.pushforward parityView (![1 / 8, 1 / 8, 3 / 8, 3 / 8] : Fin 4 → ℝ)
      = BehaviorDynamics.pushforward parityView ![1 / 4, 1 / 4, 1 / 4, 1 / 4] := by
    have odd : (univ.filter fun y : Fin 4 => parityView y = false) = {1, 3} := by decide
    have even : (univ.filter fun y : Fin 4 => parityView y = true) = {0, 2} := by decide
    funext b
    cases b
    · rw [BehaviorDynamics.pushforward, BehaviorDynamics.pushforward, odd,
        sum_pair (by decide), sum_pair (by decide)]
      norm_num
    · rw [BehaviorDynamics.pushforward, BehaviorDynamics.pushforward, even,
        sum_pair (by decide), sum_pair (by decide)]
      norm_num
  refine ⟨fun h => ?_, same,
    scoreGap_eq_zero_of_unrelated parityView (fun b : Bool => if b then (1 : ℝ) else 0) same⟩
  have := congrFun h 0
  norm_num at this

end LeanInterp.DifferentialTreatment
