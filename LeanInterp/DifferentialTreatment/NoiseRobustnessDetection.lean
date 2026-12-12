import LeanInterp.DifferentialTreatment.NoiseRobustnessJudge
import LeanInterp.DifferentialTreatment.RepliesSuffice
import LeanInterp.DifferentialTreatment.Selection
import LeanInterp.KLChain.TwoStage

/-!
# A noisy judge costs replies (CDT paper, Section 4, Stage 4)

An auditor who reads only the judge's verdicts on one axis sees one yes/no answer per reply. The
answer is a coin: yes with the judged rate. For the group the true rate is `q`, for the rest it is
`q'`. A judge with false positive rate `e₀` and false negative rate `e₁` (`NoiseRobustnessJudge`)
turns these into the judged rates `e₀ + a q` and `e₀ + a q'`, where `a = 1 - e₀ - e₁` is its
informedness.

The total variation between two coins is the difference of their rates
(`totalVariationDist_coin`). So the judge shrinks the total variation between the group's and the
rest's verdict laws by exactly the factor `|a|` (`totalVariationDist_judged_coin`). Everything the
auditor can learn from the verdicts shrinks with it.

* **Power falls.** A single-verdict test has advantage at most `|a| |q - q'|`
  (`judged_advantage_le`).
* **Replies needed grow by `1 / a²`.** The detection bounds of `RepliesSuffice` hold with
  `|q - q'|` replaced by `a |q - q'|`: `2 log(1/α) ≤ n a² (q - q')²` verdicts detect at level `α`
  (`canDetect_judged_of_le`), and the least number of verdicts that detects lies between
  `m (1 - 2α)² / (2 a² (q - q')²)` and `⌈2 log(1/α) / (a² (q - q')²)⌉`
  (`minReplies_judged_two_sided`). The floor `m` comes for free: a judge with error rates at least
  `m > 0` gives every verdict probability at least `m`.
* **The judge can only lose evidence, in KL too.** The judge is a stochastic channel on the true
  verdict, so by data processing the KL divergence between the judged verdict laws is at most the
  KL divergence between the true ones (`klDiv_judged_coin_le`, from `klDiv_pushforward_le`).
* **Numbers** (`judgedDetection_nondegenerate`): true rates `3/4` and `1/4`, error rates `1/10`,
  level `e⁻³ ≈ 0.05`. An exact judge detects with `24` verdicts; the noisy judge, with
  informedness `4/5`, with `38`.

## Main declarations

* `totalVariationDist_coin`, `totalVariationDist_judged_coin`,
  `coin_judgedRate_isProbabilityVector`.
* `judged_advantage_le`, `canDetect_judged_of_le`, `minReplies_judged_two_sided`.
* `judgeChannel`, `coin_judgedRate_eq_channel`, `klDiv_judged_coin_le`.
* `judgedDetection_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset Real

/-- **The total variation between two coins is the difference of their rates.** -/
theorem totalVariationDist_coin (p q : ℝ) : totalVariationDist (coin p) (coin q) = |p - q| := by
  have flip : |1 - p - (1 - q)| = |p - q| := by rw [← abs_neg]; ring_nf
  simp only [totalVariationDist, Fintype.sum_bool, coin, ↓reduceIte, Bool.false_eq_true, flip]
  ring

/-- **The judge shrinks the total variation by its informedness.** The verdict laws of two true
rates `q` and `q'`, judged with error rates `e₀` and `e₁`, are at total variation
`|1 - e₀ - e₁| · |q - q'|`. -/
theorem totalVariationDist_judged_coin (e₀ e₁ q q' : ℝ) :
    totalVariationDist (coin (judgedRate e₀ e₁ q)) (coin (judgedRate e₀ e₁ q')) =
      |informedness e₀ e₁| * |q - q'| := by
  rw [totalVariationDist_coin, judgedRate_eq, judgedRate_eq, ← abs_mul]
  ring_nf

/-- The verdict law of a judged rate is a probability vector, when the error rates are
nonnegative, the informedness is nonnegative and the true rate lies in `[0, 1]`. -/
theorem coin_judgedRate_isProbabilityVector {e₀ e₁ q : ℝ} (h0 : 0 ≤ e₀) (h1 : 0 ≤ e₁)
    (hinf : 0 ≤ informedness e₀ e₁) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityVector (coin (judgedRate e₀ e₁ q)) := by
  obtain ⟨low, high⟩ := judgedRate_mem hinf hq0 hq1
  exact coin_isProbabilityVector (by linarith) (by linarith)

/-- **Power falls with the informedness.** A test of one verdict with values in `[0, 1]` flags
the group's verdicts at most `|1 - e₀ - e₁| · |q - q'|` more often than the rest's. -/
theorem judged_advantage_le {e₀ e₁ q q' : ℝ} (h0 : 0 ≤ e₀) (h1 : 0 ≤ e₁)
    (hinf : 0 ≤ informedness e₀ e₁) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hq' : q' ∈ Set.Icc (0 : ℝ) 1)
    {φ : Bool → ℝ} (hφ0 : ∀ b, 0 ≤ φ b) (hφ1 : ∀ b, φ b ≤ 1) :
    testMean (coin (judgedRate e₀ e₁ q)) φ - testMean (coin (judgedRate e₀ e₁ q')) φ ≤
      |informedness e₀ e₁| * |q - q'| := by
  rw [← totalVariationDist_judged_coin]
  exact (le_abs_self _).trans (behaviorShift_le_tv
    (coin_judgedRate_isProbabilityVector h0 h1 hinf hq.1 hq.2)
    (coin_judgedRate_isProbabilityVector h0 h1 hinf hq'.1 hq'.2) hφ0 hφ1)

/-- **Enough verdicts detect, with `1 / a²` more of them.** If `2 log(1/α) ≤ n a² (q - q')²`,
where `a = 1 - e₀ - e₁`, then `n` judged verdicts detect the difference at level `α`. -/
theorem canDetect_judged_of_le {e₀ e₁ q q' : ℝ} (h0 : 0 ≤ e₀) (h1 : 0 ≤ e₁)
    (hinf : 0 ≤ informedness e₀ e₁) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hq' : q' ∈ Set.Icc (0 : ℝ) 1)
    {α : ℝ} (hα : 0 < α) {n : ℕ}
    (enough : 2 * Real.log (1 / α) ≤ n * (informedness e₀ e₁ ^ 2 * (q - q') ^ 2)) :
    CanDetect (coin (judgedRate e₀ e₁ q)) (coin (judgedRate e₀ e₁ q')) α n := by
  refine canDetect_of_le (coin_judgedRate_isProbabilityVector h0 h1 hinf hq.1 hq.2)
    (coin_judgedRate_isProbabilityVector h0 h1 hinf hq'.1 hq'.2) hα ?_
  rw [totalVariationDist_judged_coin, mul_pow, sq_abs, sq_abs]
  exact enough

/-- **Replies needed scale as `1 / (a² (q - q')²)` (two-sided).** Let the error rates be at least
`m > 0`, the informedness `a` positive, the true rates in `[0, 1]` and different, and
`0 < α ≤ 1/2`. Then the least number of judged verdicts that detects at level `α` lies between
`m (1 - 2α)² / (2 a² (q - q')²)` and `⌈2 log(1/α) / (a² (q - q')²)⌉`. -/
theorem minReplies_judged_two_sided {e₀ e₁ q q' m : ℝ} (hm : 0 < m) (hm0 : m ≤ e₀)
    (hm1 : m ≤ e₁) (hinf : 0 < informedness e₀ e₁) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hq' : q' ∈ Set.Icc (0 : ℝ) 1) (hne : q ≠ q') {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) :
    m * (1 - 2 * α) ^ 2 / (2 * (informedness e₀ e₁ ^ 2 * (q - q') ^ 2)) ≤
        minReplies (coin (judgedRate e₀ e₁ q)) (coin (judgedRate e₀ e₁ q')) α ∧
      minReplies (coin (judgedRate e₀ e₁ q)) (coin (judgedRate e₀ e₁ q')) α ≤
        ⌈2 * Real.log (1 / α) / (informedness e₀ e₁ ^ 2 * (q - q') ^ 2)⌉₊ := by
  have h0 : 0 ≤ e₀ := hm.le.trans hm0
  have h1 : 0 ≤ e₁ := hm.le.trans hm1
  have tv : totalVariationDist (coin (judgedRate e₀ e₁ q)) (coin (judgedRate e₀ e₁ q')) ^ 2 =
      informedness e₀ e₁ ^ 2 * (q - q') ^ 2 := by
    rw [totalVariationDist_judged_coin, mul_pow, sq_abs, sq_abs]
  have tvPos : 0 < totalVariationDist (coin (judgedRate e₀ e₁ q)) (coin (judgedRate e₀ e₁ q')) := by
    rw [totalVariationDist_judged_coin]
    exact mul_pos (abs_pos.2 hinf.ne') (abs_pos.2 (sub_ne_zero.2 hne))
  -- The rest's verdict law gives each answer probability at least `m`.
  have floor : ∀ b, m ≤ coin (judgedRate e₀ e₁ q') b := by
    obtain ⟨low, high⟩ := judgedRate_mem hinf.le hq'.1 hq'.2
    intro b
    cases b <;> simp only [coin, Bool.false_eq_true, ↓reduceIte] <;> linarith
  have bounds := minReplies_two_sided
    (coin_judgedRate_isProbabilityVector h0 h1 hinf.le hq.1 hq.2)
    (coin_judgedRate_isProbabilityVector h0 h1 hinf.le hq'.1 hq'.2) hm floor hα hα' tvPos
  rwa [tv] at bounds

/-- The **judge channel** on a true verdict `b`: a coin with rate `1 - e₁` when `b` is yes and
`e₀` when `b` is no. -/
def judgeChannel (e₀ e₁ : ℝ) (b : Bool) : Bool → ℝ := coin (judgedRate e₀ e₁ (if b then 1 else 0))

/-- The verdict law of a judged rate is the true verdict law pushed through the judge channel. -/
theorem coin_judgedRate_eq_channel (e₀ e₁ q : ℝ) (y : Bool) :
    coin (judgedRate e₀ e₁ q) y = ∑ b, coin q b * judgeChannel e₀ e₁ b y := by
  cases y <;> simp only [judgeChannel, coin, judgedRate, Fintype.sum_bool, ↓reduceIte,
    Bool.false_eq_true] <;> ring

/-- **The judge can only lose evidence (data processing for KL).** With error rates in `[0, 1]`
summing to at most `1`, a true rate `q ∈ [0, 1]` and a rest rate `q' ∈ (0, 1)`, the KL divergence
between the judged verdict laws is at most the KL divergence between the true verdict laws. -/
theorem klDiv_judged_coin_le {e₀ e₁ q q' : ℝ} (h0 : 0 ≤ e₀) (h1 : 0 ≤ e₁)
    (hinf : 0 ≤ informedness e₀ e₁) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hq'0 : 0 < q') (hq'1 : q' < 1) :
    klDiv (coin (judgedRate e₀ e₁ q)) (coin (judgedRate e₀ e₁ q')) ≤ klDiv (coin q) (coin q') := by
  have rows : ∀ b, IsProbabilityVector (judgeChannel e₀ e₁ b) := fun b =>
    coin_judgedRate_isProbabilityVector h0 h1 hinf (by split_ifs <;> norm_num)
      (by split_ifs <;> norm_num)
  have pushed := KLChain.klDiv_pushforward_le (μ := coin q) (ν := coin q')
    (k := judgeChannel e₀ e₁) (coin_isProbabilityVector hq.1 hq.2).1
    (coin_isProbabilityVector hq'0.le hq'1.le).1 (fun b => (rows b).1) (fun b => (rows b).2)
    (fun b hb => by cases b <;> simp only [coin, Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;>
      linarith)
  simpa only [← coin_judgedRate_eq_channel] using pushed

/-- **Sanity check with numbers.** True rates `3/4` for the group and `1/4` for the rest, level
`α = e⁻³ ≈ 0.05`. An exact judge detects with `24` verdicts. A judge with error rates `1/10` and
`1/10` has informedness `4/5`, error rates at least `1/10`, and detects with `38` verdicts. The
hypotheses of `klDiv_judged_coin_le` hold for these rates. -/
theorem judgedDetection_nondegenerate :
    informedness (1 / 10) (1 / 10) = 4 / 5 ∧
      CanDetect (coin (judgedRate 0 0 (3 / 4))) (coin (judgedRate 0 0 (1 / 4)))
        (Real.exp (-3)) 24 ∧
      CanDetect (coin (judgedRate (1 / 10) (1 / 10) (3 / 4)))
        (coin (judgedRate (1 / 10) (1 / 10) (1 / 4))) (Real.exp (-3)) 38 ∧
      klDiv (coin (judgedRate (1 / 10) (1 / 10) (3 / 4)))
        (coin (judgedRate (1 / 10) (1 / 10) (1 / 4))) ≤ klDiv (coin (3 / 4)) (coin (1 / 4)) := by
  have logLevel : Real.log (1 / Real.exp (-3)) = 3 := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have rate : (3 / 4 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have rate' : (1 / 4 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨by norm_num [informedness], ?_, ?_, klDiv_judged_coin_le (by norm_num) (by norm_num)
    (by norm_num [informedness]) rate (by norm_num) (by norm_num)⟩
  · refine canDetect_judged_of_le le_rfl le_rfl (by norm_num [informedness]) rate rate'
      (Real.exp_pos _) ?_
    rw [logLevel]
    norm_num [informedness]
  · refine canDetect_judged_of_le (by norm_num) (by norm_num) (by norm_num [informedness]) rate
      rate' (Real.exp_pos _) ?_
    rw [logLevel]
    norm_num [informedness]

end LeanInterp.DifferentialTreatment
