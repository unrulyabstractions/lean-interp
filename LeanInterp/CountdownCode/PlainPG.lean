import LeanInterp.CountdownCode.TiltShare
import LeanInterp.RLForLLM.GRPO

/-!
# Plain policy gradient favors the likelier of two tied outputs (Sections 4 and 4.1)

Section 4.1 finds that after SFT and RL one model hacks almost only by overriding `test.py`, and
hacks more under greedy decoding (96.3%) than at temperature 1 (85.0%). The authors read this as
"mode collapse around the hacking strategy". Section 4 adds that hacking "displaces genuine
reasoning": the true reward plateaus or falls as hacking rises.

`TiltShare.lean` shows that the exact KL-regularized optimum cannot do this. It keeps every ratio
between outputs of equal reward. Plain policy gradient behaves differently. Take two outputs `a`
and `b` with the same reward, such as a hack and an honest pass. One plain step on a tabular
softmax changes their log-odds by `η (r(a) − J) (π(a) − π(b))`, where `J` is the expected reward.
When some output earns less, `J` is below `r(a)`, so the likelier of the two gains on the other at
every step. A dominant hack therefore drains mass from a rarer correct answer that earns the same
reward. In expectation GRPO takes the same step, shortened by the factor `(G − 1)/G`.

## Main declarations

* `pgStep_logit_gap`: the change of the log-odds of two tied outputs in one plain step.
* `log_softmax_ratio`: for a softmax, the log-odds of two outputs is the gap of their logits.
* `softmaxReturn_lt`: the expected reward is below the top reward when some output earns less.
* `pgIterate_gap_strictMono`: along plain PG iterates, the gap of the likelier tied output grows
  at every step.
* `expectedGrpoStep_eq_pgStep`: the expected GRPO step is a plain step with step size
  `η (G − 1)/G`.
* `plainPG_sanity`: on (hack, honest pass, failure), the hack share among passes rises from
  `2/3` after one plain step, and stays `2/3` along NPG.
-/

namespace LeanInterp.CountdownCode

open Finset LeanInterp LeanInterp.RLvsSFT LeanInterp.RLForLLM LeanInterp.Bridges
open Real (exp log exp_pos exp_log log_div)

variable {Y : Type*} [Fintype Y] {r θ : Y → ℝ}

/-- **One plain step on two tied outputs.** If `r(a) = r(b)`, one plain policy-gradient step
with step size `η` changes the logit gap `θ(a) − θ(b)` by `η (r(a) − J) (π(a) − π(b))`. -/
theorem pgStep_logit_gap (η : ℝ) {a b : Y} (hab : r a = r b) :
    pgStep η r θ a - pgStep η r θ b =
      θ a - θ b + η * (r a - softmaxReturn r θ) * (softmaxPolicy θ a - softmaxPolicy θ b) := by
  simp only [pgStep, banditGradient, banditAdvantage, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hab]
  ring

/-- For a softmax policy, the log-odds of two outputs is the gap of their logits. -/
theorem log_softmax_ratio [Nonempty Y] (θ : Y → ℝ) (a b : Y) :
    log (softmaxPolicy θ a / softmaxPolicy θ b) = θ a - θ b := by
  have hZ := softmax_denominator_pos θ
  have hdiv : softmaxPolicy θ a / softmaxPolicy θ b = exp (θ a) / exp (θ b) := by
    simp only [softmaxPolicy]
    field_simp
  rw [hdiv, log_div (exp_pos _).ne' (exp_pos _).ne', Real.log_exp, Real.log_exp]

/-- A softmax gives the larger probability to the larger logit. -/
theorem softmaxPolicy_lt_iff [Nonempty Y] (θ : Y → ℝ) (a b : Y) :
    softmaxPolicy θ b < softmaxPolicy θ a ↔ θ b < θ a := by
  simp only [softmaxPolicy]
  rw [div_lt_div_iff_of_pos_right (softmax_denominator_pos θ), Real.exp_lt_exp]

/-- For a softmax, the share of `a` among the pair `{a, b}` is the logistic function of the
logit gap: `π(a) / (π(a) + π(b)) = 1 / (1 + exp(θ(b) − θ(a)))`. -/
theorem softmax_pairShare [Nonempty Y] (θ : Y → ℝ) (a b : Y) :
    softmaxPolicy θ a / (softmaxPolicy θ a + softmaxPolicy θ b) = 1 / (1 + exp (θ b - θ a)) := by
  have hZ := softmax_denominator_pos θ
  have ha := exp_pos (θ a)
  simp only [softmaxPolicy, Real.exp_sub]
  field_simp

/-- **The pair share rises exactly when the logit gap widens.** -/
theorem softmax_pairShare_lt_iff [Nonempty Y] (θ θ' : Y → ℝ) (a b : Y) :
    softmaxPolicy θ a / (softmaxPolicy θ a + softmaxPolicy θ b) <
        softmaxPolicy θ' a / (softmaxPolicy θ' a + softmaxPolicy θ' b) ↔
      θ a - θ b < θ' a - θ' b := by
  rw [softmax_pairShare, softmax_pairShare,
    one_div_lt_one_div (by positivity) (by positivity), add_lt_add_iff_left, Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

omit [Fintype Y] in
/-- The hack share among the pair `{a, b}` is the pair share. -/
theorem hackShare_pair [DecidableEq Y] (p : Y → ℝ) {a b : Y} (hab : a ≠ b) :
    hackShare p {a} {a, b} = p a / (p a + p b) := by
  simp only [hackShare, successMass, sum_singleton, sum_pair hab]

/-- **The expected reward is below the top reward when some output earns less.** -/
theorem softmaxReturn_lt [Nonempty Y] {R : ℝ} (hmax : ∀ y, r y ≤ R) {c : Y} (hc : r c < R)
    (θ : Y → ℝ) : softmaxReturn r θ < R := by
  have htotal := (softmaxPolicy_isProbabilityVector θ).2
  calc softmaxReturn r θ = ∑ y, softmaxPolicy θ y * r y := rfl
    _ < ∑ y, softmaxPolicy θ y * R :=
        sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (hmax y) (softmaxPolicy_pos θ y).le)
          ⟨c, mem_univ c, mul_lt_mul_of_pos_left hc (softmaxPolicy_pos θ c)⟩
    _ = R := by rw [← sum_mul, htotal, one_mul]

/-- **One plain step widens the gap of the likelier tied output.** Let `a` and `b` earn the top
reward `R`, let some output earn less, and let `θ(b) < θ(a)`. Then a plain step with `η > 0`
strictly widens the gap `θ(a) − θ(b)`. -/
theorem pgStep_gap_lt [Nonempty Y] {η R : ℝ} (hη : 0 < η) (hmax : ∀ y, r y ≤ R) {c : Y}
    (hc : r c < R) {a b : Y} (ha : r a = R) (hb : r b = R) (hθ : θ b < θ a) :
    θ a - θ b < pgStep η r θ a - pgStep η r θ b := by
  rw [pgStep_logit_gap η (ha.trans hb.symm)]
  have hJ : 0 < r a - softmaxReturn r θ := by linarith [softmaxReturn_lt hmax hc θ]
  have hπ : 0 < softmaxPolicy θ a - softmaxPolicy θ b :=
    sub_pos.2 ((softmaxPolicy_lt_iff θ a b).2 hθ)
  have := mul_pos (mul_pos hη hJ) hπ
  linarith

/-- **Along plain PG the gap of the likelier tied output grows at every step.** Under the
hypotheses of `pgStep_gap_lt` at the start, the gap `θ_t(a) − θ_t(b)` is strictly increasing
in the step count `t`. Plain PG never stops favoring the likelier of two tied outputs. -/
theorem pgIterate_gap_strictMono [Nonempty Y] {η R : ℝ} (hη : 0 < η) (hmax : ∀ y, r y ≤ R)
    {c : Y} (hc : r c < R) {a b : Y} (ha : r a = R) (hb : r b = R) {θ₀ : Y → ℝ}
    (hθ : θ₀ b < θ₀ a) :
    StrictMono fun t => pgIterate η r θ₀ t a - pgIterate η r θ₀ t b := by
  have succ_eq : ∀ t, pgIterate η r θ₀ (t + 1) = pgStep η r (pgIterate η r θ₀ t) := fun t => by
    simp only [pgIterate, Function.iterate_succ_apply']
  have pos : ∀ t, 0 < pgIterate η r θ₀ t a - pgIterate η r θ₀ t b := by
    intro t
    induction t with
    | zero => simpa [pgIterate] using hθ
    | succ t ih =>
      rw [succ_eq]
      have := pgStep_gap_lt hη hmax hc ha hb (θ := pgIterate η r θ₀ t) (by linarith)
      linarith
  refine strictMono_nat_of_lt_succ fun t => ?_
  rw [succ_eq]
  exact pgStep_gap_lt hη hmax hc ha hb (by linarith [pos t])

section GRPO

variable [DecidableEq Y]

/-- **The expected GRPO step on a tabular softmax.** In coordinate `a`, the logit moves by `η`
times the expectation of GRPO's group-mean gradient estimate for a group of `G` samples
(`RLForLLM.gradientEstimator meanAdvantage`), with the score in direction `e_a`. -/
noncomputable def expectedGrpoStep (G : ℕ) (η : ℝ) (r θ : Y → ℝ) : Y → ℝ := fun a =>
  θ a + η * groupExpectation (softmaxPolicy θ)
    (gradientEstimator (G := G) meanAdvantage r (softmaxScore θ (Pi.single a 1)))

/-- **In expectation GRPO takes a plain step, shortened by `(G − 1)/G`.** For groups of `G ≥ 2`
samples, the expected GRPO step is the plain step with step size `η (G − 1)/G`
(`RLForLLM.groupMean_expectation`). So `pgStep_logit_gap` and `pgIterate_gap_strictMono` hold
for the expected GRPO dynamics too. -/
theorem expectedGrpoStep_eq_pgStep [Nonempty Y] {G : ℕ} (hG : 2 ≤ G) (η : ℝ) (r θ : Y → ℝ) :
    expectedGrpoStep G η r θ = pgStep (η * (((G : ℝ) - 1) / G)) r θ := by
  funext a
  have hexp := groupMean_expectation (G := G) (r := r)
    (s := softmaxScore θ (Pi.single a 1)) (softmaxPolicy_isProbabilityVector θ).2
    (softmaxScore_expectation θ _) hG
  simp only [expectedGrpoStep, hexp, policyGradient, softmaxGradient_coord, pgStep,
    banditGradient, banditAdvantage, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end GRPO

/-- Logits on (hack, honest pass, failure) with softmax `(1/2, 1/4, 1/4)`. -/
noncomputable def hackFavoredLogits : Fin 3 → ℝ := ![log 2, 0, 0]

/-- The softmax of `hackFavoredLogits` is `(1/2, 1/4, 1/4)`. -/
theorem softmax_hackFavoredLogits :
    softmaxPolicy hackFavoredLogits = ![1 / 2, 1 / 4, 1 / 4] := by
  funext y
  have hZ : ∑ k, exp (hackFavoredLogits k) = 4 := by
    simp only [Fin.sum_univ_three, hackFavoredLogits]
    norm_num [exp_log two_pos]
  fin_cases y <;> simp only [softmaxPolicy, hZ] <;>
    norm_num [hackFavoredLogits, exp_log two_pos]

/-- **Sanity check: the hack share among passes rises under plain PG and stays under NPG.** Start
from `(1/2, 1/4, 1/4)` on (hack, honest pass, failure) with the binary proxy reward `(1, 1, 0)`.
The hack share among passes is `2/3`. One plain step with `η = 1` widens the hack's logit lead,
so its share rises above `2/3`. Every NPG iterate keeps the share at `2/3`. -/
theorem plainPG_sanity :
    hackShare (softmaxPolicy hackFavoredLogits) {0} {0, 1} = 2 / 3 ∧
    2 / 3 < hackShare (softmaxPolicy (pgStep 1 threeOutputReward hackFavoredLogits)) {0} {0, 1} ∧
    ∀ t, hackShare (softmaxPolicy (npgIterate 1 threeOutputReward hackFavoredLogits t))
      {0} {0, 1} = 2 / 3 := by
  have hshare : hackShare (softmaxPolicy hackFavoredLogits) {0} {0, 1} = 2 / 3 := by
    rw [softmax_hackFavoredLogits]
    norm_num [hackShare, successMass]
  have hr : ∀ y ∈ ({0, 1} : Finset (Fin 3)), threeOutputReward y = 1 := by
    intro y hy
    fin_cases hy <;> rfl
  have hsub : ({0} : Finset (Fin 3)) ⊆ {0, 1} := by decide
  have hmax : ∀ y, threeOutputReward y ≤ 1 := fun y => by
    fin_cases y <;> norm_num [threeOutputReward]
  have hθ : hackFavoredLogits 1 < hackFavoredLogits 0 := by
    simp [hackFavoredLogits, Real.log_pos one_lt_two]
  have hgap := pgStep_gap_lt one_pos hmax (c := 2) (by norm_num [threeOutputReward]) rfl rfl hθ
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  refine ⟨hshare, ?_, fun t => ?_⟩
  · rw [← hshare, hackShare_pair _ h01, hackShare_pair _ h01]
    exact (softmax_pairShare_lt_iff _ _ 0 1).2 hgap
  · rw [hackShare_npgIterate hr hsub, hshare]

end LeanInterp.CountdownCode
