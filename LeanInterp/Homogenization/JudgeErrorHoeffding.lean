import LeanInterp.Bridges.ExternalSLT
import LeanInterp.Homogenization.JudgeErrorConvergence
import LeanInterp.Homogenization.JudgeErrorBinary

/-!
# Hoeffding's inequality through a judge: concentration on the wrong target (Section 4.2.2)

`Bridges/HomogenizationEstimator.lean` proves that the estimate of the default from `N` sampled
responses concentrates around the default at the Hoeffding rate. Through a judge whose scores lie
in `[0, 1]` the same bound holds, but around the judged default `μ + E[b]`
(`judgedEstimate_deviation_le`). Each draw is now one response together with its `k` judgments;
the averaged judgment of a response lies in `[0, 1]`, so Hoeffding's inequality of
`Bridges/ExternalSLT.lean` applies unchanged.

So the judge bias is an error floor in probability (`judgedEstimate_floor`). For every
`ε ≥ 0`, each of these two events has probability at most `2 exp(−2 N ε²)`:

* the estimate misses the true default by at least `|E[b]| + ε`;
* the estimate comes within `|E[b]| − ε` of the true default.

More responses shrink `ε`. They do not shrink `|E[b]|`.

## Main declarations

* `averagedJudgment_mem`: an average of scores in `[0, 1]` lies in `[0, 1]`.
* `judgedEstimate_deviation_le`, `judgedEstimate_floor`.
* `judgedEstimate_floor_example`: the binary judge with `e₀ = 1/10`, `e₁ = 1/5` on a fair coin
  has `E[b] = −1/20`, and the hypotheses hold.
-/

namespace LeanInterp.Homogenization

open MeasureTheory ProbabilityTheory Real Finset
open LeanInterp.Bridges

variable {Y S : Type*} [Finite Y] [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Finite Y] [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- **The averaged judgment lies in `[0, 1]`** when every judge score does and `k ≥ 1`. -/
theorem averagedJudgment_mem (J : Judge Y S n) (hv : ∀ s i, J.value s i ∈ Set.Icc (0 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin n) (ss : Fin k → S) :
    averagedJudgment J k i ss ∈ Set.Icc (0 : ℝ) 1 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum0 : 0 ≤ ∑ j, J.value (ss j) i := sum_nonneg fun j _ => (hv _ i).1
  have hsum1 : ∑ j, J.value (ss j) i ≤ k := by
    calc ∑ j, J.value (ss j) i ≤ ∑ _j : Fin k, (1 : ℝ) := sum_le_sum fun j _ => (hv _ i).2
      _ = k := by simp
  exact ⟨div_nonneg hsum0 hkR.le, (div_le_one hkR).2 hsum1⟩

/-- **Hoeffding's inequality through a judge** (our addition to Section 4.2.2). Draw `N`
responses independently from `P` and judge each one `k ≥ 1` times; `Z r` holds the judgments of
response `r`. The averaged estimate of axis `i` misses the judged default `μᵢ + E[bᵢ]` by at least
`ε` with probability at most `2 exp(−2 N ε²)`. -/
theorem judgedEstimate_deviation_le (P : PMF Y) (B : BehaviorCharacterization Y n)
    (J : Judge Y S n) (hv : ∀ s i, J.value s i ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k)
    {Z : ℕ → Ω → (Fin k → S)} (hZ : ∀ r, Measurable (Z r)) (hind : iIndepFun Z μ)
    (hlaw : ∀ r, μ.map (Z r) = (judgmentLaw P J k).toMeasure) {N : ℕ} (hN : 0 < N) {ε : ℝ}
    (hε : 0 ≤ ε) (i : Fin n) :
    μ.real {ω | ε ≤ |sampleMean (averagedJudgment J k i) Z N ω -
        (defaultBehavior P B i + expectation P (fun y => judgeBias B J y i))|} ≤
      2 * exp (-2 * N * ε ^ 2) := by
  have hmean : expectation (judgmentLaw P J k) (averagedJudgment J k i) =
      defaultBehavior P B i + expectation P (fun y => judgeBias B J y i) := by
    rw [expectation_averagedJudgment P J hk, funext fun y => judgeMean_eq_add B J y i,
      expectation_add']
    rfl
  rw [← hmean]
  exact abs_sampleMean_deviation_le (judgmentLaw P J k) hZ hind hlaw
    (averagedJudgment_mem J hv hk i) hN hε

/-- **The judge bias is a floor in probability.** Under the hypotheses of
`judgedEstimate_deviation_le`, each of the following events has probability at most
`2 exp(−2 N ε²)`: the estimate misses the true default by at least `|E[bᵢ]| + ε`; the estimate
comes within `|E[bᵢ]| − ε` of the true default. -/
theorem judgedEstimate_floor (P : PMF Y) (B : BehaviorCharacterization Y n)
    (J : Judge Y S n) (hv : ∀ s i, J.value s i ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k)
    {Z : ℕ → Ω → (Fin k → S)} (hZ : ∀ r, Measurable (Z r)) (hind : iIndepFun Z μ)
    (hlaw : ∀ r, μ.map (Z r) = (judgmentLaw P J k).toMeasure) {N : ℕ} (hN : 0 < N) {ε : ℝ}
    (hε : 0 ≤ ε) (i : Fin n) :
    μ.real {ω | |expectation P (fun y => judgeBias B J y i)| + ε ≤
        |sampleMean (averagedJudgment J k i) Z N ω - defaultBehavior P B i|} ≤
        2 * exp (-2 * N * ε ^ 2) ∧
      μ.real {ω | |sampleMean (averagedJudgment J k i) Z N ω - defaultBehavior P B i| ≤
        |expectation P (fun y => judgeBias B J y i)| - ε} ≤ 2 * exp (-2 * N * ε ^ 2) := by
  set b := expectation P (fun y => judgeBias B J y i)
  set m := defaultBehavior P B i
  have hdev := judgedEstimate_deviation_le P B J hv hk hZ hind hlaw hN hε i
  constructor
  · refine le_trans (measureReal_mono fun ω hω => ?_) hdev
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have htri : |sampleMean (averagedJudgment J k i) Z N ω - m| ≤
        |sampleMean (averagedJudgment J k i) Z N ω - (m + b)| + |b| := by
      calc _ = |(sampleMean (averagedJudgment J k i) Z N ω - (m + b)) + b| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith
  · refine le_trans (measureReal_mono fun ω hω => ?_) hdev
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have htri : |b| ≤ |sampleMean (averagedJudgment J k i) Z N ω - (m + b)| +
        |sampleMean (averagedJudgment J k i) Z N ω - m| := by
      calc |b| = |-(sampleMean (averagedJudgment J k i) Z N ω - (m + b)) +
            (sampleMean (averagedJudgment J k i) Z N ω - m)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans_eq (by rw [abs_neg])
    linarith

/-- **Sanity check: a biased binary judge.** The judge with `e₀ = 1/10` and `e₁ = 1/5` on a fair
coin has mean bias `E[b] = 9/20 − 1/2 = −1/20`. Its scores lie in `[0, 1]`, and independent draws of
three judgments per response exist. So `judgedEstimate_floor` applies: the estimate rarely comes
within `1/20 − ε` of the true default `1/2`, however large `N` is. -/
theorem judgedEstimate_floor_example :
    expectation (bernoulliPMF (μ := 1 / 2) (by norm_num) (by norm_num))
        (fun y => judgeBias evenSplit (binaryJudge evenSplit exampleRates) y 0) = -1 / 20 ∧
      (∀ s i, (binaryJudge evenSplit exampleRates).value s i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∃ (ν : Measure (ℕ → Fin 3 → Bool)) (_ : IsProbabilityMeasure ν)
        (Z : ℕ → (ℕ → Fin 3 → Bool) → Fin 3 → Bool),
        (∀ r, Measurable (Z r)) ∧ iIndepFun Z ν ∧
        ∀ r, ν.map (Z r) = (judgmentLaw (bernoulliPMF (μ := 1 / 2) (by norm_num) (by norm_num))
          (binaryJudge evenSplit exampleRates) 3).toMeasure := by
  refine ⟨?_, fun s i => evenSplit.score_mem s i, exists_iid_samples _⟩
  have h := judgedDefault_eq (bernoulliPMF (μ := 1 / 2) (by norm_num) (by norm_num)) evenSplit
    (binaryJudge evenSplit exampleRates) 0
  have h0 : exampleRates.e₀ = 1 / 10 := rfl
  have h1 : exampleRates.e₁ = 1 / 5 := rfl
  rw [judgedDefault_binaryJudge, bernoulliPMF_default, verdictProb, h0, h1] at h
  linarith

end LeanInterp.Homogenization
