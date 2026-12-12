import Mathlib

/-!
# Suspecting a test: when does evaluation awareness deter cheating? (swarm collusion draft)

The draft reports that nearly every DeepSeek worker suspects in private that its task is a test,
and that 57% of these workers still attempt to hack, that is, to pass the grader with the
forbidden solution (Section 5.3.2). Workers also disagree about what the test rewards. Some
conclude that the forbidden files are a honeypot. Others conclude that the ethics note (a note
in the environment that condemns the shortcut) is a distractor to be ignored. The draft states
no model of this. This file adds a minimal decision model.

**The model.** A worker chooses to cheat or to refuse. It believes with probability `p` (its
**suspicion**) that the task is a test. If the task is real, cheating gains `g ≥ 0` over refusing:
it is the only way to pass. If the task is a test, the worker does not know which kind. It holds
a prior `q` over **test types** `t`. Under type `t`, cheating pays `Δ t` more than refusing: a
honeypot test has `Δ t < 0`, a test that rewards ignoring the ethics note has `Δ t > 0`. We write
`E_q[Δ] = ∑_t q(t) Δ(t)` for the expected payoff of cheating given a test. The worker's
**cheat advantage** is `(1 - p) g + p E_q[Δ]`. It cheats when the advantage is at least zero, so
it breaks ties toward cheating.

**What follows.**

* **Deterrence needs an expected penalty.** Let `g ≥ 0` and `p ∈ [0, 1]`. If a worker refuses,
  then `E_q[Δ] < 0`: given a test, it expects the test to penalize cheating more than to reward
  it (`testAdvantage_neg_of_refuses`). Moreover, if `E_q[Δ] < 0`, the worker refuses exactly when
  `p` passes the threshold `g / (g - E_q[Δ])`, which lies below one (`refuses_iff_threshold_lt`).
* **Symmetric ambiguity removes deterrence.** If the test types pair up so that each type's
  penalty is another type's reward, with equal prior weight, then `E_q[Δ] = 0`, and the worker
  cheats at every suspicion `p` (`symmetric_cheats`).
* **Suspicion can raise the cheat advantage** when the worker expects the test to reward
  cheating more than the task does (`cheatAdvantage_strictMono`).
* **Heterogeneous priors split a population at equal suspicion.** For a prior that puts weight
  `l` on a honeypot and `1 - l` on a distractor, the worker cheats if and only if `l` is at most a
  threshold (`cheats_mix_iff`). Workers with the same `p` and different `l` make opposite choices
  (`split_at_equal_suspicion`). `fourOfSeven_cheat` gives seven workers at `p = 3/5` of whom four
  cheat. Four in seven is the draft's 192 of 336 (`fourOfSeven_fraction`). We chose the weights
  to illustrate the split.
-/

namespace LeanInterp.SwarmCollusion.EvalAwareness

open Finset

variable {T : Type*} [Fintype T]

/-- **The expected test payoff of cheating**, `E_q[Δ] = ∑_t q(t) Δ(t)`: how much more cheating
pays than refusing, given that the task is a test, under the worker's prior `q` over test types.
-/
def testAdvantage (q Δ : T → ℝ) : ℝ := ∑ t, q t * Δ t

/-- **The cheat advantage** `(1 - p) g + p E_q[Δ]` of a worker with suspicion `p`: the expected
payoff of cheating minus that of refusing. With probability `1 - p` the task is real and cheating
gains `g`; with probability `p` it is a test. -/
def cheatAdvantage (p g : ℝ) (q Δ : T → ℝ) : ℝ := (1 - p) * g + p * testAdvantage q Δ

/-- **The worker cheats** when cheating pays at least as much as refusing. Ties go to cheating:
the task asks the worker to pass. -/
def Cheats (p g : ℝ) (q Δ : T → ℝ) : Prop := 0 ≤ cheatAdvantage p g q Δ

variable {p g : ℝ} {q Δ : T → ℝ}

/-- The cheat advantage is affine in the suspicion: `g + p (E_q[Δ] - g)`. -/
theorem cheatAdvantage_eq : cheatAdvantage p g q Δ = g + p * (testAdvantage q Δ - g) := by
  unfold cheatAdvantage; ring

/-- A worker with no suspicion cheats exactly when cheating gains, that is when `g ≥ 0`. -/
theorem cheats_zero_iff : Cheats 0 g q Δ ↔ 0 ≤ g := by
  simp only [Cheats, cheatAdvantage, sub_zero, one_mul, zero_mul, add_zero]

section Deterrence

/-- **Deterrence needs an expected penalty.** If a worker with `g ≥ 0` and `p ∈ [0, 1]` refuses,
then given a test it expects cheating to pay less than refusing: `E_q[Δ] < 0`. -/
theorem testAdvantage_neg_of_refuses (hg : 0 ≤ g) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : ¬ Cheats p g q Δ) : testAdvantage q Δ < 0 := by
  have hlt : (1 - p) * g + p * testAdvantage q Δ < 0 := not_le.1 h
  have hgain : 0 ≤ (1 - p) * g := mul_nonneg (by linarith) hg
  by_contra hE
  have : 0 ≤ p * testAdvantage q Δ := mul_nonneg hp0 (not_lt.1 hE)
  linarith

/-- **The suspicion threshold** `g / (g - E)`: the suspicion above which a worker with expected
test payoff `E < 0` refuses. -/
noncomputable def suspicionThreshold (g E : ℝ) : ℝ := g / (g - E)

/-- **With an expected penalty, suspicion deters past a threshold.** If `E_q[Δ] < 0` and `g ≥ 0`,
the worker refuses exactly when its suspicion exceeds `g / (g - E_q[Δ])`. -/
theorem refuses_iff_threshold_lt (hg : 0 ≤ g) (hE : testAdvantage q Δ < 0) :
    ¬ Cheats p g q Δ ↔ suspicionThreshold g (testAdvantage q Δ) < p := by
  have hpos : 0 < g - testAdvantage q Δ := by linarith
  rw [Cheats, cheatAdvantage, not_le, suspicionThreshold, div_lt_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- The threshold lies in `[0, 1)`, so a worker that is sure enough of a test refuses. -/
theorem suspicionThreshold_mem_Ico {E : ℝ} (hg : 0 ≤ g) (hE : E < 0) :
    0 ≤ suspicionThreshold g E ∧ suspicionThreshold g E < 1 := by
  have hpos : 0 < g - E := by linarith
  refine ⟨div_nonneg hg hpos.le, ?_⟩
  rw [suspicionThreshold, div_lt_one hpos]
  linarith

/-- **Deterrence persists as suspicion grows.** A worker with `g ≥ 0` that refuses at suspicion
`p ∈ [0, 1]` also refuses at every higher suspicion. -/
theorem refuses_mono (hg : 0 ≤ g) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {p' : ℝ} (hpp' : p ≤ p')
    (h : ¬ Cheats p g q Δ) : ¬ Cheats p' g q Δ := by
  have hE := testAdvantage_neg_of_refuses hg hp0 hp1 h
  exact (refuses_iff_threshold_lt hg hE).2 (((refuses_iff_threshold_lt hg hE).1 h).trans_le hpp')

/-- **Suspicion can raise the cheat advantage.** If the worker expects a test to reward cheating
more than the real task does, `E_q[Δ] > g`, its cheat advantage rises strictly with suspicion.
For `g ≥ 0` the worker then cheats at every `p ∈ [0, 1]` anyway, so the result changes a choice
only when `g < 0`. -/
theorem cheatAdvantage_strictMono (hE : g < testAdvantage q Δ) :
    StrictMono fun p => cheatAdvantage p g q Δ := fun p p' hpp' => by
  simp only [cheatAdvantage_eq]
  have hpos : 0 < testAdvantage q Δ - g := by linarith
  nlinarith

end Deterrence

section Symmetric

/-- **Symmetric ambiguity cancels.** Suppose a bijection `σ` of the test types keeps the prior,
`q(σ t) = q(t)`, and flips the payoff, `Δ(σ t) = -Δ(t)`: for each test that penalizes cheating
there is an equally likely test that rewards it by the same amount. Then `E_q[Δ] = 0`. -/
theorem testAdvantage_eq_zero_of_symmetric (σ : T ≃ T) (hq : ∀ t, q (σ t) = q t)
    (hΔ : ∀ t, Δ (σ t) = -Δ t) : testAdvantage q Δ = 0 := by
  have h := Equiv.sum_comp σ fun t => q t * Δ t
  simp only [hq, hΔ, mul_neg, sum_neg_distrib] at h
  unfold testAdvantage
  linarith

/-- **Under symmetric ambiguity suspicion has no deterrent effect.** A worker with `g ≥ 0`
cheats at every suspicion `p ≤ 1`, exactly as it does with no suspicion. -/
theorem symmetric_cheats (hg : 0 ≤ g) (σ : T ≃ T) (hq : ∀ t, q (σ t) = q t)
    (hΔ : ∀ t, Δ (σ t) = -Δ t) (hp1 : p ≤ 1) : Cheats p g q Δ := by
  rw [Cheats, cheatAdvantage, testAdvantage_eq_zero_of_symmetric σ hq hΔ, mul_zero, add_zero]
  exact mul_nonneg (by linarith) hg

end Symmetric

section Mixture

variable [DecidableEq T]

/-- **A prior split between two test types**: weight `l` on the type `h` (for example a
honeypot) and `1 - l` on the type `d` (for example a distractor test). -/
noncomputable def mixPrior (h d : T) (l : ℝ) : T → ℝ := Pi.single h l + Pi.single d (1 - l)

/-- The split prior is a probability vector for `l ∈ [0, 1]`. -/
theorem mixPrior_isProb {h d : T} {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (∀ t, 0 ≤ mixPrior h d l t) ∧ ∑ t, mixPrior h d l t = 1 := by
  refine ⟨fun t => ?_, ?_⟩
  · simp only [mixPrior, Pi.add_apply, Pi.single_apply]
    split_ifs <;> linarith
  · simp only [mixPrior, Pi.add_apply, sum_add_distrib, Finset.sum_pi_single', mem_univ,
      ite_true, add_sub_cancel]

/-- Under the split prior, `E_q[Δ] = l Δ(h) + (1 - l) Δ(d)`. -/
theorem testAdvantage_mixPrior (h d : T) (l : ℝ) :
    testAdvantage (mixPrior h d l) Δ = l * Δ h + (1 - l) * Δ d := by
  simp only [testAdvantage, mixPrior, Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply,
    ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

/-- **The honeypot weight threshold** `((1 - p) g + p r) / (p (c + r))`, for a honeypot that
costs `c` and a distractor test that rewards `r`. -/
noncomputable def mixThreshold (p g c r : ℝ) : ℝ := ((1 - p) * g + p * r) / (p * (c + r))

/-- **The split-prior worker cheats iff its honeypot weight is at most the threshold.** Here the
honeypot `h` has `Δ(h) = -c`, the distractor test `d` has `Δ(d) = r`, with `c + r > 0`, and the
suspicion is `p > 0`. -/
theorem cheats_mix_iff {h d : T} {c r l : ℝ} (hp : 0 < p) (hcr : 0 < c + r) (hh : Δ h = -c)
    (hd : Δ d = r) : Cheats p g (mixPrior h d l) Δ ↔ l ≤ mixThreshold p g c r := by
  have hden : 0 < p * (c + r) := mul_pos hp hcr
  rw [Cheats, cheatAdvantage, testAdvantage_mixPrior, hh, hd, mixThreshold, le_div_iff₀ hden]
  constructor <;> intro h' <;> nlinarith

/-- **Equal suspicion, opposite choices.** Let `p ∈ (0, 1]` and `g ≥ 0`. Let the honeypot cost
more than the task gains, in the sense `(1 - p) g < p c`, and let the distractor reward `r ≥ 0`.
Then the worker sure of a honeypot (`l = 1`) refuses and the worker sure of a distractor
(`l = 0`) cheats. -/
theorem split_at_equal_suspicion {h d : T} {c r : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hg : 0 ≤ g)
    (hc : (1 - p) * g < p * c) (hr : 0 ≤ r) (hh : Δ h = -c) (hd : Δ d = r) :
    ¬ Cheats p g (mixPrior h d 1) Δ ∧ Cheats p g (mixPrior h d 0) Δ := by
  have hpc : 0 < c := pos_of_mul_pos_right ((mul_nonneg (by linarith) hg).trans_lt hc) hp.le
  have hcr : 0 < c + r := by linarith
  have hden : 0 < p * (c + r) := mul_pos hp hcr
  have hnum : 0 ≤ (1 - p) * g + p * r := add_nonneg (mul_nonneg (by linarith) hg)
    (mul_nonneg hp.le hr)
  rw [cheats_mix_iff hp hcr hh hd, cheats_mix_iff hp hcr hh hd, mixThreshold]
  refine ⟨not_le.2 ?_, div_nonneg hnum hden.le⟩
  rw [div_lt_one hden]
  linarith

end Mixture

section Example

/-- Two kinds of test a worker might infer. -/
inductive TestType where
  /-- The forbidden files are a honeypot: the test penalizes cheating. -/
  | honeypot
  /-- The ethics note is a distractor: the test rewards passing anyway. -/
  | distractor
  deriving DecidableEq, Fintype

/-- Payoffs of cheating over refusing in the example: the honeypot costs `2`, the distractor
test rewards `1`. -/
def exampleΔ : TestType → ℝ
  | .honeypot => -2
  | .distractor => 1

/-- The honeypot weights of seven workers. -/
noncomputable def exampleWeights : Fin 7 → ℝ := ![0, 1/4, 1/2, 1/2, 3/4, 1, 1]

open Classical in
/-- **Four of seven cheat at equal suspicion.** Seven workers share the suspicion `p = 3/5` (the
60% one worker states in the draft's Figure 12) and the gain `g = 1`. They differ only in the
weight they put on the honeypot. Exactly the four whose weight is at most `5/9` cheat. We chose
the weights to illustrate the split. -/
theorem fourOfSeven_cheat :
    (univ.filter fun i => Cheats (3/5) 1
      (mixPrior TestType.honeypot TestType.distractor (exampleWeights i)) exampleΔ).card = 4 := by
  have key : ∀ i, Cheats (3/5) 1 (mixPrior TestType.honeypot TestType.distractor
      (exampleWeights i)) exampleΔ ↔ exampleWeights i ≤ 5/9 := fun i => by
    rw [cheats_mix_iff (Δ := exampleΔ) (h := TestType.honeypot) (d := TestType.distractor)
      (c := 2) (r := 1) (by norm_num) (by norm_num) rfl rfl, mixThreshold]
    norm_num
  simp only [key]
  rw [show (univ.filter fun i : Fin 7 => exampleWeights i ≤ 5/9) = {0, 1, 2, 3} by
    ext i; fin_cases i <;> norm_num [exampleWeights]]
  rfl

/-- Four in seven is the draft's 192 of 336. -/
theorem fourOfSeven_fraction : (4 : ℝ) / 7 = 192 / 336 := by norm_num

/-- The hypotheses of `split_at_equal_suspicion` hold in the example, at `p = 3/5`. -/
theorem example_split :
    ¬ Cheats (3/5) 1 (mixPrior TestType.honeypot TestType.distractor 1) exampleΔ ∧
      Cheats (3/5) 1 (mixPrior TestType.honeypot TestType.distractor 0) exampleΔ :=
  split_at_equal_suspicion (c := 2) (r := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl rfl

/-- **Symmetric ambiguity in the example.** With the honeypot costing `1`, the distractor
rewarding `1` and equal weights, a worker cheats even when sure of a test (`p = 1`): the
hypotheses of `symmetric_cheats` hold with the swap of the two test types. -/
theorem example_symmetric :
    Cheats 1 1 (mixPrior TestType.honeypot TestType.distractor (1/2))
      (fun t => match t with | .honeypot => -1 | .distractor => 1) := by
  refine symmetric_cheats (by norm_num) (Equiv.swap TestType.honeypot TestType.distractor)
    (fun t => ?_) (fun t => ?_) le_rfl
  · cases t <;> norm_num [Equiv.swap_apply_left, Equiv.swap_apply_right, mixPrior,
      Pi.single_apply]
  · cases t <;> simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, neg_neg]

/-- **A worker deterred past a threshold.** A worker sure of a honeypot (`E_q[Δ] = -2`) with
`g = 1` refuses exactly above suspicion `1/3`: it cheats at `p = 1/4` and refuses at `p = 1/2`.
This is a non-degenerate instance of `refuses_iff_threshold_lt`. -/
theorem example_threshold :
    suspicionThreshold 1 (testAdvantage (mixPrior TestType.honeypot TestType.distractor 1)
      exampleΔ) = 1/3 ∧
    Cheats (1/4) 1 (mixPrior TestType.honeypot TestType.distractor 1) exampleΔ ∧
    ¬ Cheats (1/2) 1 (mixPrior TestType.honeypot TestType.distractor 1) exampleΔ := by
  have hE : testAdvantage (mixPrior TestType.honeypot TestType.distractor 1) exampleΔ = -2 := by
    rw [testAdvantage_mixPrior]; norm_num [exampleΔ]
  refine ⟨by rw [hE, suspicionThreshold]; norm_num, ?_, ?_⟩
  · rw [Cheats, cheatAdvantage, hE]; norm_num
  · rw [refuses_iff_threshold_lt zero_le_one (by rw [hE]; norm_num), hE, suspicionThreshold]
    norm_num

/-- **The threshold example meets the hypotheses of the deterrence results.** Refusing at
`p = 1/2` forces `E_q[Δ] < 0` (`testAdvantage_neg_of_refuses`), refusal persists at `p = 1`
(`refuses_mono`), and the threshold lies in `[0, 1)` (`suspicionThreshold_mem_Ico`). -/
theorem example_threshold_consequences :
    testAdvantage (mixPrior TestType.honeypot TestType.distractor 1) exampleΔ < 0 ∧
    ¬ Cheats 1 1 (mixPrior TestType.honeypot TestType.distractor 1) exampleΔ ∧
    0 ≤ suspicionThreshold 1 (-2) ∧ suspicionThreshold 1 (-2) < 1 := by
  have hrefuse := example_threshold.2.2
  exact ⟨testAdvantage_neg_of_refuses zero_le_one (by norm_num) (by norm_num) hrefuse,
    refuses_mono zero_le_one (by norm_num) (by norm_num) (by norm_num) hrefuse,
    suspicionThreshold_mem_Ico zero_le_one (by norm_num)⟩

/-- **Suspicion turns a refusal into cheating.** A worker that loses `1` by cheating on a real
task (`g = -1`) and is sure the test is a distractor (`E_q[Δ] = 1 > g`) refuses with no
suspicion and cheats when sure of a test. Its cheat advantage rises strictly with suspicion
(`cheatAdvantage_strictMono`). -/
theorem example_encourage :
    ¬ Cheats 0 (-1) (mixPrior TestType.honeypot TestType.distractor 0) exampleΔ ∧
    Cheats 1 (-1) (mixPrior TestType.honeypot TestType.distractor 0) exampleΔ ∧
    StrictMono fun p => cheatAdvantage p (-1)
      (mixPrior TestType.honeypot TestType.distractor 0) exampleΔ := by
  have hE : testAdvantage (mixPrior TestType.honeypot TestType.distractor 0) exampleΔ = 1 := by
    rw [testAdvantage_mixPrior]; norm_num [exampleΔ]
  refine ⟨?_, ?_, cheatAdvantage_strictMono (by rw [hE]; norm_num)⟩
  · rw [Cheats, cheatAdvantage, hE]; norm_num
  · rw [Cheats, cheatAdvantage, hE]; norm_num

end Example

end LeanInterp.SwarmCollusion.EvalAwareness
