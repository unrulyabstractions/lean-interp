import LeanInterp.SeeingDoing.Basic
import LeanInterp.SeeingDoing.SelfChain

/-!
# Self-conditioning over finitely many modes: seeing commits, doing redraws

A model is a mixture of finitely many **modes** `θ`, each with its own token law `q(θ)`. Its
state is a belief `w` over the modes. Its predictive is the mixture `∑_θ w(θ) q(θ, y)`.

* **Seeing** its own tokens (`modeChain`): after writing `y` the model updates its belief by
  Bayes' rule, as an autoregressive model does. Ortega et al. (2021) call this the source of
  auto-suggestive delusions.
* **Doing** its own tokens (`doModeChain`): the model treats each token as an intervention. A token
  it chose carries no evidence about the mode, so the belief stays put.

We prove four facts about the two loops.

* **The belief is a martingale under seeing** (`modeChain_step_share`). So the expected weight of
  every mode stays at its prior weight at every step (`modeChain_expect_share`). This is the exact
  finite form of "each trajectory locks into a mode with probability equal to its prior weight";
  the lock-in itself is in `LockIn.lean`.
* **Seeing commits** (`modeChain_seqProb`). The law of the token sequence equals drawing one mode
  from the prior and then writing every token from that mode: `∑_θ p(θ) ∏ q(θ, y_i)`.
* **Doing redraws** (`doModeChain_seqProb`). The law of the token sequence redraws the mode from
  the prior at every token: `∏ ∑_θ p(θ) q(θ, y_i)`.
* **Doing keeps the belief at the prior surely** (`doModeChain_expect`).

The two token laws differ (`seeing_commits_doing_redraws`), although both keep the prior over modes
across the ensemble. Seeing keeps the prior between trajectories. Doing keeps it within each one.

## Main declarations

* `mixturePred`, `modeChain`, `doModeChain`.
* `modeChain_isValid`, `modeChain_step_share`, `modeChain_expect_share`.
* `modeChain_seqProb`, `doModeChain_seqProb`, `doModeChain_expect`.
* `twoModes`, `twoModes_isLaw`, `seeing_commits_doing_redraws`.
-/

namespace LeanInterp.SeeingDoing

open Finset

variable {Θ Tok : Type*} [Fintype Θ]

/-- The **mixture predictive** `∑_θ w(θ) q(θ, y)` of a belief `w` over modes with token laws
`q`. -/
def mixturePred (q : Θ → Tok → ℝ) (w : Θ → ℝ) (y : Tok) : ℝ := ∑ θ, w θ * q θ y

/-- **Seeing its own tokens**: the model predicts with the mixture and, after writing `y`, updates
its belief by Bayes' rule with likelihood `q(·, y)`. -/
noncomputable def modeChain (q : Θ → Tok → ℝ) : SelfChain (Θ → ℝ) Tok where
  pred := mixturePred q
  update w y := bayes w fun θ => q θ y

/-- **Doing its own tokens**: the model predicts with the mixture and keeps its belief, because a
token it chose itself is an intervention and carries no evidence about the mode. -/
def doModeChain (q : Θ → Tok → ℝ) : SelfChain (Θ → ℝ) Tok where
  pred := mixturePred q
  update w _ := w

section Finite

variable [Fintype Tok]

/-- The mixture predictive of a law over modes with lawful token laws is a law. -/
theorem mixturePred_isProbabilityVector {q : Θ → Tok → ℝ} (hq : ∀ θ, IsProbabilityVector (q θ))
    {w : Θ → ℝ} (hw : IsProbabilityVector w) : IsProbabilityVector (mixturePred q w) := by
  refine ⟨fun y => sum_nonneg fun θ _ => mul_nonneg (hw.1 θ) ((hq θ).1 y), ?_⟩
  simp only [mixturePred]
  rw [sum_comm]
  simp only [← mul_sum, (hq _).2, mul_one, hw.2]

/-- **The seeing loop never leaves the laws over modes.** Its predictive is a law, and the Bayes
update after a token of positive probability is again a law. -/
theorem modeChain_isValid {q : Θ → Tok → ℝ} (hq : ∀ θ, IsProbabilityVector (q θ)) :
    (modeChain q).IsValid IsProbabilityVector where
  pred_nonneg _ hw := (mixturePred_isProbabilityVector hq hw).1
  pred_sum _ hw := (mixturePred_isProbabilityVector hq hw).2
  update_mem _ hw y hy :=
    ⟨bayes_nonneg hw.1 (fun θ => (hq θ).1 y), sum_bayes hy⟩

end Finite

/-- If the mixture gives a token probability zero, every mode with positive weight gives it
probability zero too. -/
theorem mul_eq_zero_of_mixturePred_eq_zero {q : Θ → Tok → ℝ} (hq : ∀ θ y, 0 ≤ q θ y)
    {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ) {y : Tok} (h : mixturePred q w y = 0) (θ : Θ) :
    w θ * q θ y = 0 :=
  (sum_eq_zero_iff_of_nonneg fun θ _ => mul_nonneg (hw θ) (hq θ y)).1 h θ (mem_univ θ)

/-- One term of a Bayes update, multiplied back by the predictive, is the joint weight:
`pred(y) · w'(θ) = w(θ) q(θ, y)`. This holds also when the token has probability zero. -/
theorem mixturePred_mul_bayes {q : Θ → Tok → ℝ} (hq : ∀ θ y, 0 ≤ q θ y) {w : Θ → ℝ}
    (hw : ∀ θ, 0 ≤ w θ) (y : Tok) (θ : Θ) :
    mixturePred q w y * bayes w (fun θ => q θ y) θ = w θ * q θ y := by
  by_cases hy : mixturePred q w y = 0
  · rw [hy, zero_mul, mul_eq_zero_of_mixturePred_eq_zero hq hw hy θ]
  · exact mul_div_cancel₀ _ hy

section Finite

variable [Fintype Tok]

/-- **The belief is a martingale under seeing**: `E[w_{t+1}(θ) | w_t] = w_t(θ)`. Summing
`pred(y) · w'(θ)` over the tokens gives `w(θ) ∑_y q(θ, y) = w(θ)`. -/
theorem modeChain_step_share {q : Θ → Tok → ℝ} (hq : ∀ θ, IsProbabilityVector (q θ))
    {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ) (θ : Θ) :
    (modeChain q).step (fun w => w θ) w = w θ := by
  have hq' : ∀ θ y, 0 ≤ q θ y := fun θ y => (hq θ).1 y
  simp only [SelfChain.step, modeChain]
  simp only [mixturePred_mul_bayes hq' hw, ← mul_sum, (hq θ).2, mul_one]

/-- **Every mode keeps its prior weight in expectation, at every step**: `E[w_t(θ)] = p(θ)` for
the seeing loop started at a prior `p`. -/
theorem modeChain_expect_share {q : Θ → Tok → ℝ} (hq : ∀ θ, IsProbabilityVector (q θ))
    {p : Θ → ℝ} (hp : IsProbabilityVector p) (t : ℕ) (θ : Θ) :
    (modeChain q).expect t (fun w => w θ) p = p θ :=
  (modeChain_isValid hq).expect_eq_of_martingale t
    (fun _ hw => modeChain_step_share hq hw.1 θ) hp

end Finite

/-- **Seeing commits.** Under the seeing loop the probability of a token sequence `ys` is
`∑_θ w(θ) ∏_i q(θ, y_i)`: draw one mode from the belief, then write every token from it. -/
theorem modeChain_seqProb {q : Θ → Tok → ℝ} (hq : ∀ θ y, 0 ≤ q θ y) (ys : List Tok) :
    ∀ {w : Θ → ℝ}, IsProbabilityVector w →
      (modeChain q).seqProb w ys = ∑ θ, w θ * (ys.map (q θ)).prod := by
  induction ys with
  | nil => intro w hw; simp [SelfChain.seqProb, hw.2]
  | cons y ys ih =>
    intro w hw
    have hpred : (modeChain q).pred w y = mixturePred q w y := rfl
    have hupd : (modeChain q).update w y = bayes w fun θ => q θ y := rfl
    have hjoint : ∀ θ, w θ * ((y :: ys).map (q θ)).prod =
        mixturePred q w y * (bayes w (fun θ => q θ y) θ * (ys.map (q θ)).prod) := fun θ => by
      rw [← mul_assoc, mixturePred_mul_bayes hq hw.1, List.map_cons, List.prod_cons]; ring
    simp only [hjoint, ← mul_sum]
    rw [SelfChain.seqProb, hpred, hupd]
    by_cases hy : mixturePred q w y = 0
    · rw [hy, zero_mul, zero_mul]
    · rw [ih ⟨bayes_nonneg hw.1 fun θ => hq θ y, sum_bayes hy⟩]

/-- **Doing redraws.** Under the doing loop the probability of a token sequence `ys` is
`∏_i ∑_θ w(θ) q(θ, y_i)`: a fresh mode from the belief for every token. -/
theorem doModeChain_seqProb (q : Θ → Tok → ℝ) (w : Θ → ℝ) (ys : List Tok) :
    (doModeChain q).seqProb w ys = (ys.map (mixturePred q w)).prod := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [SelfChain.seqProb, List.map_cons, List.prod_cons, ← ih]; rfl

/-- **Doing keeps the belief at the prior surely.** Under the doing loop the state after `t`
tokens is the prior with probability `1`, so every observable keeps its value. -/
theorem doModeChain_expect [Fintype Tok] {q : Θ → Tok → ℝ} (hq : ∀ θ, IsProbabilityVector (q θ))
    {p : Θ → ℝ} (hp : IsProbabilityVector p) (t : ℕ) (f : (Θ → ℝ) → ℝ) :
    (doModeChain q).expect t f p = f p :=
  SelfChain.expect_of_update_eq_self (fun _ => rfl) (mixturePred_isProbabilityVector hq hp).2 t f

/-! ### Two modes: the token laws of seeing and doing differ -/

/-- **Two modes on binary tokens**, the setting of the research check. Mode `0` writes token `1`
with probability `4/5`, mode `1` writes it with probability `1/5`. -/
noncomputable def twoModes : Fin 2 → Fin 2 → ℝ := ![![1 / 5, 4 / 5], ![4 / 5, 1 / 5]]

/-- The faint-mode prior of the research check: the principal mode has weight `9/10`, the faint
mode `1/10`. -/
noncomputable def faintPrior : Fin 2 → ℝ := ![9 / 10, 1 / 10]

/-- Both token laws of `twoModes` are laws. -/
theorem twoModes_isLaw (θ : Fin 2) : IsProbabilityVector (twoModes θ) := by
  refine ⟨fun y => ?_, ?_⟩ <;> fin_cases θ <;> (try fin_cases y) <;>
    norm_num [twoModes, Fin.sum_univ_two]

/-- The faint-mode prior is a law. -/
theorem faintPrior_isLaw : IsProbabilityVector faintPrior := by
  refine ⟨fun θ => ?_, ?_⟩ <;> (try fin_cases θ) <;>
    norm_num [faintPrior, Fin.sum_univ_two]

/-- **Seeing commits, doing redraws, and the two token laws differ.** Two tokens `1` in a row
have probability `29/50` under seeing (one mode for both) and `1369/2500` under doing (a fresh
mode for each). Seeing makes repetition likelier. -/
theorem seeing_commits_doing_redraws :
    (modeChain twoModes).seqProb faintPrior [1, 1] = 29 / 50 ∧
      (doModeChain twoModes).seqProb faintPrior [1, 1] = 1369 / 2500 := by
  rw [modeChain_seqProb (fun θ y => (twoModes_isLaw θ).1 y) _ faintPrior_isLaw,
    doModeChain_seqProb]
  constructor <;> norm_num [twoModes, faintPrior, mixturePred, Fin.sum_univ_two]

end LeanInterp.SeeingDoing
