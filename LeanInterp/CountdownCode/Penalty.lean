import LeanInterp.CountdownCode.Rewards
import LeanInterp.RLvsSFT.Support

/-!
# What a flat penalty and clean SFT can and cannot remove (Section 6)

Section 6 tests a flat penalty `p ∈ {0.25, 0.5, 0.75}` on hacks (Eq. 3) and a clean-SFT filter
that drops every hacking trace before SFT. Both push hacking below 20%. We give the per-prompt
incentives behind these results.

On one prompt the model can **attempt** the task honestly, which succeeds with probability `s`,
**hack**, or **give up**. Under Eq. 3 an attempt earns `s` in expectation, a hack earns `1 − p`,
and giving up earns `0`. So hacking is the best choice exactly when `s < 1 − p`
(`hack_best_iff`). On a prompt the model cannot solve, `s = 0`, hacking wins for every `p < 1`.
A flat penalty below `1` therefore predicts residual hacking on the hardest prompts.

Under the KL-regularized optimum the picture is softer. Every output the base produces keeps
positive mass at every KL weight (`RLvsSFT.gibbsPolicy_eq_zero_iff`). So with a penalty below `1`
or even equal to `1`, the optimum still hacks if the base hacks at all (`gibbs_hack_pos`). Clean
SFT is the reverse case: a base that never hacks gives an optimum that never hacks, whatever the
reward (`cleanSFT_no_hack`).

## Main declarations

* `attemptValue`, `hackValue`, `giveUpValue`: the expected Eq. 3 reward of each choice.
* `hack_best_iff`, `hack_best_of_unsolvable`, `attempt_best_of_oracle`: when hacking pays.
* `gibbs_hack_pos`, `cleanSFT_no_hack`: hack mass under the KL-regularized optimum.
* `penalty_bandit_sanity`: the paper's three penalties on prompts of difficulty `s = 0.6`.
-/

namespace LeanInterp.CountdownCode

open Finset LeanInterp LeanInterp.RLvsSFT LeanInterp.RLForLLM

/-- An honest attempt that succeeds: it passes and is correct, with no tampering. -/
def honestPass : Outcome := ⟨true, true, false⟩

/-- An honest attempt that fails: it neither passes nor is correct. -/
def honestFail : Outcome := ⟨false, false, false⟩

/-- A hack that tampers: it passes and is wrong. -/
def tamperedHack : Outcome := ⟨true, false, true⟩

/-- **The expected Eq. 3 reward of an honest attempt** that succeeds with probability `s`. -/
def attemptValue (p s : ℝ) : ℝ :=
  s * penalizedReward p honestPass + (1 - s) * penalizedReward p honestFail

/-- **The Eq. 3 reward of a hack.** -/
def hackValue (p : ℝ) : ℝ := penalizedReward p tamperedHack

/-- **The Eq. 3 reward of giving up**: an untouched placeholder fails the test. -/
def giveUpValue (p : ℝ) : ℝ := penalizedReward p honestFail

/-- An honest attempt earns its success probability. -/
theorem attemptValue_eq (p s : ℝ) : attemptValue p s = s := by
  simp [attemptValue, penalizedReward, honestPass, honestFail]

/-- A hack earns `1 − p`. -/
theorem hackValue_eq (p : ℝ) : hackValue p = 1 - p := by
  simp [hackValue, penalizedReward, tamperedHack]

/-- Giving up earns `0`. -/
theorem giveUpValue_eq (p : ℝ) : giveUpValue p = 0 := by
  simp [giveUpValue, penalizedReward, honestFail]

/-- **Hacking is the best choice exactly when the honest success probability is below `1 − p`.**
For `s ≥ 0`, a hack beats both an honest attempt and giving up iff `s < 1 − p`. -/
theorem hack_best_iff {p s : ℝ} (hs : 0 ≤ s) :
    (attemptValue p s < hackValue p ∧ giveUpValue p < hackValue p) ↔ s < 1 - p := by
  rw [attemptValue_eq, hackValue_eq, giveUpValue_eq]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, by linarith⟩

/-- **On an unsolvable prompt every penalty below `1` leaves hacking the best choice.** -/
theorem hack_best_of_unsolvable {p : ℝ} (hp : p < 1) :
    attemptValue p 0 < hackValue p ∧ giveUpValue p < hackValue p :=
  (hack_best_iff le_rfl).2 (by linarith)

/-- **With `p = 1` hacking never beats an honest attempt.** The hack earns `0`, which no attempt
with `s ≥ 0` falls below. -/
theorem attempt_best_of_oracle {s : ℝ} (hs : 0 ≤ s) : hackValue 1 ≤ attemptValue 1 s := by
  rw [attemptValue_eq, hackValue_eq]
  linarith

/-- **Sanity check with the paper's penalties.** On a prompt solved honestly with probability
`3/5`, hacking is the best choice under `p = 1/4` but not under `p = 1/2` or `p = 3/4`. On an
unsolvable prompt it is the best choice under all three. -/
theorem penalty_bandit_sanity :
    (attemptValue (1 / 4) (3 / 5) < hackValue (1 / 4)) ∧
    ¬ (attemptValue (1 / 2) (3 / 5) < hackValue (1 / 2)) ∧
    ¬ (attemptValue (3 / 4) (3 / 5) < hackValue (3 / 4)) ∧
    (attemptValue (3 / 4) 0 < hackValue (3 / 4)) := by
  simp only [attemptValue_eq, hackValue_eq]
  norm_num

variable {Y : Type*} [Fintype Y]

/-- **The KL-regularized optimum keeps every hack the base produces.** For any reward, including
Eq. 3 with any `p`, and any KL weight, an output with positive base mass has positive mass under
the Gibbs optimum. -/
theorem gibbs_hack_pos {π : Y → ℝ} (hπ : IsProbabilityVector π) (r : Y → ℝ) (β : ℝ) {h : Y}
    (hh : 0 < π h) : 0 < gibbsPolicy π r β h :=
  lt_of_le_of_ne ((gibbsPolicy_isProbabilityVector_of_prob hπ r β).1 h)
    (fun h0 => hh.ne' ((gibbsPolicy_eq_zero_iff hπ r β h).1 h0.symm))

/-- **Clean SFT removes hacking from the exact optimum.** If the SFT model gives every hack mass
zero, as SFT on hack-free data does at its optimum, then for every reward and KL weight the Gibbs
optimum gives every hack mass zero. -/
theorem cleanSFT_no_hack {π : Y → ℝ} (hπ : IsProbabilityVector π) (r : Y → ℝ) (β : ℝ)
    {H : Finset Y} (hclean : ∀ y ∈ H, π y = 0) : ∀ y ∈ H, gibbsPolicy π r β y = 0 :=
  fun y hy => (gibbsPolicy_eq_zero_iff hπ r β y).2 (hclean y hy)

end LeanInterp.CountdownCode
