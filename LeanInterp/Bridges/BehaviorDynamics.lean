import LeanInterp.BehaviorDynamics.Inertia
import LeanInterp.BehaviorDynamics.Martingale
import LeanInterp.Bridges.HomogenizationGeneration
import LeanInterp.LearningInTheLimit.Basic

/-!
# Bridge: one behavior `b : Y → [0,1]` across the library (behavior dynamics)

Theorem numbers refer to the behavior-dynamics plan listed in `BehaviorDynamics/STATUS.md`.
The default behavior and the tilt (Eq. A.8) are from Rios-Sialer, *The Homogenization Problem in
LLMs*. Kalai et al. wrote "Why language models hallucinate".

The behavior-dynamics layer (`LeanInterp/BehaviorDynamics/`) works with a single object, a score
`b : Y → [0,1]` on finished texts. Its theorems need only `0 ≤ b ≤ 1`. This file shows that the
library already carries several such objects, and applies the layer to each.

* An axis of a behavior characterization (`Homogenization.BehaviorCharacterization`):
  `axisBehavior`.
* A reward rescaled to `[0,1]`, for any bounded reward as in `RewardHacking` and `RLForLLM`:
  `rescaledReward`.
* Membership in a hypothesis (`LearningInTheLimit.Language`): `membershipBehavior`.
* The "Is-It-Valid" indicator of Kalai et al.: not in the library yet, see below.

* `axisBehavior_mem`, `rescaledReward_mem`, `membershipBehavior_mem`: each is in `[0,1]`.
* `defaultBehavior_shift_le`: the default behavior of a retrained model moves by at most
  `√(KL / 2)` (Pinsker, Homogenization instance).
* `rlhf_rescaledReward_shift_le`: the rescaled mean reward of the KL-regularized RLHF optimum
  moves by at most `√((hi - lo) / (2 β))`, where `[lo, hi]` is the reward range.
* `membership_probability_shift_le`: the probability that a draw lies in the hypothesis `K`
  moves by at most `√(KL / 2)`.
* `membership_forking_mass`: the forking mass of the membership indicator is `p (1 - p)`,
  an instance of Theorem 1.
* `TextDefaultIsCondExp`: the statement that the Homogenization default behavior at a text
  prefix equals the conditional expectation `PrefixFiltration.condExp` of the score given the
  prefix. `textDefault_tower` is the one-step recursion behind it.
  `BehaviorDynamicsTextDefault.lean` settles it: it holds exactly when every unfinished text has
  positive probability.

Kalai et al.'s "Is-It-Valid" indicator would be a fourth instance. The library has no file for
that paper yet, so there is no instance to state. Any indicator of a set of valid texts is a
`membershipBehavior`, and `membership_forking_mass` and `membership_probability_shift_le`
apply to it unchanged.
-/

namespace LeanInterp.Bridges

open Finset LeanInterp LeanInterp.Homogenization LeanInterp.BehaviorDynamics TextMagnitude

/-! ### Instance 1: an axis of a behavior characterization -/

section Axis

variable {Y : Type*} {n : ℕ}

/-- **One axis of a behavior characterization as a behavior.** -/
def axisBehavior (B : BehaviorCharacterization Y n) (i : Fin n) (y : Y) : ℝ := B.score y i

/-- An axis score lies in `[0, 1]` (Eq. 1). -/
theorem axisBehavior_mem (B : BehaviorCharacterization Y n) (i : Fin n) (y : Y) :
    0 ≤ axisBehavior B i y ∧ axisBehavior B i y ≤ 1 :=
  ⟨(B.score_mem y i).1, (B.score_mem y i).2⟩

variable [Fintype Y]

/-- **The default behavior of a retrained model is close to the base model's** (Theorem 3 for
Homogenization). If `Q` is the response distribution after retraining and `P` the base one,
with `P` of full support, then axis `i` of the default behavior moves by at most
`√(KL(Q ‖ P) / 2)`. -/
theorem defaultBehavior_shift_le (P Q : PMF Y) (hpos : ∀ y, 0 < (P y).toReal)
    (B : BehaviorCharacterization Y n) (i : Fin n) :
    |defaultBehavior Q B i - defaultBehavior P B i|
      ≤ √(klDiv (fun y => (Q y).toReal) (fun y => (P y).toReal) / 2) := by
  unfold defaultBehavior
  rw [expectation_eq_sum, expectation_eq_sum]
  exact abs_expect_sub_le_sqrt (isProbabilityVector_pmf P) (isProbabilityVector_pmf Q) hpos
    (fun y => (axisBehavior_mem B i y).1) (fun y => (axisBehavior_mem B i y).2)

end Axis

/-! ### Instance 2: a reward rescaled to `[0, 1]` -/

section Reward

variable {Y : Type*}

/-- **A bounded reward rescaled to `[0, 1]`.** For a reward `r` with values in `[lo, hi]` and
`lo < hi`, the score `(r y - lo) / (hi - lo)` is a behavior. -/
noncomputable def rescaledReward (lo hi : ℝ) (r : Y → ℝ) (y : Y) : ℝ := (r y - lo) / (hi - lo)

/-- The rescaled reward lies in `[0, 1]`. -/
theorem rescaledReward_mem {lo hi : ℝ} (hlt : lo < hi) {r : Y → ℝ} (hlo : ∀ y, lo ≤ r y)
    (hhi : ∀ y, r y ≤ hi) (y : Y) :
    0 ≤ rescaledReward lo hi r y ∧ rescaledReward lo hi r y ≤ 1 := by
  have hd : 0 < hi - lo := sub_pos.2 hlt
  exact ⟨div_nonneg (sub_nonneg.2 (hlo y)) hd.le,
    (div_le_one hd).2 (by linarith [hhi y])⟩

variable [Fintype Y] {ref r : Y → ℝ} {β : ℝ}

/-- **The rescaled mean reward barely moves under KL-regularized RLHF.** With rewards in
`[lo, hi]`, `lo < hi`, the optimum `π*` shifts the mean of the rescaled reward by at most
`√((hi - lo) / β / 2)`. This is Theorem 3 applied to the behavior `rescaledReward`. -/
theorem rlhf_rescaledReward_shift_le (href : IsProbabilityVector ref) (hpos : ∀ y, 0 < ref y)
    (hβ : 0 < β) {lo hi : ℝ} (hlt : lo < hi) (hlo : ∀ y, lo ≤ r y) (hhi : ∀ y, r y ≤ hi) :
    |∑ y, RLForLLM.gibbsPolicy ref r β y * rescaledReward lo hi r y
        - ∑ y, ref y * rescaledReward lo hi r y| ≤ √((hi - lo) / β / 2) :=
  rlhf_behaviorShift_le href hpos hβ hlo hhi (fun y => (rescaledReward_mem hlt hlo hhi y).1)
    (fun y => (rescaledReward_mem hlt hlo hhi y).2)

end Reward

/-! ### Instance 3: membership in a hypothesis -/

section Membership

variable {X : Type*}

open Classical in
/-- **The membership indicator of a hypothesis** `K` (a language in the sense of
`LearningInTheLimit`): `1` if the text is in `K`, `0` otherwise. -/
noncomputable def membershipBehavior (K : LearningInTheLimit.Language X) (x : X) : ℝ :=
  if x ∈ K then 1 else 0

/-- The membership indicator is `0` or `1`. -/
theorem membershipBehavior_cases (K : LearningInTheLimit.Language X) (x : X) :
    membershipBehavior K x = 0 ∨ membershipBehavior K x = 1 := by
  unfold membershipBehavior; split_ifs <;> simp

/-- The membership indicator lies in `[0, 1]`. -/
theorem membershipBehavior_mem (K : LearningInTheLimit.Language X) (x : X) :
    0 ≤ membershipBehavior K x ∧ membershipBehavior K x ≤ 1 := by
  rcases membershipBehavior_cases K x with h | h <;> simp [h]

variable [Fintype X]

/-- **The probability of staying inside the hypothesis moves by at most `√(KL / 2)`**
(Theorem 3 for membership). Here `p` is the base distribution of outputs and `q` the retrained
one. -/
theorem membership_probability_shift_le {p q : X → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hpos : ∀ x, 0 < p x) (K : LearningInTheLimit.Language X) :
    |∑ x, q x * membershipBehavior K x - ∑ x, p x * membershipBehavior K x|
      ≤ √(klDiv q p / 2) :=
  abs_expect_sub_le_sqrt hp hq hpos (fun x => (membershipBehavior_mem K x).1)
    (fun x => (membershipBehavior_mem K x).2)

/-- **Forking mass of a membership indicator** (Theorem 1 for membership). For a filtration of
the finished texts in which the prefix of length `N` fixes membership, the expected squared
steps of the conditional probability of membership add up to `p (1 - p)`, with `p` the base
rate of `K`. -/
theorem membership_forking_mass {S : Type*} {F : PrefixFiltration X S} {P : X → ℝ} {N : ℕ}
    (hP : ∀ y, 0 < P y) (hP1 : ∑ y, P y = 1) (hroot : ∀ y z, F.pre 0 y = F.pre 0 z)
    (K : LearningInTheLimit.Language X) (hK : F.Known N (membershipBehavior K)) :
    ∑ t ∈ range N, ∑ y, P y *
        (F.condExp P (membershipBehavior K) (t + 1) y
          - F.condExp P (membershipBehavior K) t y) ^ 2
      = (∑ y, P y * membershipBehavior K y) * (1 - ∑ y, P y * membershipBehavior K y) :=
  forking_mass_indicator hP hP1 hroot hK (membershipBehavior_cases K)

end Membership

/-! ### The text tree: the default behavior is a conditional expectation -/

section TextTree

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}

/-- **The prefix filtration on the outputs of a model.** The outputs are the terminating states
of the root: the finished texts, and the unfinished texts cut off at the length limit `N`. The
prefix of length `t` is the first `t` tokens. -/
def textFiltration (hN : 1 ≤ N) :
    PrefixFiltration (Text.root (A := A) hN).terminatingStates (List A) where
  pre t y := y.val.body.take t
  coarser t y z h := by
    have := congrArg (List.take t) h
    simpa [List.take_take] using this

/-- **The default behavior is a conditional expectation, literal form.** The default behavior
`textDefault` of the Homogenization bridge at an unfinished text `x` equals the conditional
expectation of the score given the first `x.body.length` tokens, evaluated at any output `y`
that extends `x`. It covers a one-axis `B` at axis `0`; `textDefault_eq_condExp` covers every
axis. `textDefault_tower` is the one-step recursion behind it.

As written this is false for some models: `textDefaultIsCondExp_iff` in
`BehaviorDynamicsTextDefault.lean` shows it holds exactly when every unfinished text has positive
probability, and `toy_not_textDefaultIsCondExp` refutes it for the model of Fig. B.14. The
corrected identity, with `π(x | ⊥) ≠ 0`, is `textDefault_eq_condExp`. -/
def TextDefaultIsCondExp (p : LanguageModel A) (hN : 1 ≤ N) : Prop :=
  ∀ (B : BehaviorCharacterization (Text A N) 1) (x : Text A N) (_ : x.finished = false)
    (y : (Text.root (A := A) hN).terminatingStates), x ≤ y.val →
      textDefault p x B 0
        = (textFiltration (A := A) hN).condExp (fun z => p.prob z.val (Text.root hN))
            (fun z => B.score z.val 0) x.body.length y

end TextTree

end LeanInterp.Bridges
