import LeanInterp.Hallucination.ReductionSanity
import LeanInterp.Homogenization.Binary
import LeanInterp.Bridges.BehaviorDynamics

/-!
# The Is-It-Valid axis (Rios-Sialer, Appendix B.3.2; Kalai et al.)

Kalai, Nachum, Vempala and Zhang split the plausible responses to a prompt `c` into valid ones
`V_c` and errors `E_c`. A model hallucinates when it outputs an error. Appendix B.3.2 of the
Homogenization paper reads their Is-It-Valid (IIV) question as one behavior axis,
`B_IIV(x) = 1[x ∈ V]`, and states `⟨B_IIV⟩ = 1 - err`.

We take a response to be a pair `(c, r)`, as Kalai et al. do. The model's distribution over
pairs is `µ(c) q(r | c)`. The default behavior of the IIV axis is the probability of a valid
pair. It equals `1 - err` when the model puts no mass outside `V_c ∪ E_c`, which is Kalai et al.'s
standing assumption `IsResponseDist`. Without it the identity fails.

## Main declarations

* `iivCharacterization`: the IIV axis on pairs.
* `jointVector`, `jointPMF`: the model's distribution over pairs.
* `defaultBehavior_iiv`: `⟨B_IIV⟩ = 1 - err`.
* `expectedDeviance_iiv`: the expected deviance on the IIV axis is `2 err (1 - err)`.
* `iiv_needs_plausible`: the identity fails for a model with mass on an implausible response.
* `iivScore_eq_membershipBehavior`: the IIV score is a membership indicator, so the
  behavior-dynamics results apply.
* `example_defaultBehavior_iiv`: Kalai et al.'s uniform example has `⟨B_IIV⟩ = 1/4`.
-/

noncomputable section

namespace LeanInterp.Bridges

open Finset LeanInterp LeanInterp.Homogenization LeanInterp.Hallucination

variable {C R : Type*} [Fintype C] [Fintype R]

open Classical in
/-- **The IIV score** of a pair `(c, r)`: `1` if `r` is a valid response to `c`, else `0`. -/
def iivScore (S : Setting C R) (x : C × R) : ℝ := if x.2 ∈ S.valid x.1 then 1 else 0

/-- **The IIV axis** (Appendix B.3.2), `B_IIV(x) = 1[x ∈ V]`, as a one-axis behavior
characterization on prompt-response pairs. -/
def iivCharacterization (S : Setting C R) : BehaviorCharacterization (C × R) 1 where
  score x _ := iivScore S x
  score_mem x _ := by unfold iivScore; split_ifs <;> simp

/-- The IIV axis is binary: every score is `0` or `1`. -/
theorem iivCharacterization_isBinary (S : Setting C R) :
    IsBinaryAxis (iivCharacterization S) := fun x => by
  change iivScore S x = 0 ∨ iivScore S x = 1
  unfold iivScore; split_ifs <;> simp

/-- **The model's distribution over pairs**: prompt `c` with probability `µ(c)`, then response
`r` with probability `q(r | c)`. -/
def jointVector (S : Setting C R) (q : C → R → ℝ) (x : C × R) : ℝ := S.prompt x.1 * q x.1 x.2

/-- The distribution over pairs is a probability vector when `q` is a response distribution. -/
theorem jointVector_isProbabilityVector (S : Setting C R) {q : C → R → ℝ}
    (hq : S.IsResponseDist q) : IsProbabilityVector (jointVector S q) := by
  refine ⟨fun x => mul_nonneg (S.prompt_isProb.1 x.1) (hq.1 x.1 x.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [jointVector, ← mul_sum, hq.2.2, mul_one]
  exact S.prompt_isProb.2

/-- The distribution over pairs as a `PMF`, given that it is a probability vector. -/
def jointPMF (S : Setting C R) (q : C → R → ℝ) (hp : IsProbabilityVector (jointVector S q)) :
    PMF (C × R) :=
  hp.toPMF

/-- The default behavior of the IIV axis is the joint mass of the valid pairs. -/
theorem defaultBehavior_iiv_eq_mass (S : Setting C R) (q : C → R → ℝ)
    (hp : IsProbabilityVector (jointVector S q)) :
    defaultBehavior (jointPMF S q hp) (iivCharacterization S) 0 =
      S.mass q fun c r => r ∈ S.valid c := by
  classical
  rw [defaultBehavior, expectation_eq_sum, Fintype.sum_prod_type]
  unfold Setting.mass
  refine sum_congr rfl fun c _ => sum_congr rfl fun r _ => ?_
  rw [jointPMF, hp.toPMF_toReal]
  change jointVector S q (c, r) * iivScore S (c, r) = _
  unfold jointVector iivScore
  split_ifs <;> simp

/-- **Appendix B.3.2: `⟨B_IIV⟩ = 1 - err`.** If the model `q` puts all its mass on plausible
responses (`S.IsResponseDist q`), the default behavior of the IIV axis is one minus the
hallucination rate `err = p̂(E)`. Valid and error responses are disjoint and cover the support. -/
theorem defaultBehavior_iiv (S : Setting C R) {q : C → R → ℝ} (hq : S.IsResponseDist q) :
    defaultBehavior (jointPMF S q (jointVector_isProbabilityVector S hq))
      (iivCharacterization S) 0 = 1 - S.errRate q := by
  classical
  rw [defaultBehavior_iiv_eq_mass, eq_sub_iff_add_eq, ← S.mass_univ hq]
  unfold Setting.errRate Setting.mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  by_cases hv : r ∈ S.valid c
  · have he : r ∉ S.error c := fun h => disjoint_left.1 (S.disjoint_valid_error c) hv h
    simp [hv, he]
  · by_cases he : r ∈ S.error c
    · simp [hv, he]
    · simp [hv, he, hq.2.1 c r hv he]

/-- **The expected deviance on the IIV axis is `2 err (1 - err)`.** The IIV axis is binary, so
Appendix B.3.1 applies with `µ = 1 - err`. A model that never errs, or always errs, has zero
deviance on this axis. -/
theorem expectedDeviance_iiv (S : Setting C R) {q : C → R → ℝ} (hq : S.IsResponseDist q) :
    expectedDeviance (jointPMF S q (jointVector_isProbabilityVector S hq))
      (iivCharacterization S) = 2 * S.errRate q * (1 - S.errRate q) := by
  rw [expectedDeviance_binary _ _ (iivCharacterization_isBinary S), defaultBehavior_iiv S hq]
  ring

/-- **The IIV score is a membership indicator.** It is `membershipBehavior` of the set of valid
pairs, so the behavior-dynamics results for membership (`membership_forking_mass`,
`membership_probability_shift_le`) apply to hallucination. -/
theorem iivScore_eq_membershipBehavior (S : Setting C R) :
    iivScore S = membershipBehavior {x : C × R | x.2 ∈ S.valid x.1} := by
  classical
  funext x
  unfold iivScore membershipBehavior
  by_cases h : x.2 ∈ S.valid x.1 <;> simp [h]

/-! ### The plausibility hypothesis is needed -/

namespace Implausible

/-- One valid response `0`, one error `1`, and a third response `2` in neither set. -/
def setting : Setting Unit (Fin 3) :=
  Setting.noPrompt {0} {1} (by decide) ⟨1, by decide⟩

/-- A model that always outputs the implausible response `2`. -/
def model : Unit → Fin 3 → ℝ := fun _ r => if r = 2 then 1 else 0

/-- The model's distribution over pairs is a probability vector. -/
theorem model_isProbabilityVector : IsProbabilityVector (jointVector setting model) := by
  refine ⟨fun x => ?_, ?_⟩
  · simp only [jointVector, setting, Setting.noPrompt, model, one_mul]
    split_ifs <;> norm_num
  · rw [Fintype.sum_prod_type]
    simp [jointVector, setting, Setting.noPrompt, model]

/-- **`⟨B_IIV⟩ = 1 - err` needs the plausibility hypothesis.** This model never outputs a valid
response and never outputs an error, so `⟨B_IIV⟩ = 0` while `1 - err = 1`. The paper relies on
Kalai et al.'s partition of the plausible outputs, which excludes such a model. -/
theorem iiv_needs_plausible :
    defaultBehavior (jointPMF setting model model_isProbabilityVector)
        (iivCharacterization setting) 0 = 0 ∧ 1 - setting.errRate model = 1 := by
  rw [defaultBehavior_iiv_eq_mass]
  constructor
  · simp [Setting.mass, setting, Setting.noPrompt, model]
  · simp [Setting.errRate, Setting.mass, setting, Setting.noPrompt, model]

end Implausible

/-! ### Sanity check: Kalai et al.'s uniform example -/

/-- **Sanity check.** In Kalai et al.'s example (valid `{0}`, errors `{1, 2, 3}`, uniform model)
the hypothesis holds, `err = 3/4`, and the IIV default behavior is `1/4`. -/
theorem example_defaultBehavior_iiv :
    defaultBehavior (jointPMF Example.exampleSetting Example.uniformModel
        (jointVector_isProbabilityVector _ Example.uniform_isResponseDist))
      (iivCharacterization Example.exampleSetting) 0 = 1 / 4 := by
  rw [defaultBehavior_iiv _ Example.uniform_isResponseDist, Example.errRate_example]
  norm_num

/-- **Sanity check.** In the same example the expected deviance on the IIV axis is `3/8`. -/
theorem example_expectedDeviance_iiv :
    expectedDeviance (jointPMF Example.exampleSetting Example.uniformModel
        (jointVector_isProbabilityVector _ Example.uniform_isResponseDist))
      (iivCharacterization Example.exampleSetting) = 3 / 8 := by
  rw [expectedDeviance_iiv _ Example.uniform_isResponseDist, Example.errRate_example]
  norm_num

end LeanInterp.Bridges
