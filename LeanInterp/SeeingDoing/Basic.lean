import LeanInterp.Common.Information

/-!
# Seeing and doing with a hidden latent

A language model writes text as if some hidden **latent** `θ` chose it: an author, a persona, a
mode. We model one step of this with three finite sets and three kernels:

* a **prior** `p(θ)` on latents,
* an **action kernel** `p(x | θ)`, the text `x` the latent writes,
* an **outcome kernel** `p(y | x, θ)`, what follows the text.

**Seeing** `x` conditions on it (Pearl's rung 1). The model first updates its belief over the
latent and then predicts:

  `p(y | x) = ∑_θ p(θ | x) p(y | x, θ)`.

**Doing** `x` sets it from outside (Pearl's rung 2). The arrow from `θ` into `x` is cut, so `x`
says nothing about `θ` and the belief stays at the prior:

  `p(y | do(x)) = ∑_θ p(θ) p(y | x, θ)`.

Seeing is Ortega et al. (2021), Eq. 4. Doing is Pearl's backdoor adjustment with `θ` as the
adjustment set. We prove when the two agree and give a counterexample where they do not.

* They agree whenever `x` carries no information about `θ`: the posterior equals the prior
  (`seeing_eq_doing_of_posterior_eq_prior`, `seeing_eq_doing_of_act_const`).
* That condition is sufficient and not necessary. The exact condition is that the posterior shift,
  weighted by the outcome kernel, sums to zero (`seeing_eq_doing_iff`). They also agree when the
  outcome ignores the latent (`seeing_eq_doing_of_out_const`), even if `x` is informative
  (`coincide_without_independence`).
* In Ortega's prize model the two differ: seeing predicts the prize surely, doing predicts it with
  probability `1/2` (`prize_seeing`, `prize_doing`).

## Main declarations

* `bayes`: Bayes' rule on a finite set, `w(θ) lik(θ) / ∑ w lik`. Every posterior in this folder is
  one call to it.
* `Confounded`, `Confounded.evidence`, `Confounded.posterior`, `Confounded.seeing`,
  `Confounded.doing`, `Confounded.IsKernel`.
* `seeing_eq_joint_div`: seeing is the joint law divided by the evidence, `p(x, y) / p(x)`.
* `seeing_eq_doing_iff`, `seeing_eq_doing_of_posterior_eq_prior`, `seeing_eq_doing_of_act_const`,
  `seeing_eq_doing_of_out_const`.
* `prize`, `prize_seeing`, `prize_doing`, `prize_seeing_ne_doing`, `coincide_without_independence`.
-/

namespace LeanInterp.SeeingDoing

open Finset

variable {Θ X Y : Type*} [Fintype Θ]

/-! ### Bayes' rule on a finite set -/

/-- **Bayes' rule**: the posterior `w(θ) lik(θ) / ∑_θ' w(θ') lik(θ')` of a prior `w` after
evidence with likelihood `lik`. Lean reads division by zero as zero, so evidence of probability
zero gives the zero vector. -/
noncomputable def bayes (w lik : Θ → ℝ) (θ : Θ) : ℝ := w θ * lik θ / ∑ θ', w θ' * lik θ'

/-- The posterior is nonnegative when the prior and the likelihood are. -/
theorem bayes_nonneg {w lik : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ) (hl : ∀ θ, 0 ≤ lik θ) (θ : Θ) :
    0 ≤ bayes w lik θ :=
  div_nonneg (mul_nonneg (hw θ) (hl θ)) (sum_nonneg fun θ' _ => mul_nonneg (hw θ') (hl θ'))

/-- The posterior adds up to `1` when the evidence has positive probability. -/
theorem sum_bayes {w lik : Θ → ℝ} (h : ∑ θ, w θ * lik θ ≠ 0) : ∑ θ, bayes w lik θ = 1 := by
  simp only [bayes, ← sum_div]
  exact div_self h

/-- **A latent with prior zero keeps posterior zero.** Evidence can only reweight latents the prior
already allows. -/
theorem bayes_eq_zero_of_eq_zero {w : Θ → ℝ} (lik : Θ → ℝ) {θ : Θ} (h : w θ = 0) :
    bayes w lik θ = 0 := by
  simp [bayes, h]

/-- **Uninformative evidence leaves the prior alone.** A likelihood that is the same nonzero number
`c` for every latent gives back a prior `w` that adds up to `1`. -/
theorem bayes_const {w : Θ → ℝ} (hw : ∑ θ, w θ = 1) {c : ℝ} (hc : c ≠ 0) :
    bayes w (fun _ => c) = w := by
  funext θ
  simp only [bayes, ← sum_mul, hw, one_mul]
  exact mul_div_cancel_right₀ _ hc

/-- **Rescaling the likelihood changes nothing.** Multiplying the likelihood by a nonzero constant
`c` gives the same posterior. -/
theorem bayes_const_mul (w lik : Θ → ℝ) {c : ℝ} (hc : c ≠ 0) :
    bayes w (fun θ => c * lik θ) = bayes w lik := by
  funext θ
  have hsum : ∑ θ', w θ' * (c * lik θ') = c * ∑ θ', w θ' * lik θ' := by
    rw [mul_sum]; exact sum_congr rfl fun θ' _ => by ring
  simp only [bayes, hsum]
  rw [show w θ * (c * lik θ) = c * (w θ * lik θ) by ring, mul_div_mul_left _ _ hc]

/-! ### The confounded generator -/

variable (Θ X Y) in
/-- A **confounded generator**: a latent `θ` drawn from `prior`, then text `x` from `act θ`, then
an outcome `y` from `out θ x`. The latent confounds `x` and `y`: it causes both. -/
structure Confounded where
  /-- The prior `p(θ)` on latents (authors, personas, modes). -/
  prior : Θ → ℝ
  /-- The action kernel `p(x | θ)`: the text each latent writes. -/
  act : Θ → X → ℝ
  /-- The outcome kernel `p(y | x, θ)`: what follows text `x` under latent `θ`. -/
  out : Θ → X → Y → ℝ

namespace Confounded

variable (M : Confounded Θ X Y)

/-- The **joint law** `p(θ, x, y) = p(θ) p(x | θ) p(y | x, θ)`. -/
def joint (θ : Θ) (x : X) (y : Y) : ℝ := M.prior θ * M.act θ x * M.out θ x y

/-- The **evidence** `p(x) = ∑_θ p(θ) p(x | θ)`: the probability of the text `x`. -/
def evidence (x : X) : ℝ := ∑ θ, M.prior θ * M.act θ x

/-- The **posterior** `p(θ | x)` after seeing `x`: Bayes' rule with the action likelihood. -/
noncomputable def posterior (x : X) : Θ → ℝ := bayes M.prior fun θ => M.act θ x

/-- **Seeing** `x`: `p(y | x) = ∑_θ p(θ | x) p(y | x, θ)` (Ortega et al. 2021, Eq. 4). Meaningful
as a conditional probability law when `M.evidence x ≠ 0` (`seeing_isProbabilityVector`); when
`M.evidence x = 0`, Lean's `0 / 0 = 0` convention yields the zero vector. -/
noncomputable def seeing (x : X) (y : Y) : ℝ := ∑ θ, M.posterior x θ * M.out θ x y

/-- **Doing** `x`: `p(y | do(x)) = ∑_θ p(θ) p(y | x, θ)`. The intervention cuts the arrow from
`θ` into `x`, so the belief over `θ` stays at the prior (Pearl's backdoor adjustment). -/
def doing (x : X) (y : Y) : ℝ := ∑ θ, M.prior θ * M.out θ x y

/-- The three kernels are laws: the prior is a probability vector, and so is every row of the
action and outcome kernels. -/
def IsKernel [Fintype X] [Fintype Y] : Prop :=
  IsProbabilityVector M.prior ∧ (∀ θ, IsProbabilityVector (M.act θ)) ∧
    ∀ θ x, IsProbabilityVector (M.out θ x)

/-- The posterior written out, `p(θ) p(x | θ) / p(x)`. -/
theorem posterior_apply (x : X) (θ : Θ) :
    M.posterior x θ = M.prior θ * M.act θ x / M.evidence x := rfl

/-- **Seeing is conditioning.** `p(y | x)` is the joint law `∑_θ p(θ, x, y)` divided by the
evidence `p(x)`. -/
theorem seeing_eq_joint_div (x : X) (y : Y) :
    M.seeing x y = (∑ θ, M.joint θ x y) / M.evidence x := by
  simp only [seeing, posterior_apply, joint, sum_div]
  exact sum_congr rfl fun θ _ => by ring

/-- Seeing minus doing is the posterior shift `p(θ | x) - p(θ)`, weighted by the outcome kernel. -/
theorem seeing_sub_doing (x : X) (y : Y) :
    M.seeing x y - M.doing x y = ∑ θ, (M.posterior x θ - M.prior θ) * M.out θ x y := by
  simp only [seeing, doing, ← sum_sub_distrib, sub_mul]

/-- **The exact condition for seeing to equal doing.** They agree at `(x, y)` exactly when
`∑_θ [p(θ | x) - p(θ)] p(y | x, θ) = 0`. Independence of `x` and `θ` is one way to meet it, not
the only one (`coincide_without_independence`). For genuine conditional probability semantics on
`seeing`, pair this with `M.evidence x ≠ 0` (`seeing_isProbabilityVector`). -/
theorem seeing_eq_doing_iff (x : X) (y : Y) :
    M.seeing x y = M.doing x y ↔ ∑ θ, (M.posterior x θ - M.prior θ) * M.out θ x y = 0 := by
  rw [← seeing_sub_doing, sub_eq_zero]

/-- Under `M.IsKernel`, `M.doing x` is a probability vector for every action `x`. -/
theorem doing_isProbabilityVector [Fintype X] [Fintype Y] (hK : M.IsKernel) (x : X) :
    IsProbabilityVector (M.doing x) := by
  refine ⟨fun y => sum_nonneg fun θ _ => mul_nonneg (hK.1.1 θ) ((hK.2.2 θ x).1 y), ?_⟩
  simp only [doing]
  rw [sum_comm]
  have hrow : ∀ θ, ∑ y, M.prior θ * M.out θ x y = M.prior θ := fun θ => by
    rw [← mul_sum, (hK.2.2 θ x).2, mul_one]
  rw [sum_congr rfl fun θ _ => hrow θ, hK.1.2]

/-- Under `M.IsKernel` and nonzero evidence `M.evidence x ≠ 0`, `M.seeing x` is a probability
vector. -/
theorem seeing_isProbabilityVector [Fintype X] [Fintype Y] (hK : M.IsKernel) {x : X}
    (hx : M.evidence x ≠ 0) : IsProbabilityVector (M.seeing x) := by
  have hpost_nonneg : ∀ θ, 0 ≤ M.posterior x θ := fun θ =>
    div_nonneg (mul_nonneg (hK.1.1 θ) ((hK.2.1 θ).1 x))
      (sum_nonneg fun θ' _ => mul_nonneg (hK.1.1 θ') ((hK.2.1 θ').1 x))
  refine ⟨fun y => sum_nonneg fun θ _ => mul_nonneg (hpost_nonneg θ) ((hK.2.2 θ x).1 y), ?_⟩
  simp only [seeing]
  rw [sum_comm]
  have hrow : ∀ θ, ∑ y, M.posterior x θ * M.out θ x y = M.posterior x θ := fun θ => by
    rw [← mul_sum, (hK.2.2 θ x).2, mul_one]
  rw [sum_congr rfl fun θ _ => hrow θ]
  exact sum_bayes hx

/-- **No backdoor, no gap.** If seeing `x` leaves the belief at the prior, then seeing equals doing
for every outcome. -/
theorem seeing_eq_doing_of_posterior_eq_prior {x : X} (h : ∀ θ, M.posterior x θ = M.prior θ)
    (y : Y) : M.seeing x y = M.doing x y := by
  simp only [seeing, doing, h]

/-- **Text that every latent writes equally often is uninformative.** If `p(x | θ) = c ≠ 0` for
every `θ`, the posterior after `x` is the prior. -/
theorem posterior_eq_prior_of_act_const (hprior : ∑ θ, M.prior θ = 1) {x : X} {c : ℝ}
    (hc : c ≠ 0) (hact : ∀ θ, M.act θ x = c) (θ : Θ) : M.posterior x θ = M.prior θ := by
  have : (fun θ => M.act θ x) = fun _ => c := funext hact
  simp only [posterior, this, bayes_const hprior hc]

/-- **Independence of `x` and `θ` makes seeing equal doing** (the working answer's sufficient
direction). -/
theorem seeing_eq_doing_of_act_const (hprior : ∑ θ, M.prior θ = 1) {x : X} {c : ℝ} (hc : c ≠ 0)
    (hact : ∀ θ, M.act θ x = c) (y : Y) : M.seeing x y = M.doing x y :=
  M.seeing_eq_doing_of_posterior_eq_prior (M.posterior_eq_prior_of_act_const hprior hc hact) y

/-- **An outcome that ignores the latent also makes seeing equal doing**, however informative `x`
is. If `p(y | x, θ) = r` for every `θ` and `x` has positive probability, both give `r`. -/
theorem seeing_eq_doing_of_out_const (hprior : ∑ θ, M.prior θ = 1) {x : X} (hx : M.evidence x ≠ 0)
    {y : Y} {r : ℝ} (hout : ∀ θ, M.out θ x y = r) : M.seeing x y = M.doing x y := by
  have hpost : ∑ θ, M.posterior x θ = 1 := sum_bayes hx
  simp only [seeing, doing, hout, ← sum_mul, hpost, hprior]

/-! ### Ortega's prize model: seeing and doing differ -/

/-- **Ortega's prize model** (Ortega et al. 2021, Section 2). A prize sits in box `θ`, each box
with probability `1/2`. An expert who knows `θ` opens box `x = θ`. The outcome `y` is `true`
(the prize) exactly when the opened box is `θ`. -/
noncomputable def prize : Confounded Bool Bool Bool where
  prior _ := 1 / 2
  act θ x := if x = θ then 1 else 0
  out θ x y := if y = (x == θ) then 1 else 0

/-- The prize model is a well-formed generator: all three kernels are laws. -/
theorem prize_isKernel : prize.IsKernel := by
  refine ⟨⟨fun _ => by norm_num [prize], by norm_num [prize]⟩, fun θ => ⟨fun x => ?_, ?_⟩,
    fun θ x => ⟨fun y => ?_, ?_⟩⟩ <;>
    cases θ <;> (try cases x) <;> (try cases y) <;> norm_num [prize]

/-- **Seeing the expert's box makes the prize certain**: `p(prize | x = true) = 1`. -/
theorem prize_seeing : prize.seeing true true = 1 := by
  norm_num [seeing, posterior, bayes, prize]

/-- **Doing the box leaves the prize a coin flip**: `p(prize | do(x = true)) = 1/2`. -/
theorem prize_doing : prize.doing true true = 1 / 2 := by
  norm_num [doing, prize]

/-- **Seeing and doing differ in the prize model.** The text `x` is informative about the latent,
and the outcome depends on the latent. -/
theorem prize_seeing_ne_doing : prize.seeing true true ≠ prize.doing true true := by
  rw [prize_seeing, prize_doing]; norm_num

/-- **Coincidence without independence.** A model where `x` reveals the latent completely, yet
seeing equals doing, because the outcome ignores the latent. So "seeing equals doing" does not imply
"`x` is independent of `θ`". The model is Ortega's prize model with an outcome that is a fair coin
whatever the box. -/
theorem coincide_without_independence :
    ∃ M : Confounded Bool Bool Bool, M.IsKernel ∧ M.posterior true true ≠ M.prior true ∧
      ∀ y, M.seeing true y = M.doing true y := by
  refine ⟨{ prize with out := fun _ _ _ => 1 / 2 }, ?_, ?_, fun y => ?_⟩
  · refine ⟨prize_isKernel.1, prize_isKernel.2.1, fun θ x => ⟨fun _ => by norm_num, ?_⟩⟩
    norm_num
  · norm_num [posterior, bayes, prize]
  · refine seeing_eq_doing_of_out_const _ (by norm_num [prize]) ?_ fun _ => rfl
    norm_num [evidence, prize]

end Confounded

end LeanInterp.SeeingDoing
