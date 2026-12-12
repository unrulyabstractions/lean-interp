import LeanInterp.RLvsSFT.Gradient
import LeanInterp.RLvsSFT.Limit
import LeanInterp.RLvsSFT.TiltPath

/-!
# Natural policy gradient follows the tilt path; plain policy gradient does not

A **bandit** has a finite set `Y` of actions and a reward `r : Y → ℝ`. A **law** is a probability
distribution on `Y`; the laws form the **simplex**. A **tabular softmax policy** has one real
parameter `θ_a` per action, its **logit**, and plays the law `π_θ(a) = exp θ_a / ∑_b exp θ_b`
(`softmaxPolicy`). Its expected reward is `J(θ) = E_{π_θ}[r] = ∑_a π_θ(a) r(a)`
(`softmaxReturn`). The **advantage** of `a` is `A(a) = r(a) − J(θ)`, and the gradient of `J` is
`π_θ ⊙ A`, the vector with entries `π_θ(a) A(a)`. Training starts from logits `θ₀`; the
**base law** is `π₀ = π_{θ₀}`.

The **exponential tilt** of `π₀` at strength `β` is `π₀ exp(β r) / Z`, where `Z` makes the
weights sum to one (`Bridges.tilt`). For `β > 0` it is the maximizer of `E_q[r] − (1/β) KL(q ‖ π₀)`
over laws `q`: the optimum of RL with a KL penalty of weight `1/β` (`gibbsPolicy_eq_tilt`). As
`β` runs over the reals, the tilts of `π₀` form a curve in the simplex, the **tilt path**. This
file asks which training dynamics stay on it.

* **Natural policy gradient stays on the path.** The Fisher matrix of the softmax family is
  `F = diag π − π πᵀ` (`fisherMatrix_apply`). It measures how much the law changes when the
  logits move. A natural-gradient direction is a solution `w` of
  `F w = ∇J`; the solutions are exactly the advantage plus a constant (`isNaturalGradient_iff`).
  Every iterate of `θ ← θ + η w` therefore plays the tilt of `π₀` at strength `t η` after `t`
  steps (`softmax_eq_tilt_of_natural_steps`, `softmax_npgIterate`). The natural-gradient flow
  plays the tilt at strength `s` at time `s` (`softmax_eq_tilt_of_natural_flow`). This is the
  bandit case of the softmax NPG update of Agarwal, Kakade, Lee and Mahajan (JMLR 2021): each
  step multiplies every probability by `exp(η r(a))` and renormalizes.
* **Plain policy gradient leaves the path.** One step `θ ← θ + η π ⊙ A` from the base
  `(1/4, 1/4, 1/2)` with reward `(0, 1, 2)` reaches a law that is no tilt of the base, for every
  nonzero step size `η` (`pgStep_leaves_tiltPath`). The base must be nonuniform: from a uniform
  base the first step is a tilt (`pgStep_uniform`). With two actions and distinct rewards, every
  law of full support lies on the path, so every plain policy-gradient iterate does too
  (`pgIterate_two_arms`).
* **Transport.** NPG iterates inherit the theorems about tilts (`RLvsSFT.NaturalGradientTransport`).

Step sizes and times may be any real numbers. A negative step size is a descent step; the results
hold for it too, with a negative tilt strength.

## Main declarations

* `softmaxPolicy_add_smul`: adding `t r` to the logits tilts the policy at strength `t`.
* `banditAdvantage`, `banditGradient`, `fisherMatrix`, `IsNaturalGradient`, `isNaturalGradient_iff`.
* `npgStep`, `npgIterate`, `softmax_npgIterate`, `softmax_eq_tilt_of_natural_steps`,
  `softmax_eq_tilt_of_natural_flow`.
* `pgStep`, `pgIterate`, `pgStep_mem_tiltPath_iff`, `pgStep_leaves_tiltPath`, `pgStep_uniform`,
  `pgIterate_two_arms`.
-/

namespace LeanInterp.RLvsSFT

open Finset Real Matrix LeanInterp LeanInterp.RLForLLM LeanInterp.Bridges

variable {Y : Type*} [Fintype Y]

/-! ### Softmax logits and the tilt -/

/-- **Adding `t r` to the logits tilts the policy at strength `t`.** The softmax of `θ + t r` is
the tilt of `softmax θ` by `r` at strength `t`. Moving along the reward in logit space is moving
along the tilt path in the simplex. -/
theorem softmaxPolicy_add_smul (θ r : Y → ℝ) (t : ℝ) :
    softmaxPolicy (θ + t • r) = tilt (softmaxPolicy θ) r t := by
  funext y
  have : Nonempty Y := ⟨y⟩
  have hS : (∑ k, exp (θ k)) ≠ 0 := (softmax_denominator_pos θ).ne'
  simp only [softmaxPolicy, tilt_eq, tiltNorm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, exp_add,
    div_mul_eq_mul_div, ← sum_div]
  rw [div_div_div_cancel_right₀ hS]

/-- The same with a constant `c` added to every logit: the constant changes nothing. -/
theorem softmaxPolicy_add_const_smul (θ r : Y → ℝ) (t c : ℝ) :
    softmaxPolicy (fun a => θ a + t * r a + c) = tilt (softmaxPolicy θ) r t := by
  rw [softmaxPolicy_add_const, ← softmaxPolicy_add_smul]
  rfl

/-- **Two logit vectors give the same policy exactly when they differ by a constant.** -/
theorem softmaxPolicy_eq_iff [Nonempty Y] (θ θ' : Y → ℝ) :
    softmaxPolicy θ = softmaxPolicy θ' ↔ ∃ c : ℝ, ∀ y, θ' y = θ y + c := by
  constructor
  · intro h
    refine ⟨log (∑ k, exp (θ' k)) - log (∑ k, exp (θ k)), fun y => ?_⟩
    have hlog := congrArg (fun p => log (p y)) h
    simp only [log_softmaxPolicy] at hlog
    linarith
  · rintro ⟨c, hc⟩
    rw [show θ' = fun y => θ y + c from funext hc, softmaxPolicy_add_const]

/-! ### Advantage and policy gradient -/

/-- **The advantage** `A(a) = r(a) − J(θ)`: how much better action `a` is than the average
action under the softmax policy of `θ`. -/
noncomputable def banditAdvantage (r θ : Y → ℝ) (a : Y) : ℝ := r a - softmaxReturn r θ

/-- **The policy gradient** of the tabular softmax policy: entry `a` is `π_θ(a) A(a)`, the
derivative of `J` in the logit `θ_a` (`hasDerivAt_banditGradient`). -/
noncomputable def banditGradient (r θ : Y → ℝ) (a : Y) : ℝ :=
  softmaxPolicy θ a * banditAdvantage r θ a

/-- **The advantage has mean zero** under the policy. -/
theorem sum_mul_banditAdvantage [Nonempty Y] (r θ : Y → ℝ) :
    ∑ a, softmaxPolicy θ a * banditAdvantage r θ a = 0 := by
  simp only [banditAdvantage, mul_sub, sum_sub_distrib, ← sum_mul,
    (softmaxPolicy_isProbabilityVector θ).2, one_mul, softmaxReturn, sub_self]

section Fisher

variable [DecidableEq Y]

/-- **`banditGradient` is the gradient of the expected reward.** Moving the logit `θ_a` alone
changes `J` at rate `π_θ(a) A(a)` (`RLForLLM.hasDerivAt_softmaxReturn_coord`). -/
theorem hasDerivAt_banditGradient [Nonempty Y] (r θ : Y → ℝ) (a : Y) :
    HasDerivAt (fun s : ℝ => softmaxReturn r (θ + s • Pi.single a 1)) (banditGradient r θ a) 0 :=
  hasDerivAt_softmaxReturn_coord r θ a

/-- **The Fisher information matrix** of the tabular softmax family at `θ`:
`F(a, b) = E_{y ∼ π_θ}[s_a(y) s_b(y)]`. Here `s_a(y) = 1[y = a] − π_θ(a)` is the score, the
derivative of `ln π_θ(y)` in the logit `θ_a` (`RLForLLM.softmaxScore` in direction `e_a`). -/
noncomputable def fisherMatrix (θ : Y → ℝ) : Matrix Y Y ℝ := fun a b =>
  ∑ y, softmaxPolicy θ y * (softmaxScore θ (Pi.single a 1) y * softmaxScore θ (Pi.single b 1) y)

/-- **The Fisher matrix is `diag π − π πᵀ`**: `F(a, b) = π(a) (1[a = b] − π(b))`. -/
theorem fisherMatrix_apply [Nonempty Y] (θ : Y → ℝ) (a b : Y) :
    fisherMatrix θ a b = softmaxPolicy θ a * ((if a = b then 1 else 0) - softmaxPolicy θ b) := by
  have hscore : ∀ c y, softmaxScore θ (Pi.single c 1) y = (if y = c then 1 else 0)
      - softmaxPolicy θ c := fun c y => by
    simp [softmaxScore, Pi.single_apply, eq_comm]
  have total := (softmaxPolicy_isProbabilityVector θ).2
  -- Expand the product of the two scores into four sums that `sum_ite_eq'` evaluates.
  have term : ∀ y, softmaxPolicy θ y * (((if y = a then 1 else 0) - softmaxPolicy θ a) *
      ((if y = b then 1 else 0) - softmaxPolicy θ b)) =
      (if y = a then (if a = b then softmaxPolicy θ a else 0) else 0)
        - softmaxPolicy θ b * (if y = a then softmaxPolicy θ a else 0)
        - softmaxPolicy θ a * (if y = b then softmaxPolicy θ b else 0)
        + softmaxPolicy θ a * softmaxPolicy θ b * softmaxPolicy θ y := fun y => by
    by_cases ha : y = a <;> by_cases hb : y = b <;> subst_vars <;> simp_all <;> ring
  simp only [fisherMatrix, hscore, term, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_ite_eq', mem_univ, ite_true, total]
  split_ifs <;> ring

variable [Nonempty Y]

/-- **The Fisher matrix applied to `w`** is `π ⊙ (w − E_π w)`. -/
theorem fisherMatrix_mulVec (θ w : Y → ℝ) (a : Y) :
    (fisherMatrix θ *ᵥ w) a = softmaxPolicy θ a * (w a - ∑ b, softmaxPolicy θ b * w b) := by
  simp only [mulVec, dotProduct, fisherMatrix_apply, mul_sub, sub_mul, sum_sub_distrib, ite_mul,
    one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, mul_assoc, ← mul_sum]

/-- **`w` is a natural-gradient direction at `θ`**: it solves the Fisher system `F w = ∇J`.
Natural gradient preconditions the gradient by the inverse Fisher matrix. Here `F` is singular,
since constant vectors lie in its kernel, so we take every solution of the system. The
pseudo-inverse direction `F⁺ ∇J` is one of them; we do not use or prove this. -/
def IsNaturalGradient (r θ w : Y → ℝ) : Prop := fisherMatrix θ *ᵥ w = banditGradient r θ

/-- **The natural-gradient directions are the advantage plus a constant.** `F w = ∇J` holds
exactly when `w = A + c` for some real `c`. Entry `a` of the system reads
`π(a) (w(a) − E_π w) = π(a) A(a)`. Every action has positive probability, so `π(a)` cancels. -/
theorem isNaturalGradient_iff (r θ w : Y → ℝ) :
    IsNaturalGradient r θ w ↔ ∃ c : ℝ, ∀ a, w a = banditAdvantage r θ a + c := by
  have hpos := softmaxPolicy_pos θ
  constructor
  · intro h
    refine ⟨∑ b, softmaxPolicy θ b * w b, fun a => ?_⟩
    have ha := congrFun h a
    rw [fisherMatrix_mulVec, banditGradient] at ha
    have hcancel := mul_left_cancel₀ (hpos a).ne' ha
    linarith
  · rintro ⟨c, hc⟩
    funext a
    -- The advantage has mean zero, so the mean of `w = A + c` is `c`.
    have hmean : ∑ b, softmaxPolicy θ b * w b = c := by
      simp only [hc, mul_add, sum_add_distrib, sum_mul_banditAdvantage, ← sum_mul,
        (softmaxPolicy_isProbabilityVector θ).2, zero_add, one_mul]
    rw [fisherMatrix_mulVec, hmean, banditGradient, hc a, add_sub_cancel_right]

/-- **The advantage is a natural-gradient direction**: `F A = π ⊙ A = ∇J`. -/
theorem isNaturalGradient_banditAdvantage (r θ : Y → ℝ) :
    IsNaturalGradient r θ (banditAdvantage r θ) :=
  (isNaturalGradient_iff r θ _).2 ⟨0, fun _ => (add_zero _).symm⟩

/-! ### Natural policy gradient follows the tilt path -/

/-- **NPG stays on the tilt path, for every choice of natural direction.** Let the logits move by
`θ_{t+1} = θ_t + η w_t`, where each `w_t` solves the Fisher system at `θ_t`. Then the policy after
`t` steps is the tilt of the initial policy at strength `t η`. The proof shows that `θ_t` is
`θ_0 + t η r` plus a constant. -/
theorem softmax_eq_tilt_of_natural_steps {r : Y → ℝ} {η : ℝ} {θ w : ℕ → Y → ℝ}
    (hstep : ∀ t, θ (t + 1) = θ t + η • w t) (hnat : ∀ t, IsNaturalGradient r (θ t) (w t))
    (t : ℕ) : softmaxPolicy (θ t) = tilt (softmaxPolicy (θ 0)) r (t * η) := by
  have shape : ∀ t : ℕ, ∃ c : ℝ, θ t = fun a => θ 0 a + (t * η) * r a + c := by
    intro t
    induction t with
    | zero => exact ⟨0, by funext a; simp⟩
    | succ t ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨c', hc'⟩ := (isNaturalGradient_iff r (θ t) (w t)).1 (hnat t)
      refine ⟨c + η * (c' - softmaxReturn r (θ t)), ?_⟩
      funext a
      rw [hstep t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc', banditAdvantage, hc]
      push_cast
      ring
  obtain ⟨c, hc⟩ := shape t
  rw [hc, softmaxPolicy_add_const_smul]

/-- **The natural-gradient flow is the tilt path.** Let the logits `θ(s)` move with velocity
`w(s)`, a natural-gradient direction at `θ(s)`, for all real times `s`. Then the policy at time
`s` is the tilt of the policy at time `0` at strength `s`. The gap `θ_a − θ_b − s (r_a − r_b)` has
derivative zero, so it stays at its initial value. -/
theorem softmax_eq_tilt_of_natural_flow {r : Y → ℝ} {θ w : ℝ → Y → ℝ}
    (hderiv : ∀ s, HasDerivAt θ (w s) s) (hnat : ∀ s, IsNaturalGradient r (θ s) (w s)) (s : ℝ) :
    softmaxPolicy (θ s) = tilt (softmaxPolicy (θ 0)) r s := by
  have pair : ∀ a b, θ s a - s * r a - θ 0 a = θ s b - s * r b - θ 0 b := fun a b => by
    let f : ℝ → ℝ := fun u => θ u a - θ u b - u * (r a - r b)
    have hf : ∀ u, HasDerivAt f 0 u := fun u => by
      obtain ⟨c, hc⟩ := (isNaturalGradient_iff r (θ u) (w u)).1 (hnat u)
      have hlin : HasDerivAt f (w u a - w u b - 1 * (r a - r b)) u :=
        ((hasDerivAt_pi.1 (hderiv u) a).sub (hasDerivAt_pi.1 (hderiv u) b)).sub
          ((hasDerivAt_id u).mul_const (r a - r b))
      rw [hc a, hc b] at hlin
      convert hlin using 1
      simp only [banditAdvantage]
      ring
    have hconst := is_const_of_deriv_eq_zero (fun u => (hf u).differentiableAt)
      (fun u => (hf u).deriv) s 0
    simp only [f, zero_mul, sub_zero] at hconst
    linarith
  obtain ⟨b⟩ := ‹Nonempty Y›
  have hθ : θ s = fun a => θ 0 a + s * r a + (θ s b - s * r b - θ 0 b) := by
    funext a
    linarith [pair a b]
  rw [hθ, softmaxPolicy_add_const_smul]

end Fisher

/-- **One step of natural policy gradient** with step size `η`, using the advantage as the
natural direction: `θ ← θ + η A`. Any other natural direction differs by a constant and gives the
same policy. -/
noncomputable def npgStep (η : ℝ) (r θ : Y → ℝ) : Y → ℝ := θ + η • banditAdvantage r θ

/-- The logits after `t` NPG steps from `θ₀`. -/
noncomputable def npgIterate (η : ℝ) (r θ₀ : Y → ℝ) (t : ℕ) : Y → ℝ := (npgStep η r)^[t] θ₀

/-- **The NPG policy after `t` steps is the tilt of the initial policy at strength `t η`.** -/
theorem softmax_npgIterate [Nonempty Y] (η : ℝ) (r θ₀ : Y → ℝ) (t : ℕ) :
    softmaxPolicy (npgIterate η r θ₀ t) = tilt (softmaxPolicy θ₀) r (t * η) := by
  classical
  exact softmax_eq_tilt_of_natural_steps (θ := npgIterate η r θ₀)
    (w := fun t => banditAdvantage r (npgIterate η r θ₀ t))
    (fun t => Function.iterate_succ_apply' _ t θ₀)
    (fun _ => isNaturalGradient_banditAdvantage r _) t

/-! ### Plain policy gradient leaves the tilt path -/

/-- **One step of plain policy gradient**: `θ ← θ + η π_θ ⊙ A`, the raw gradient without the
Fisher preconditioner. -/
noncomputable def pgStep (η : ℝ) (r θ : Y → ℝ) : Y → ℝ := θ + η • banditGradient r θ

/-- The logits after `t` plain policy-gradient steps from `θ₀`. -/
noncomputable def pgIterate (η : ℝ) (r θ₀ : Y → ℝ) (t : ℕ) : Y → ℝ := (pgStep η r)^[t] θ₀

/-- **When a plain step lands on the tilt path.** The step from `θ` reaches a tilt of `π_θ`
exactly when the update `η π_θ ⊙ A` is an affine function `β r + c` of the reward. -/
theorem pgStep_mem_tiltPath_iff [Nonempty Y] (η : ℝ) (r θ : Y → ℝ) :
    (∃ β, softmaxPolicy (pgStep η r θ) = tilt (softmaxPolicy θ) r β) ↔
      ∃ β c : ℝ, ∀ a, η * banditGradient r θ a = β * r a + c := by
  simp only [← softmaxPolicy_add_smul, softmaxPolicy_eq_iff, pgStep, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨β, c, hc⟩
    exact ⟨β, -c, fun a => by linarith [hc a]⟩
  · rintro ⟨β, c, hc⟩
    exact ⟨β, -c, fun a => by linarith [hc a]⟩

/-- **From a uniform base, the first plain step is a tilt**, at strength `η / |Y|`. Every action
has probability `1 / |Y|`, so the gradient is the advantage divided by `|Y|`. A counterexample
must start from a nonuniform base. -/
theorem pgStep_uniform (η k : ℝ) (r : Y → ℝ) :
    softmaxPolicy (pgStep η r fun _ => k) =
      tilt (softmaxPolicy fun _ => k) r (η / Fintype.card Y) := by
  have hunif : ∀ a, softmaxPolicy (fun _ : Y => k) a = 1 / Fintype.card Y := fun a => by
    have : Nonempty Y := ⟨a⟩
    have hn : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [softmaxPolicy, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have hstep : pgStep η r (fun _ => k) = fun a => (fun _ => k) a + η / Fintype.card Y * r a +
      (-(η / Fintype.card Y) * softmaxReturn r fun _ => k) := by
    funext a
    simp only [pgStep, banditGradient, banditAdvantage, hunif, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [hstep, softmaxPolicy_add_const_smul]

/-- A constant reward gives zero gradient, so plain policy gradient does not move. -/
theorem pgStep_eq_self_of_constReward [Nonempty Y] {r : Y → ℝ} {m : ℝ} (hr : ∀ a, r a = m) (η : ℝ)
    (θ : Y → ℝ) : pgStep η r θ = θ := by
  have hJ : softmaxReturn r θ = m := by
    simp only [softmaxReturn, hr, ← sum_mul, (softmaxPolicy_isProbabilityVector θ).2, one_mul]
  funext a
  simp [pgStep, banditGradient, banditAdvantage, hJ, hr]

/-- **With two actions and distinct rewards, every softmax policy lies on the tilt path.** A law
of full support on two actions is fixed by one number, the logit gap `θ 1 − θ 0`. Tilting at
strength `β` adds `β (r 1 − r 0)` to the gap of `θ₀`, so the strength
`β = (gap of θ − gap of θ₀) / (r 1 − r 0)` reaches `θ`. -/
theorem two_arms_mem_tiltPath (θ₀ θ r : Fin 2 → ℝ) (hr : r 0 ≠ r 1) :
    ∃ β, softmaxPolicy θ = tilt (softmaxPolicy θ₀) r β := by
  have hd : r 1 - r 0 ≠ 0 := sub_ne_zero.2 hr.symm
  set β := (θ 1 - θ 0 - (θ₀ 1 - θ₀ 0)) / (r 1 - r 0) with hβ
  have key : β * (r 1 - r 0) = θ 1 - θ 0 - (θ₀ 1 - θ₀ 0) := by
    rw [hβ]
    field_simp
  refine ⟨β, ?_⟩
  rw [← softmaxPolicy_add_smul, softmaxPolicy_eq_iff]
  refine ⟨θ₀ 0 + β * r 0 - θ 0, fun a => ?_⟩
  fin_cases a
  · simp
  · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith

/-- **With two actions, plain policy gradient never leaves the tilt path.** Every iterate is a
tilt of the initial policy. With equal rewards the iterates do not move. -/
theorem pgIterate_two_arms (η : ℝ) (θ₀ r : Fin 2 → ℝ) (t : ℕ) :
    ∃ β, softmaxPolicy (pgIterate η r θ₀ t) = tilt (softmaxPolicy θ₀) r β := by
  by_cases hr : r 0 = r 1
  · have hc : ∀ a, r a = r 0 := fun a => by fin_cases a <;> simp [hr]
    refine ⟨0, ?_⟩
    rw [tilt_zero _ _ (softmaxPolicy_isProbabilityVector θ₀), pgIterate,
      Function.iterate_fixed (pgStep_eq_self_of_constReward hc η θ₀)]
  · exact two_arms_mem_tiltPath θ₀ _ r hr

/-- The logits `(0, 0, ln 2)`, whose softmax is the base `(1/4, 1/4, 1/2)`. -/
noncomputable def skewedLogits : Fin 3 → ℝ := ![0, 0, log 2]

/-- The reward `(0, 1, 2)`: three actions with distinct rewards. -/
def spreadReward : Fin 3 → ℝ := ![0, 1, 2]

/-- The softmax of `(0, 0, ln 2)` is `(1/4, 1/4, 1/2)`. -/
theorem softmax_skewedLogits : softmaxPolicy skewedLogits = ![1 / 4, 1 / 4, 1 / 2] := by
  have h2 : exp (log 2) = 2 := exp_log (by norm_num)
  funext a
  fin_cases a <;> simp [softmaxPolicy, skewedLogits, Fin.sum_univ_three, h2] <;> norm_num

/-- At the base `(1/4, 1/4, 1/2)` with reward `(0, 1, 2)`, the expected reward is `5/4` and the
gradient is `(−5/16, −1/16, 3/8)`. -/
theorem banditGradient_skewed :
    banditGradient spreadReward skewedLogits = ![-5 / 16, -1 / 16, 3 / 8] := by
  have hJ : softmaxReturn spreadReward skewedLogits = 5 / 4 := by
    simp [softmaxReturn, softmax_skewedLogits, spreadReward, Fin.sum_univ_three]
    norm_num
  funext a
  simp only [banditGradient, banditAdvantage, hJ]
  fin_cases a <;> simp [softmax_skewedLogits, spreadReward] <;> norm_num

/-- **Counterexample: one plain policy-gradient step leaves the tilt path.** From the base
`(1/4, 1/4, 1/2)` with reward `(0, 1, 2)` and any step size `η ≠ 0`, the new policy is not the
base tilted at any strength `β`. The update `η (−5/16, −1/16, 3/8)` would have to equal
`β (0, 1, 2) + c`. Its first two entries force `β = η / 4`, its last two force `β = 7 η / 16`. -/
theorem pgStep_leaves_tiltPath {η : ℝ} (hη : η ≠ 0) :
    ¬ ∃ β, softmaxPolicy (pgStep η spreadReward skewedLogits) =
      tilt (softmaxPolicy skewedLogits) spreadReward β := by
  rw [pgStep_mem_tiltPath_iff, banditGradient_skewed]
  rintro ⟨β, c, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [spreadReward, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  apply hη
  linarith

end LeanInterp.RLvsSFT
