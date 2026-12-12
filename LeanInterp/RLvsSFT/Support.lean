import LeanInterp.KLChain.Pinsker
import LeanInterp.Bridges.HomogenizationTilt

/-!
# The KL-regularized RL optimum never leaves the support of the base model

Reinforcement learning from a reward `r` with a KL penalty of weight `β > 0` maximizes

  `J(q) = E_q[r] − β · KL(q ‖ π₀)`

over **laws** `q`, the probability distributions on the finite set `Y` of outputs, where `π₀` is
the pretrained base model. In the code `π₀` is the argument `ref`, and a law is a function
`Y → ℝ` with `IsProbabilityVector`. `RLForLLM.Gibbs` proves that the optimum is the **Gibbs
policy** `π*(y) = π₀(y) exp(r(y) / β) / Z` when `π₀` gives every output positive probability.
Here `Z = ∑_y π₀(y) exp(r(y) / β)` is the normalizing constant, the **partition function**.
The **exponential tilt** of `π₀` by `r` at strength `t` is `π₀(y) exp(t r(y)) / Z`; the Gibbs
policy at KL weight `β` is the tilt at strength `t = 1 / β`, so a small KL penalty means a
strong tilt. A pretrained model usually gives some outputs probability zero, or we want
to reason about such outputs. This file drops the full-support hypothesis.

We write `q ≪ π₀`, in code `AbsCont q π₀`, when `q` is **absolutely continuous** with respect to
`π₀`: `q(y) = 0` wherever `π₀(y) = 0`. The true KL divergence `KL(q ‖ π₀)` is infinite when this
fails. Lean sets `x / 0 = 0` and `log 0 = 0`, so the real-valued `klDiv` gives such outputs a
contribution `0` instead. We therefore encode the objective with values in `WithBot ℝ`, the real
line with one extra element `⊥` below every real number, which stands for `−∞`. A law `q` that is
not absolutely continuous with respect to `π₀` scores `⊥`. Then the Gibbs policy is the unique
maximizer over all laws, and it puts no mass outside the support of `π₀`. RL with a KL penalty
cannot discover an output that the base model never produces.

Conversely, every law with exactly the support of `π₀` is the RL optimum for some reward. So the
laws that KL-regularized RL can reach are exactly the laws with the base model's support.

## Main declarations

* `rlObjective`: the objective `E_q[r] − β KL(q ‖ π₀)` with value `⊥` off absolute continuity.
* `gibbsPolicy_eq_tilt`: the Gibbs policy is the exponential tilt of `Bridges.HomogenizationTilt`.
* `gibbsPolicy_eq_zero_iff`: the Gibbs policy vanishes exactly where `π₀` does.
* `rlObjective_isUniqueMaximizer`: the Gibbs policy is the unique maximizer, with no full
  support hypothesis.
* `rl_reachable_iff`: a law is the RL optimum for some reward exactly when it has the support
  of `π₀`.
* `rlObjective_sanity`: a base model with a zero and a reward that favors the missing output.
-/

namespace LeanInterp.RLvsSFT

open Finset Real LeanInterp LeanInterp.RLForLLM LeanInterp.KLChain LeanInterp.Bridges

variable {Y : Type*} [Fintype Y]

/-! ### The Gibbs policy and its support -/

/-- The Gibbs policy at KL weight `β` is the exponential tilt at strength `1 / β`. -/
theorem gibbsPolicy_eq_tilt (ref r : Y → ℝ) (β : ℝ) : gibbsPolicy ref r β = tilt ref r β⁻¹ := by
  simp only [tilt, inv_inv]

/-- **The Gibbs policy is a probability vector**, for any base law, with or without full
support. The suffix `_of_prob` marks the version of an `RLForLLM` lemma without the full-support
hypothesis. -/
theorem gibbsPolicy_isProbabilityVector_of_prob {ref : Y → ℝ} (href : IsProbabilityVector ref)
    (r : Y → ℝ) (β : ℝ) : IsProbabilityVector (gibbsPolicy ref r β) := by
  rw [gibbsPolicy_eq_tilt]
  exact tilt_isProbabilityVector href r β⁻¹

/-- **The Gibbs policy vanishes exactly where the base law does.** Reweighting by a positive
factor `exp(r / β)` can neither create nor destroy mass. -/
theorem gibbsPolicy_eq_zero_iff {ref : Y → ℝ} (href : IsProbabilityVector ref) (r : Y → ℝ)
    (β : ℝ) (y : Y) : gibbsPolicy ref r β y = 0 ↔ ref y = 0 := by
  rw [gibbsPolicy_eq_tilt]
  refine ⟨fun h => ?_, tilt_eq_zero_of_eq_zero⟩
  by_contra hne
  exact (tilt_pos href r β⁻¹ ((href.1 y).lt_of_ne (Ne.symm hne))).ne' h

/-- The Gibbs policy is absolutely continuous with respect to the base law. -/
theorem gibbsPolicy_absCont {ref : Y → ℝ} (href : IsProbabilityVector ref) (r : Y → ℝ)
    (β : ℝ) : AbsCont (gibbsPolicy ref r β) ref :=
  fun y h => (gibbsPolicy_eq_zero_iff href r β y).2 h

/-! ### Restriction to the support -/

/-- The support of a base law: the outputs it produces with nonzero probability. -/
abbrev Supp (ref : Y → ℝ) : Type _ := {y // ref y ≠ 0}

/-- A function restricted to the support of `ref`. -/
def restrict (ref f : Y → ℝ) : Supp ref → ℝ := fun y => f y

omit [Fintype Y] in
/-- A base law is positive on its own support. -/
theorem restrict_pos {ref : Y → ℝ} (href : ∀ y, 0 ≤ ref y) (y : Supp ref) :
    0 < restrict ref ref y :=
  (href y).lt_of_ne (Ne.symm y.property)

/-- A law absolutely continuous with respect to `ref` stays a probability vector when restricted
to the support of `ref`. -/
theorem restrict_isProbabilityVector {ref q : Y → ℝ} (hq : IsProbabilityVector q)
    (hqr : AbsCont q ref) : IsProbabilityVector (restrict ref q) :=
  ⟨fun y => hq.1 y, (sum_support_eq ref q hqr).trans hq.2⟩

/-- The partition function does not see outputs outside the support. -/
theorem partitionFunction_restrict (ref r : Y → ℝ) (β : ℝ) :
    partitionFunction (restrict ref ref) (restrict ref r) β = partitionFunction ref r β :=
  sum_support_eq ref (fun y => ref y * exp (r y / β)) fun y h => by rw [h, zero_mul]

/-- The Gibbs policy of the restricted base law is the restriction of the Gibbs policy. -/
theorem gibbsPolicy_restrict (ref r : Y → ℝ) (β : ℝ) :
    gibbsPolicy (restrict ref ref) (restrict ref r) β = restrict ref (gibbsPolicy ref r β) := by
  funext y
  simp only [gibbsPolicy, partitionFunction_restrict]
  rfl

/-- For `q ≪ ref`, the objective can be computed on the support of `ref`. -/
theorem klRegularizedObjective_restrict {ref q : Y → ℝ} (hqr : AbsCont q ref) (r : Y → ℝ)
    (β : ℝ) : klRegularizedObjective (restrict ref ref) (restrict ref r) β (restrict ref q) =
      klRegularizedObjective ref r β q := by
  have mean : ∑ y : Supp ref, restrict ref q y * restrict ref r y = ∑ y, q y * r y :=
    sum_support_eq ref (fun y => q y * r y) fun y h => by rw [hqr y h, zero_mul]
  have kl : klDiv (restrict ref q) (restrict ref ref) = klDiv q ref :=
    sum_support_eq ref (fun y => q y * log (q y / ref y)) fun y h => by rw [hqr y h, zero_mul]
  simp only [klRegularizedObjective, mean, kl]

omit [Fintype Y] in
/-- Two laws that vanish off the support of `ref` and agree on it are equal. -/
theorem eq_of_restrict_eq {ref q q' : Y → ℝ} (hq : AbsCont q ref) (hq' : AbsCont q' ref)
    (h : restrict ref q = restrict ref q') : q = q' := by
  funext y
  by_cases hy : ref y = 0
  · rw [hq y hy, hq' y hy]
  · exact congrFun h ⟨y, hy⟩

/-! ### The variational principle without full support -/

variable {ref r : Y → ℝ} {β : ℝ}

/-- **The Gibbs policy attains `β ln Z`**, for any base law. -/
theorem klRegularizedObjective_gibbsPolicy_of_prob (href : IsProbabilityVector ref)
    (hβ : 0 < β) : klRegularizedObjective ref r β (gibbsPolicy ref r β) =
      β * log (partitionFunction ref r β) := by
  have hpos := restrict_pos href.1
  have hrest := restrict_isProbabilityVector href (AbsCont.refl ref)
  rw [← klRegularizedObjective_restrict (gibbsPolicy_absCont href r β), ← gibbsPolicy_restrict,
    klRegularizedObjective_gibbsPolicy hrest hpos hβ, partitionFunction_restrict]

/-- **Every law absolutely continuous with respect to the base scores at most `β ln Z`**, and only
the Gibbs policy ties it. -/
theorem klRegularizedObjective_le_of_absCont (href : IsProbabilityVector ref) (hβ : 0 < β)
    {q : Y → ℝ} (hq : IsProbabilityVector q) (hqr : AbsCont q ref) :
    klRegularizedObjective ref r β q ≤ β * log (partitionFunction ref r β) ∧
    (klRegularizedObjective ref r β q = β * log (partitionFunction ref r β) ↔
      q = gibbsPolicy ref r β) := by
  have hpos := restrict_pos href.1
  have hrest := restrict_isProbabilityVector href (AbsCont.refl ref)
  have hq' := restrict_isProbabilityVector hq hqr
  rw [← klRegularizedObjective_restrict hqr, ← partitionFunction_restrict]
  refine ⟨klRegularizedObjective_le hrest hpos hβ hq', ?_⟩
  rw [klRegularizedObjective_eq_max_iff hrest hpos hβ hq', gibbsPolicy_restrict]
  exact ⟨eq_of_restrict_eq hqr (gibbsPolicy_absCont href r β), fun h => h ▸ rfl⟩

open scoped Classical in
/-- **The KL-regularized RL objective with the true KL divergence.** A law `q` with
`q ≪ π₀` scores `E_q[r] − β KL(q ‖ π₀)`. A law that puts mass where `π₀` puts none has infinite
KL divergence and scores `⊥`, which stands for `−∞`. -/
noncomputable def rlObjective (ref r : Y → ℝ) (β : ℝ) (q : Y → ℝ) : WithBot ℝ :=
  if AbsCont q ref then (klRegularizedObjective ref r β q : WithBot ℝ) else ⊥

/-- **RL with a KL penalty has a unique optimum, the Gibbs policy, and it stays in the base
support.** Let `π₀` be any probability vector on a finite set, `r` any reward and `β > 0`. The
Gibbs policy `π*` is a probability vector, it puts no mass where `π₀` puts none, it maximizes the
objective over all probability vectors, and no other probability vector ties it. -/
theorem rlObjective_isUniqueMaximizer (href : IsProbabilityVector ref) (hβ : 0 < β) :
    IsProbabilityVector (gibbsPolicy ref r β) ∧ AbsCont (gibbsPolicy ref r β) ref ∧
    (∀ q, IsProbabilityVector q → rlObjective ref r β q ≤ rlObjective ref r β (gibbsPolicy ref r β))
      ∧ ∀ q, IsProbabilityVector q →
        (rlObjective ref r β q = rlObjective ref r β (gibbsPolicy ref r β) ↔
          q = gibbsPolicy ref r β) := by
  have hstar := gibbsPolicy_absCont href r β
  have top : rlObjective ref r β (gibbsPolicy ref r β) =
      ((β * log (partitionFunction ref r β) : ℝ) : WithBot ℝ) := by
    simp only [rlObjective, hstar, ↓reduceIte, klRegularizedObjective_gibbsPolicy_of_prob href hβ]
  refine ⟨gibbsPolicy_isProbabilityVector_of_prob href r β, hstar, fun q hq => ?_, fun q hq => ?_⟩
  · rw [top, rlObjective]
    split_ifs with hqr
    · exact WithBot.coe_le_coe.2 (klRegularizedObjective_le_of_absCont href hβ hq hqr).1
    · exact bot_le
  · rw [top, rlObjective]
    split_ifs with hqr
    · rw [WithBot.coe_inj]
      exact (klRegularizedObjective_le_of_absCont href hβ hq hqr).2
    · refine ⟨fun h => absurd h.symm (WithBot.coe_ne_bot), fun h => absurd (h ▸ hstar) hqr⟩

/-- **No optimum puts mass outside the base support.** Any probability vector that maximizes the
RL objective gives probability zero to every output that the base law never produces. -/
theorem rl_optimum_eq_zero (href : IsProbabilityVector ref) (hβ : 0 < β) {q : Y → ℝ}
    (hq : IsProbabilityVector q)
    (hmax : ∀ q', IsProbabilityVector q' → rlObjective ref r β q' ≤ rlObjective ref r β q)
    {y : Y} (hy : ref y = 0) : q y = 0 := by
  obtain ⟨hprob, hstar, hle, hiff⟩ := rlObjective_isUniqueMaximizer (r := r) href hβ
  have heq : q = gibbsPolicy ref r β := (hiff q hq).1 (le_antisymm (hle q hq) (hmax _ hprob))
  rw [heq]
  exact hstar y hy

/-! ### Which laws can RL reach? -/

/-- **RL reaches exactly the laws with the base support.** Let `π₀` and `q` be probability vectors
and `β > 0`. Some reward `r` makes `q` the Gibbs policy `π₀ exp(r / β) / Z` exactly when `q` and
`π₀` vanish at the same outputs. The reward `r = β ln (q / π₀)` works. -/
theorem rl_reachable_iff (href : IsProbabilityVector ref) {q : Y → ℝ}
    (hq : IsProbabilityVector q) (hβ : 0 < β) :
    (∃ r, gibbsPolicy ref r β = q) ↔ ∀ y, ref y = 0 ↔ q y = 0 := by
  constructor
  · rintro ⟨r, rfl⟩ y
    exact (gibbsPolicy_eq_zero_iff href r β y).symm
  · intro hsupp
    refine ⟨fun y => β * log (q y / ref y), ?_⟩
    have term : ∀ y, ref y * exp (β * log (q y / ref y) / β) = q y := fun y => by
      by_cases hy : ref y = 0
      · rw [hy, zero_mul, (hsupp y).1 hy]
      · have hr : 0 < ref y := (href.1 y).lt_of_ne (Ne.symm hy)
        have hqy : 0 < q y := (hq.1 y).lt_of_ne (Ne.symm fun h => hy ((hsupp y).2 h))
        rw [mul_div_cancel_left₀ _ hβ.ne', exp_log (div_pos hqy hr)]
        field_simp
    have hZ : partitionFunction ref (fun y => β * log (q y / ref y)) β = 1 := by
      simp only [partitionFunction, term, hq.2]
    funext y
    rw [gibbsPolicy, hZ, div_one, term]

/-! ### Sanity check -/

/-- The base law `(1/2, 1/2, 0)` on three outputs. It never produces output `2`. -/
noncomputable def halfHalfZero : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]

/-- `halfHalfZero` is a probability vector. -/
theorem halfHalfZero_isProbabilityVector : IsProbabilityVector halfHalfZero :=
  ⟨fun y => by fin_cases y <;> norm_num [halfHalfZero], by
    simp only [halfHalfZero, Fin.sum_univ_three]; norm_num⟩

/-- **Sanity check: the optimum changes but still gives output 2 probability zero.** The base
law `(1/2, 1/2, 0)` lacks full support. The reward `(0, 1, 100)` favors the missing output most.
At `β = 1` the optimum differs from the base, and it still gives output `2` probability zero.
The law `(1/4, 3/4, 0)` is reachable; the law `(1/4, 1/4, 1/2)` is not. -/
theorem rlObjective_sanity :
    ¬ (∀ y, 0 < halfHalfZero y) ∧
    gibbsPolicy halfHalfZero ![0, 1, 100] 1 ≠ halfHalfZero ∧
    gibbsPolicy halfHalfZero ![0, 1, 100] 1 2 = 0 ∧
    (∃ r, gibbsPolicy halfHalfZero r 1 = ![1 / 4, 3 / 4, 0]) ∧
    ¬ ∃ r, gibbsPolicy halfHalfZero r 1 = ![1 / 4, 1 / 4, 1 / 2] := by
  have href := halfHalfZero_isProbabilityVector
  have hq1 : IsProbabilityVector (![1 / 4, 3 / 4, 0] : Fin 3 → ℝ) :=
    ⟨fun y => by fin_cases y <;> norm_num, by simp only [Fin.sum_univ_three]; norm_num⟩
  have hq2 : IsProbabilityVector (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) :=
    ⟨fun y => by fin_cases y <;> norm_num, by simp only [Fin.sum_univ_three]; norm_num⟩
  refine ⟨fun h => by simpa [halfHalfZero] using h 2, fun h => ?_, ?_, ?_, ?_⟩
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [gibbsPolicy, partitionFunction, halfHalfZero, Fin.sum_univ_three] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, div_one, exp_zero, zero_mul, add_zero] at h0 h1
    have e : (1 : ℝ) + 1 < exp 1 := Real.add_one_lt_exp one_ne_zero
    have hZ : 0 < 1 / 2 * 1 + 1 / 2 * exp 1 := by positivity
    field_simp at h0
    linarith
  · exact (gibbsPolicy_eq_zero_iff href _ 1 2).2 (by simp [halfHalfZero])
  · refine (rl_reachable_iff href hq1 one_pos).2 fun y => ?_
    fin_cases y <;> norm_num [halfHalfZero]
  · rw [rl_reachable_iff href hq2 one_pos]
    intro h
    have := (h 2).1 (by simp [halfHalfZero])
    norm_num at this

end LeanInterp.RLvsSFT
