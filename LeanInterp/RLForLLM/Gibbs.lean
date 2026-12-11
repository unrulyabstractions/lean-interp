import LeanInterp.Common.Information

/-!
# The Gibbs variational principle (KL-regularized reward maximization)

RLHF fine-tunes a language model `π` to earn a high reward `r` while staying close to a
reference model `π_ref`. The standard objective trades the two off with a strength `β > 0`:

  `J(π) = E_{y ∼ π}[r(y)] - β · KL(π ‖ π_ref)`.

We work with a finite set `Y` of responses. The **Gibbs policy** reweights the reference by
the exponentiated reward,

  `π*(y) = π_ref(y) · exp(r(y) / β) / Z`,   `Z = ∑_y π_ref(y) · exp(r(y) / β)`.

The central fact is an exact identity, valid for every distribution `π`:

  `J(π) = β · ln Z - β · KL(π ‖ π*)`.

Gibbs' inequality for KL then shows that `π*` is the unique maximizer and the maximum is
`β · ln Z`. This is the optimum that RLHF and DPO (`RLForLLM.DPO`) aim at. It is a textbook
fact, here proved in Lean on top of the shared `klDiv` of `Common.Information`. We checked
Mathlib: it has the measure-theoretic `InformationTheory.klDiv` and Gibbs' inequality for it
(`klFun`), but no Gibbs variational principle, so the identity is proved here.

Main declarations:

* `partitionFunction`, `gibbsPolicy`, `klRegularizedObjective`.
* `gibbsPolicy_isProbabilityVector`: the Gibbs policy is a distribution.
* `klRegularizedObjective_eq`: the identity `J(π) = β ln Z - β KL(π ‖ π*)`.
* `klRegularizedObjective_le`, `klRegularizedObjective_gibbsPolicy`: the maximum is `β ln Z`
  and `π*` attains it.
* `klRegularizedObjective_eq_max_iff`: **uniqueness** of the maximizer.
* `gibbs_sanity`: a two-response example with nonzero reward.
-/

noncomputable section

namespace LeanInterp

open Finset
open Real (exp log exp_pos log_div log_exp log_mul)

namespace RLForLLM

variable {Y : Type*} [Fintype Y]

/-- **The partition function** `Z = ∑_y π_ref(y) exp(r(y) / β)`. It is the normalizer of the
Gibbs policy. -/
def partitionFunction (ref r : Y → ℝ) (β : ℝ) : ℝ := ∑ y, ref y * exp (r y / β)

/-- **The Gibbs policy** `π*(y) = π_ref(y) exp(r(y) / β) / Z`: the reference model with each
response reweighted by the exponential of its reward. -/
def gibbsPolicy (ref r : Y → ℝ) (β : ℝ) (y : Y) : ℝ :=
  ref y * exp (r y / β) / partitionFunction ref r β

/-- **The KL-regularized objective** `J(π) = E_{y ∼ π}[r(y)] - β · KL(π ‖ π_ref)`. -/
def klRegularizedObjective (ref r : Y → ℝ) (β : ℝ) (π : Y → ℝ) : ℝ :=
  ∑ y, π y * r y - β * klDiv π ref

variable {ref : Y → ℝ}

/-- The partition function is positive when the reference model is a distribution with full
support. -/
theorem partitionFunction_pos (r : Y → ℝ) (β : ℝ) (href : IsProbabilityVector ref)
    (hpos : ∀ y, 0 < ref y) :
    0 < partitionFunction ref r β := by
  have := href.nonempty
  exact sum_pos (fun y _ => mul_pos (hpos y) (exp_pos _)) univ_nonempty

/-- Each Gibbs weight is positive. -/
theorem gibbsPolicy_pos (r : Y → ℝ) (β : ℝ) (href : IsProbabilityVector ref)
    (hpos : ∀ y, 0 < ref y) (y : Y) :
    0 < gibbsPolicy ref r β y :=
  div_pos (mul_pos (hpos y) (exp_pos _)) (partitionFunction_pos r β href hpos)

/-- **The Gibbs policy is a probability distribution.** -/
theorem gibbsPolicy_isProbabilityVector (r : Y → ℝ) (β : ℝ) (href : IsProbabilityVector ref)
    (hpos : ∀ y, 0 < ref y) : IsProbabilityVector (gibbsPolicy ref r β) := by
  refine ⟨fun y => (gibbsPolicy_pos r β href hpos y).le, ?_⟩
  unfold gibbsPolicy
  rw [← sum_div]
  exact div_self (partitionFunction_pos r β href hpos).ne'

/-- The log-ratio of the Gibbs policy to the reference is the scaled reward minus `ln Z`:
`ln (π*(y) / π_ref(y)) = r(y) / β - ln Z`. -/
theorem log_gibbsPolicy_div_ref (r : Y → ℝ) (β : ℝ) (href : IsProbabilityVector ref)
    (hpos : ∀ y, 0 < ref y) (y : Y) :
    log (gibbsPolicy ref r β y / ref y) = r y / β - log (partitionFunction ref r β) := by
  have hZ := partitionFunction_pos r β href hpos
  have : gibbsPolicy ref r β y / ref y = exp (r y / β) / partitionFunction ref r β := by
    unfold gibbsPolicy
    field_simp [(hpos y).ne']
  rw [this, log_div (exp_pos _).ne' hZ.ne', log_exp]

variable {r : Y → ℝ} {β : ℝ}

/-- `x ln (x / y) = x ln (x / z) + x ln (z / y)` for `x ≥ 0` and `y, z > 0`. -/
theorem mul_log_div_chain {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 < z) :
    x * log (x / y) = x * log (x / z) + x * log (z / y) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  rw [← mul_add, ← log_mul (div_pos hx hz).ne' (div_pos hz hy).ne']
  congr 2
  field_simp

/-- **The key identity.** For every probability vector `π`,
`J(π) = β ln Z - β · KL(π ‖ π*)`.
The objective is the best possible value `β ln Z` minus a KL penalty for missing `π*`. -/
theorem klRegularizedObjective_eq (href : IsProbabilityVector ref) (hpos : ∀ y, 0 < ref y)
    (hβ : 0 < β) {π : Y → ℝ} (hπ : IsProbabilityVector π) :
    klRegularizedObjective ref r β π
      = β * log (partitionFunction ref r β) - β * klDiv π (gibbsPolicy ref r β) := by
  have split : klDiv π ref = klDiv π (gibbsPolicy ref r β)
      + (∑ y, π y * r y / β - log (partitionFunction ref r β)) := by
    have term : ∀ y, π y * log (π y / ref y)
        = π y * log (π y / gibbsPolicy ref r β y)
          + (π y * r y / β - π y * log (partitionFunction ref r β)) := fun y => by
      rw [mul_log_div_chain (hπ.1 y) (hpos y) (gibbsPolicy_pos r β href hpos y),
        log_gibbsPolicy_div_ref r β href hpos y]
      ring
    unfold klDiv
    rw [sum_congr rfl fun y _ => term y, sum_add_distrib, sum_sub_distrib, ← sum_mul, hπ.2,
      one_mul, ← sum_div]
  unfold klRegularizedObjective
  rw [split, ← sum_div]
  field_simp
  ring

/-- **The maximum is `β ln Z`.** Every distribution scores at most `β ln Z`. -/
theorem klRegularizedObjective_le (href : IsProbabilityVector ref) (hpos : ∀ y, 0 < ref y)
    (hβ : 0 < β) {π : Y → ℝ} (hπ : IsProbabilityVector π) :
    klRegularizedObjective ref r β π ≤ β * log (partitionFunction ref r β) := by
  have gibbs := klDiv_nonneg hπ.1 (gibbsPolicy_pos r β href hpos)
    (hπ.2.trans (gibbsPolicy_isProbabilityVector r β href hpos).2.symm)
  rw [klRegularizedObjective_eq href hpos hβ hπ]
  nlinarith

/-- **The Gibbs policy attains the maximum** `β ln Z`. -/
theorem klRegularizedObjective_gibbsPolicy (href : IsProbabilityVector ref)
    (hpos : ∀ y, 0 < ref y) (hβ : 0 < β) :
    klRegularizedObjective ref r β (gibbsPolicy ref r β)
      = β * log (partitionFunction ref r β) := by
  rw [klRegularizedObjective_eq href hpos hβ (gibbsPolicy_isProbabilityVector r β href hpos),
    klDiv_self, mul_zero, sub_zero]

/-- **Uniqueness.** A distribution `π` reaches the maximum `β ln Z` exactly when `π = π*`. -/
theorem klRegularizedObjective_eq_max_iff (href : IsProbabilityVector ref)
    (hpos : ∀ y, 0 < ref y) (hβ : 0 < β) {π : Y → ℝ} (hπ : IsProbabilityVector π) :
    klRegularizedObjective ref r β π = β * log (partitionFunction ref r β)
      ↔ π = gibbsPolicy ref r β := by
  refine ⟨fun h => ?_, fun h => h ▸ klRegularizedObjective_gibbsPolicy href hpos hβ⟩
  rw [klRegularizedObjective_eq href hpos hβ hπ] at h
  have zero : klDiv π (gibbsPolicy ref r β) = 0 := by
    have : β * klDiv π (gibbsPolicy ref r β) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hβ.ne'
  exact (klDiv_eq_zero_iff hπ.1 (gibbsPolicy_pos r β href hpos)
    (hπ.2.trans (gibbsPolicy_isProbabilityVector r β href hpos).2.symm)).1 zero

/-- **The Gibbs variational principle**, as one statement: `π*` is a distribution, it scores
`β ln Z`, every distribution scores at most that, and only `π*` ties it. -/
theorem gibbs_variational_principle (href : IsProbabilityVector ref) (hpos : ∀ y, 0 < ref y)
    (hβ : 0 < β) :
    IsProbabilityVector (gibbsPolicy ref r β) ∧
    klRegularizedObjective ref r β (gibbsPolicy ref r β)
      = β * log (partitionFunction ref r β) ∧
    (∀ π, IsProbabilityVector π →
      klRegularizedObjective ref r β π ≤ β * log (partitionFunction ref r β)) ∧
    (∀ π, IsProbabilityVector π →
      klRegularizedObjective ref r β π = β * log (partitionFunction ref r β)
        → π = gibbsPolicy ref r β) :=
  ⟨gibbsPolicy_isProbabilityVector r β href hpos, klRegularizedObjective_gibbsPolicy href hpos hβ,
    fun _ hπ => klRegularizedObjective_le href hpos hβ hπ,
    fun _ hπ h => (klRegularizedObjective_eq_max_iff href hpos hβ hπ).1 h⟩

/-! ### Sanity instance -/

/-- **Sanity check.** Two responses, uniform reference, reward `(0, 1)`, `β = 1`. The
hypotheses hold, and the Gibbs policy is not the reference: it puts more weight on the
rewarded response. -/
theorem gibbs_sanity :
    ∃ (ref r : Fin 2 → ℝ), IsProbabilityVector ref ∧ (∀ y, 0 < ref y) ∧
      gibbsPolicy ref r 1 ≠ ref ∧
      klRegularizedObjective ref r 1 (gibbsPolicy ref r 1) = log (partitionFunction ref r 1) := by
  have href : IsProbabilityVector (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
    ⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
  have hpos : ∀ y, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) y := fun a => by
    fin_cases a <;> norm_num
  refine ⟨![1 / 2, 1 / 2], ![0, 1], href, hpos, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have hZ : partitionFunction (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![0, 1] 1 = (1 + exp 1) / 2 := by
      simp [partitionFunction, Fin.sum_univ_two]
      ring
    simp only [gibbsPolicy, hZ] at h0 h1
    simp at h0 h1
    have e : (1 : ℝ) + 1 < exp 1 := Real.add_one_lt_exp one_ne_zero
    field_simp at h0
    linarith
  · simpa using klRegularizedObjective_gibbsPolicy (r := ![0, 1]) (β := 1) href hpos

end RLForLLM

end LeanInterp
