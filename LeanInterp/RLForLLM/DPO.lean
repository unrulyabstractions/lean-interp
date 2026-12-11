import LeanInterp.RLForLLM.Gibbs
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Direct Preference Optimization (DPO)

DPO (Rafailov et al.) trains a language model from pairwise preferences without fitting a reward
model. It rests on three facts, each proved here for a finite set `Y` of responses.

1. **Reparameterization.** The Gibbs policy `π*` of `RLForLLM.Gibbs` determines the reward
   up to a constant: `r(y) = β ln (π*(y) / π_ref(y)) + β ln Z`.
2. **Z cancels.** Under the **Bradley-Terry** model, the chance that `y₁` beats `y₂` is
   `σ(r(y₁) - r(y₂))`, with `σ` the logistic function. The constant `β ln Z` drops out of the
   difference, so this chance is `σ(β (ln π*(y₁)/π_ref(y₁) - ln π*(y₂)/π_ref(y₂)))`. It depends
   on the policy only.
3. **The DPO loss is minimized by `π*`.** For a policy `π` the DPO loss on a pair is the
   cross-entropy between the Bradley-Terry label and `σ(margin of π)`. Cross-entropy is minimized
   when the prediction matches the label, which `π*` achieves. We prove this for a pair
   distribution `ρ` and for positive policies (the loss takes logarithms of `π`). When `ρ` gives
   positive weight to every pair of distinct responses, `π*` is the only minimizer.

Main declarations:

* `dpoMargin`: `β (ln π(y₁)/π_ref(y₁) - ln π(y₂)/π_ref(y₂))`.
* `reward_eq_implicitReward`: reparameterization.
* `bradleyTerry_gibbs`: preference probabilities of `π*` are `σ(margin)`.
* `logisticCrossEntropy_ge`: the cross-entropy of a sigmoid is minimized at its own logit.
* `dpoLoss`, `dpoLoss_gibbsPolicy_le`: `π*` minimizes the DPO loss.
* `dpoLoss_eq_min_iff`: with full-support `ρ`, only `π*` does.
* `dpo_sanity`: a two-response example.
-/

noncomputable section

namespace LeanInterp

open Finset
open Real (exp log sigmoid)

namespace RLForLLM

variable {Y : Type*} [Fintype Y]

/-- **The DPO margin** `β (ln π(y₁)/π_ref(y₁) - ln π(y₂)/π_ref(y₂))`: how much more the policy
`π` favors `y₁` over `y₂` than the reference model does, scaled by `β`. -/
def dpoMargin (ref : Y → ℝ) (β : ℝ) (π : Y → ℝ) (y₁ y₂ : Y) : ℝ :=
  β * (log (π y₁ / ref y₁) - log (π y₂ / ref y₂))

/-- **The Bradley-Terry preference probability** `P(y₁ ≻ y₂) = σ(r(y₁) - r(y₂))`: the
chance that a rater prefers `y₁` to `y₂` when the reward is `r`. -/
def bradleyTerry (r : Y → ℝ) (y₁ y₂ : Y) : ℝ := sigmoid (r y₁ - r y₂)

section Reparameterization

variable {ref r : Y → ℝ} {β : ℝ}

/-- **Reparameterization.** The reward is recovered from the Gibbs policy:
`r(y) = β ln (π*(y) / π_ref(y)) + β ln Z`. -/
theorem reward_eq_implicitReward (href : IsProbabilityVector ref) (hpos : ∀ y, 0 < ref y)
    (hβ : β ≠ 0) (y : Y) :
    r y = β * log (gibbsPolicy ref r β y / ref y) + β * log (partitionFunction ref r β) := by
  rw [log_gibbsPolicy_div_ref r β href hpos y]
  field_simp
  ring

/-- **The partition function cancels.** The Bradley-Terry probability under the reward `r` equals
the sigmoid of the DPO margin of the Gibbs policy `π*`. -/
theorem bradleyTerry_gibbs (href : IsProbabilityVector ref) (hpos : ∀ y, 0 < ref y)
    (hβ : β ≠ 0) (y₁ y₂ : Y) :
    bradleyTerry r y₁ y₂ = sigmoid (dpoMargin ref β (gibbsPolicy ref r β) y₁ y₂) := by
  unfold bradleyTerry dpoMargin
  congr 1
  rw [reward_eq_implicitReward href hpos hβ y₁ (r := r), reward_eq_implicitReward href hpos hβ y₂
    (r := r)]
  ring

end Reparameterization

/-! ### Cross-entropy of a logistic prediction -/

/-- **Logistic cross-entropy** `-(p ln σ(x) + (1 - p) ln σ(-x))`: the loss of predicting
`σ(x)` for an event of true probability `p`. -/
def logisticCrossEntropy (p x : ℝ) : ℝ := -(p * log (sigmoid x) + (1 - p) * log (sigmoid (-x)))

/-- Cross-entropy as a KL gap: `CE(σ x₀, x) - CE(σ x₀, x₀) = KL(σ x₀ ‖ σ x)` between the two
Bernoulli distributions. -/
theorem logisticCrossEntropy_sub (x₀ x : ℝ) :
    logisticCrossEntropy (sigmoid x₀) x - logisticCrossEntropy (sigmoid x₀) x₀
      = klDiv ![sigmoid x₀, 1 - sigmoid x₀] ![sigmoid x, 1 - sigmoid x] := by
  have hp := Real.sigmoid_pos x₀
  have hp1 := Real.sigmoid_lt_one x₀
  have hq := Real.sigmoid_pos x
  have hq1 := Real.sigmoid_lt_one x
  have hp' : 0 < 1 - sigmoid x₀ := by linarith
  have hq' : 0 < 1 - sigmoid x := by linarith
  simp only [logisticCrossEntropy, klDiv, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.sigmoid_neg, Real.log_div hp.ne' hq.ne',
    Real.log_div hp'.ne' hq'.ne']
  ring

/-- The two Bernoulli vectors `(σ x, 1 - σ x)` are probability vectors. -/
theorem isProbabilityVector_bernoulli (x : ℝ) :
    IsProbabilityVector ![sigmoid x, 1 - sigmoid x] :=
  ⟨fun a => by
    fin_cases a
    · exact (Real.sigmoid_pos x).le
    · exact sub_nonneg.2 (Real.sigmoid_le_one x), by simp [Fin.sum_univ_two]⟩

/-- **Matching the label minimizes cross-entropy.** The logistic cross-entropy against the label
`σ(x₀)` is smallest at `x = x₀`. -/
theorem logisticCrossEntropy_ge (x₀ x : ℝ) :
    logisticCrossEntropy (sigmoid x₀) x₀ ≤ logisticCrossEntropy (sigmoid x₀) x := by
  have gap := logisticCrossEntropy_sub x₀ x
  have nonneg := klDiv_nonneg (isProbabilityVector_bernoulli x₀).1
    (fun a => by
      fin_cases a
      · exact Real.sigmoid_pos x
      · exact sub_pos.2 (Real.sigmoid_lt_one x))
    ((isProbabilityVector_bernoulli x₀).2.trans (isProbabilityVector_bernoulli x).2.symm)
  linarith

/-- **Only the label minimizes cross-entropy.** Equality holds only at `x = x₀`. -/
theorem logisticCrossEntropy_eq_iff (x₀ x : ℝ) :
    logisticCrossEntropy (sigmoid x₀) x = logisticCrossEntropy (sigmoid x₀) x₀ ↔ x = x₀ := by
  have gap := logisticCrossEntropy_sub x₀ x
  have hq : ∀ a, 0 < (![sigmoid x, 1 - sigmoid x] : Fin 2 → ℝ) a := fun a => by
    fin_cases a
    · exact Real.sigmoid_pos x
    · exact sub_pos.2 (Real.sigmoid_lt_one x)
  have zero_iff := klDiv_eq_zero_iff (isProbabilityVector_bernoulli x₀).1 hq
    ((isProbabilityVector_bernoulli x₀).2.trans (isProbabilityVector_bernoulli x).2.symm)
  have vec_iff : (![sigmoid x₀, 1 - sigmoid x₀] : Fin 2 → ℝ) = ![sigmoid x, 1 - sigmoid x]
      ↔ x = x₀ := by
    constructor
    · intro h
      exact (Real.sigmoid_inj.1 (by simpa using congrFun h 0)).symm
    · rintro rfl
      rfl
  rw [← vec_iff, ← zero_iff]
  constructor <;> intro h <;> linarith

/-! ### The DPO loss -/

/-- **The DPO loss** of a policy `π`, in expectation over pairs `(y₁, y₂)` drawn from `ρ` and
labeled by the Bradley-Terry model with reward `r`. For a pair, the loss is the logistic
cross-entropy of the label `P(y₁ ≻ y₂)` against `σ(margin of π)`. It uses `ln π`, so it
is meant for policies with `π > 0`. -/
def dpoLoss (ref r : Y → ℝ) (β : ℝ) (ρ : Y → Y → ℝ) (π : Y → ℝ) : ℝ :=
  ∑ y₁, ∑ y₂, ρ y₁ y₂ *
    logisticCrossEntropy (bradleyTerry r y₁ y₂) (dpoMargin ref β π y₁ y₂)

variable {ref r : Y → ℝ} {β : ℝ} {ρ : Y → Y → ℝ}

/-- The loss of one pair is bounded below by the loss of `π*` on that pair. -/
theorem pairLoss_gibbsPolicy_le (href : IsProbabilityVector ref) (hpos : ∀ y, 0 < ref y)
    (hβ : β ≠ 0) (π : Y → ℝ) (y₁ y₂ : Y) :
    logisticCrossEntropy (bradleyTerry r y₁ y₂)
        (dpoMargin ref β (gibbsPolicy ref r β) y₁ y₂)
      ≤ logisticCrossEntropy (bradleyTerry r y₁ y₂) (dpoMargin ref β π y₁ y₂) := by
  rw [bradleyTerry_gibbs href hpos hβ]
  exact logisticCrossEntropy_ge _ _

/-- **`π*` minimizes the DPO loss.** For every pair distribution `ρ ≥ 0` and every policy
`π`, the Gibbs policy has loss at most that of `π`. -/
theorem dpoLoss_gibbsPolicy_le (href : IsProbabilityVector ref) (hpos : ∀ y, 0 < ref y)
    (hβ : β ≠ 0) (hρ : ∀ y₁ y₂, 0 ≤ ρ y₁ y₂) (π : Y → ℝ) :
    dpoLoss ref r β ρ (gibbsPolicy ref r β) ≤ dpoLoss ref r β ρ π :=
  sum_le_sum fun y₁ _ => sum_le_sum fun y₂ _ =>
    mul_le_mul_of_nonneg_left (pairLoss_gibbsPolicy_le href hpos hβ π y₁ y₂) (hρ y₁ y₂)

/-- The Gibbs policy has margin `r(y₁) - r(y₂)` on every pair: this is the reparameterization
in margin form. -/
theorem dpoMargin_gibbsPolicy (href : IsProbabilityVector ref) (hpos : ∀ y, 0 < ref y)
    (hβ : β ≠ 0) (y₁ y₂ : Y) :
    dpoMargin ref β (gibbsPolicy ref r β) y₁ y₂ = r y₁ - r y₂ := by
  unfold dpoMargin
  rw [log_gibbsPolicy_div_ref r β href hpos y₁, log_gibbsPolicy_div_ref r β href hpos y₂]
  field_simp
  ring

/-- **Matching all margins forces `π = π*`.** A positive distribution `π` whose margin is
`r(y₁) - r(y₂)` on every pair of distinct responses is the Gibbs policy. The quantity
`ln π(y)/π_ref(y) - r(y)/β` is then the same for all `y`, so `π` is the reweighted reference
up to a constant, and normalization fixes the constant. -/
theorem eq_gibbsPolicy_of_margins (href : IsProbabilityVector ref) (hpos : ∀ y, 0 < ref y)
    (hβ : 0 < β) {π : Y → ℝ} (hπ : IsProbabilityVector π) (hπpos : ∀ y, 0 < π y)
    (h : ∀ y₁ y₂, y₁ ≠ y₂ → dpoMargin ref β π y₁ y₂ = r y₁ - r y₂) :
    π = gibbsPolicy ref r β := by
  have hne := href.nonempty
  obtain ⟨y₀⟩ := hne
  let shift : Y → ℝ := fun y => log (π y / ref y) - r y / β
  have shift_const : ∀ y, shift y = shift y₀ := fun y => by
    rcases eq_or_ne y y₀ with rfl | hy
    · rfl
    · have := h y y₀ hy
      unfold dpoMargin at this
      simp only [shift]
      field_simp
      linarith
  have form : ∀ y, π y = exp (shift y₀) * (ref y * exp (r y / β)) := fun y => by
    have : π y / ref y = exp (shift y) * exp (r y / β) := by
      rw [← Real.exp_add]
      simp only [shift, sub_add_cancel]
      exact (Real.exp_log (div_pos (hπpos y) (hpos y))).symm
    rw [shift_const y] at this
    field_simp [(hpos y).ne'] at this
    linarith
  have total : exp (shift y₀) * partitionFunction ref r β = 1 := by
    have := hπ.2
    simp only [form] at this
    rw [← mul_sum] at this
    exact this
  have hZ := partitionFunction_pos r β href hpos
  have scale : exp (shift y₀) = (partitionFunction ref r β)⁻¹ := eq_inv_of_mul_eq_one_left total
  funext y
  rw [form y, scale]
  unfold gibbsPolicy
  ring

/-- **Only `π*` minimizes the DPO loss.** If `ρ` charges every pair of distinct responses, a
positive policy `π` with the same loss as `π*` is `π*`. -/
theorem dpoLoss_eq_min_iff (href : IsProbabilityVector ref) (hpos : ∀ y, 0 < ref y)
    (hβ : 0 < β) (hρ : ∀ y₁ y₂, 0 ≤ ρ y₁ y₂) (hρfull : ∀ y₁ y₂, y₁ ≠ y₂ → 0 < ρ y₁ y₂)
    {π : Y → ℝ} (hπ : IsProbabilityVector π) (hπpos : ∀ y, 0 < π y) :
    dpoLoss ref r β ρ π = dpoLoss ref r β ρ (gibbsPolicy ref r β) ↔ π = gibbsPolicy ref r β := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  refine eq_gibbsPolicy_of_margins href hpos hβ hπ hπpos fun y₁ y₂ hy => ?_
  have term_nonneg : ∀ a b, 0 ≤ ρ a b *
      (logisticCrossEntropy (bradleyTerry r a b) (dpoMargin ref β π a b)
        - logisticCrossEntropy (bradleyTerry r a b)
          (dpoMargin ref β (gibbsPolicy ref r β) a b)) := fun a b =>
    mul_nonneg (hρ a b) (sub_nonneg.2 (pairLoss_gibbsPolicy_le href hpos hβ.ne' π a b))
  have total_zero : ∑ a, ∑ b, ρ a b *
      (logisticCrossEntropy (bradleyTerry r a b) (dpoMargin ref β π a b)
        - logisticCrossEntropy (bradleyTerry r a b)
          (dpoMargin ref β (gibbsPolicy ref r β) a b)) = 0 := by
    simp only [mul_sub, sum_sub_distrib]
    unfold dpoLoss at h
    rw [h, sub_self]
  have rows := (sum_eq_zero_iff_of_nonneg fun a _ =>
    sum_nonneg fun b _ => term_nonneg a b).1 total_zero y₁ (mem_univ y₁)
  have cell := (sum_eq_zero_iff_of_nonneg fun b _ => term_nonneg y₁ b).1 rows y₂ (mem_univ y₂)
  have diff_zero := (mul_eq_zero.1 cell).resolve_left (hρfull y₁ y₂ hy).ne'
  rw [bradleyTerry_gibbs href hpos hβ.ne' (r := r) y₁ y₂] at diff_zero
  have same := (logisticCrossEntropy_eq_iff _ _).1 (sub_eq_zero.1 diff_zero)
  rw [same]
  exact dpoMargin_gibbsPolicy href hpos hβ.ne' y₁ y₂

/-- **Sanity check.** Take the two-response example of `gibbs_sanity` and put weight `1` on every
pair. All hypotheses hold, and the Gibbs policy has strictly smaller DPO loss than the reference
model, which is a different positive distribution. -/
theorem dpo_sanity :
    ∃ (ref r : Fin 2 → ℝ), IsProbabilityVector ref ∧ (∀ y, 0 < ref y) ∧
      dpoLoss ref r 1 (fun _ _ => 1) (gibbsPolicy ref r 1)
        < dpoLoss ref r 1 (fun _ _ => 1) ref := by
  obtain ⟨ref, r, href, hpos, hne, -⟩ := gibbs_sanity
  refine ⟨ref, r, href, hpos, lt_of_le_of_ne
    (dpoLoss_gibbsPolicy_le href hpos one_ne_zero (fun _ _ => zero_le_one) ref) fun h => hne ?_⟩
  exact ((dpoLoss_eq_min_iff href hpos one_pos (fun _ _ => zero_le_one)
    (fun _ _ _ => one_pos) href hpos).1 h.symm).symm

end RLForLLM

end LeanInterp
