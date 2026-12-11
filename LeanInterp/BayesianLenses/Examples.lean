import LeanInterp.BayesianLenses.Lens
import LeanInterp.BayesianLenses.Games

/-!
# Examples for Bayesian inversion

Sanity checks for `Inversion`, `Composition` and `Lens`. The theorems there have hypotheses (a
channel, a prior, inversions). These examples show the hypotheses hold in a case that is not
trivial: a noisy channel with a prior of full support, whose posterior is neither the prior nor
the forward channel read backwards.

## Main declarations

* `BayesianLenses.noisy`: a channel on `Bool` that keeps the input with probability `3/4`.
* `BayesianLenses.noisy_posterior`: the posterior of a fair prior given `true` is `3/4` on `true`.
* `BayesianLenses.noisy_posterior_ne_prior`: the posterior differs from the prior.
* `BayesianLenses.noisy_exact_loss`, `BayesianLenses.ignoreObservation_loss_pos`: the loss of
  the statistical game is zero at the exact inversion and positive at a wrong one.
* `BayesianLenses.noisy_comp_two_step`: Theorem 5.2 for `noisy ≫ noisy` with the fair prior,
  where every observation has positive probability, so the two sides agree everywhere.
-/

namespace LeanInterp

open CategoryTheory

open scoped ENNReal

namespace BayesianLenses

noncomputable section

/-- The arithmetic fact `3/4 + 1/4 = 1` in `[0, ∞]`. -/
theorem three_quarters_add_quarter : (3 / 4 : ℝ≥0∞) + 4⁻¹ = 1 := by
  have h4 : (4 : ℝ≥0∞) * 4⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by simp)
  have h3 : (3 / 4 : ℝ≥0∞) = 3 * 4⁻¹ := div_eq_mul_inv _ _
  have h : (4 : ℝ≥0∞) = 3 + 1 := by norm_num
  rw [h3]
  calc (3 : ℝ≥0∞) * 4⁻¹ + 4⁻¹ = (3 + 1) * 4⁻¹ := by rw [add_mul, one_mul]
    _ = 4 * 4⁻¹ := by rw [← h]
    _ = 1 := h4

/-- A **noisy channel** on `Bool`: it returns its input with probability `3/4` and flips it with
probability `1/4`. -/
def noisy : boolObj ⟶ boolObj := fun x =>
  PMF.ofFintype (fun y => if x = y then 3 / 4 else 4⁻¹) (by
    cases x <;> simp [three_quarters_add_quarter, add_comm])

/-- The probabilities of the noisy channel. -/
@[simp] theorem noisy_apply (x y : boolObj) : noisy x y = if x = y then 3 / 4 else 4⁻¹ := rfl

/-- Every output of the noisy channel has positive probability. -/
theorem noisy_ne_zero (x y : boolObj) : noisy x y ≠ 0 := by
  rw [noisy_apply]
  split_ifs <;> simp

/-- The **fair prior** on `Bool`: each value has probability one half. -/
def fairPrior : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by simp [ENNReal.mul_inv_cancel])

/-- A fair prior gives each value probability one half. -/
theorem fairPrior_apply (b : Bool) : fairPrior b = 2⁻¹ := rfl

/-- Under the fair prior, the noisy channel returns `true` with probability one half. -/
theorem fairPrior_bind_noisy (y : Bool) : (fairPrior.bind noisy) y = 2⁻¹ := by
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  cases y
  · rw [fairPrior_apply, fairPrior_apply, noisy_apply, noisy_apply]
    simp only [Bool.true_eq_false, ↓reduceIte]
    rw [← mul_add, add_comm, three_quarters_add_quarter, mul_one]
  · rw [fairPrior_apply, fairPrior_apply, noisy_apply, noisy_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← mul_add, three_quarters_add_quarter, mul_one]

/-- **The posterior is informative.** After seeing `true` from the noisy channel, a fair prior
becomes a belief of `3/4` on `true`. -/
theorem noisy_posterior : bayesUpdate noisy fairPrior true true = 3 / 4 := by
  have h := isInversion_bayesInverse noisy fairPrior true true
  rw [fairPrior_apply, noisy_apply, fairPrior_bind_noisy] at h
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
  have h3 : (2⁻¹ : ℝ≥0∞) ≠ ∞ := by simp
  simp only [↓reduceIte] at h
  exact ((ENNReal.mul_right_inj h2 h3).1 h).symm

/-- The posterior differs from the prior, so the observation moved the belief. -/
theorem noisy_posterior_ne_prior : bayesUpdate noisy fairPrior true ≠ fairPrior := by
  intro h
  have h1 : bayesUpdate noisy fairPrior true true = fairPrior true := by rw [h]
  rw [noisy_posterior, fairPrior_apply] at h1
  have h2 := congrArg ENNReal.toReal h1
  norm_num [ENNReal.toReal_div, ENNReal.toReal_inv] at h2

/-- Every output of two noisy stages in a row has positive probability under the fair prior. -/
theorem noisy_comp_support (z : boolObj) : z ∈ (fairPrior.bind (noisy ≫ noisy)).support := by
  rw [PMF.mem_support_bind_iff]
  refine ⟨true, (PMF.mem_support_iff _ _).2 (by simp [fairPrior_apply]), ?_⟩
  rw [DStoch.comp_apply, PMF.mem_support_bind_iff]
  exact ⟨true, (PMF.mem_support_iff _ _).2 (noisy_ne_zero _ _),
    (PMF.mem_support_iff _ _).2 (noisy_ne_zero _ _)⟩

/-- **Theorem 5.2 on a case with no impossible observation.** With the fair prior, the posterior
over `Bool` after two noisy stages equals the two-step posterior: invert the second stage at the
pushed-forward prior, then invert the first stage. Here the two sides agree at every
observation, not only almost everywhere. -/
theorem noisy_comp_two_step (z : boolObj) :
    bayesInverse (noisy ≫ noisy) fairPrior z =
      (bayesInverse noisy (fairPrior.bind noisy) ≫ bayesInverse noisy fairPrior) z :=
  bayesInverse_comp noisy noisy fairPrior z (noisy_comp_support z)

/-- A backward channel that ignores the observation and always returns the fair prior. It has
full support. -/
def ignoreObservation : boolObj ⟶ boolObj := fun _ => fairPrior

/-- **Sanity check for the statistical game.** The exact inversion of the noisy channel has loss
zero. -/
theorem noisy_exact_loss : inferenceLoss noisy fairPrior (bayesInverse noisy fairPrior) = 0 :=
  inferenceLoss_eq_zero_of_isInversion _ _ (isInversion_bayesInverse _ _)

/-- **The loss is positive for a wrong inversion.** Ignoring the observation is a backward channel
of full support. It differs from the exact posterior at `true`, which has positive probability, so
its loss is nonzero. Together with `inferenceLoss_nonneg`, it is positive. -/
theorem ignoreObservation_loss_pos : 0 < inferenceLoss noisy fairPrior ignoreObservation := by
  have hfull : ∀ y x, ignoreObservation y x ≠ 0 := fun _ _ => by
    simp [ignoreObservation, fairPrior_apply]
  refine lt_of_le_of_ne (inferenceLoss_nonneg _ _ hfull) fun h0 => ?_
  have hae := (inferenceLoss_eq_zero_iff noisy fairPrior hfull).1 h0.symm
  have hy : true ∈ (fairPrior.bind noisy).support :=
    (PMF.mem_support_iff _ _).2 (by rw [fairPrior_bind_noisy]; simp)
  have h := congrFun (congrArg DFunLike.coe (hae true hy)) true
  rw [show bayesInverse noisy fairPrior true true = 3 / 4 from noisy_posterior] at h
  have h2 : (3 / 4 : ℝ≥0∞) = 2⁻¹ := by simpa [ignoreObservation, fairPrior_apply] using h
  have h3 := congrArg ENNReal.toReal h2
  norm_num [ENNReal.toReal_div, ENNReal.toReal_inv] at h3

end

end BayesianLenses

end LeanInterp
