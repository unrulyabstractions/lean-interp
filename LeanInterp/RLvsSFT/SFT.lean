import LeanInterp.RLvsSFT.Budget
import LeanInterp.BehaviorDynamics.Inertia

/-!
# Supervised fine-tuning reaches the data law, wherever it lies

Supervised fine-tuning (SFT) on data drawn from a law `Q` minimizes the **cross-entropy**
`CE(Q, π) = −∑_y Q(y) ln π(y)`, the expected negative log-likelihood of the data under the model.
Gibbs' inequality gives `CE(Q, π) = H(Q) + KL(Q ‖ π)` for `Q ≪ π`, so among these laws the unique
minimizer is `Q` itself. A law `π` that misses part of the support of `Q` has infinite true
cross-entropy; the Lean `crossEntropy` reads `ln 0` as `0`, so we state the minimization over
`Q ≪ π`. The base model `π₀` does not enter the objective at all.

This is the contrast with RL. The RL optimum never leaves the base support (`RLvsSFT.Support`) and
stays within a KL budget `(hi − lo) / β` of the base (`RLvsSFT.Budget`). The SFT optimum `Q` can
put mass where `π₀` has none, and then the true divergence `KL(Q ‖ π₀)` is infinite. Even inside
the base support, `KL(Q ‖ π₀)` is unbounded. So for every reward range and every `β`, some data law
is reached by SFT and by no KL-regularized RL optimum.

The repository's `klDiv` reads `ln (Q / 0)` as `0`. We record the true value with `klDivTop`,
valued in `WithTop ℝ`, which is `⊤` exactly when `Q` is not absolutely continuous with respect to
`π₀`.

## Main declarations

* `crossEntropy`, `crossEntropy_eq`: `CE(Q, π) = H(Q) + KL(Q ‖ π)` for `Q ≪ π`.
* `klDiv_nonneg_of_absCont`, `klDiv_eq_zero_iff_of_absCont`: Gibbs' inequality without full support.
* `sft_isUniqueMinimizer`: the data law is the unique minimizer of the cross-entropy.
* `klDivTop`, `klDivTop_eq_top_iff`: the true KL divergence and when it is infinite.
* `rl_ne_of_not_absCont`: a data law with mass outside the base support is no RL optimum.
* `exists_klDiv_gt`: `KL(Q ‖ π₀)` is unbounded even for laws of full support.
* `sft_beyond_rl_budget`: for every reward range and `β`, a full-support data law that SFT reaches
  and no RL optimum equals.
-/

namespace LeanInterp.RLvsSFT

open Finset Real LeanInterp LeanInterp.RLForLLM LeanInterp.KLChain

variable {Y : Type*} [Fintype Y]

/-- **The cross-entropy** `CE(Q, π) = −∑ Q(y) ln π(y)`: the expected negative log-likelihood that
SFT minimizes when the data follow `Q`. -/
noncomputable def crossEntropy (Q p : Y → ℝ) : ℝ := -∑ y, Q y * log (p y)

/-- **Gibbs' inequality without full support.** For probability vectors with `Q ≪ π`,
`KL(Q ‖ π) ≥ 0`. It follows from Pinsker's inequality for `Q ≪ π`. -/
theorem klDiv_nonneg_of_absCont {Q p : Y → ℝ} (hQ : IsProbabilityVector Q)
    (hp : IsProbabilityVector p) (hQp : AbsCont Q p) : 0 ≤ klDiv Q p :=
  le_trans (by positivity) (pinsker_of_absCont hp hQ hQp)

/-- **KL vanishes only at equality**, for probability vectors with `Q ≪ π`. -/
theorem klDiv_eq_zero_iff_of_absCont {Q p : Y → ℝ} (hQ : IsProbabilityVector Q)
    (hp : IsProbabilityVector p) (hQp : AbsCont Q p) : klDiv Q p = 0 ↔ Q = p := by
  refine ⟨fun h => ?_, fun h => h ▸ klDiv_self p⟩
  have pinsker := pinsker_of_absCont hp hQ hQp
  have htv0 := totalVariationDist_nonneg Q p
  have htv : totalVariationDist Q p = 0 := by nlinarith
  exact (totalVariationDist_eq_zero_iff Q p).1 htv

/-- **Cross-entropy is entropy plus KL**: `CE(Q, π) = H(Q) + KL(Q ‖ π)` when `Q ≪ π`. -/
theorem crossEntropy_eq {Q p : Y → ℝ} (hQp : AbsCont Q p) :
    crossEntropy Q p = shannonEntropy Q + klDiv Q p := by
  have term : ∀ y, -(Q y * log (p y)) = negMulLog (Q y) + Q y * log (Q y / p y) := fun y => by
    by_cases hy : Q y = 0
    · simp [hy]
    · have hpy : p y ≠ 0 := fun h => hy (hQp y h)
      rw [negMulLog, log_div hy hpy]
      ring
  simp only [crossEntropy, shannonEntropy, klDiv, ← sum_add_distrib, ← sum_neg_distrib, term]

/-- **SFT converges to the data law.** Among all probability vectors `π` with `Q ≪ π` (the others
have infinite cross-entropy), the cross-entropy `CE(Q, π)` is at least `CE(Q, Q) = H(Q)`, with
equality only at `π = Q`. The base model plays no role. -/
theorem sft_isUniqueMinimizer {Q : Y → ℝ} (hQ : IsProbabilityVector Q) :
    crossEntropy Q Q = shannonEntropy Q ∧
    ∀ p, IsProbabilityVector p → AbsCont Q p →
      crossEntropy Q Q ≤ crossEntropy Q p ∧ (crossEntropy Q p = crossEntropy Q Q ↔ p = Q) := by
  have hself : crossEntropy Q Q = shannonEntropy Q := by
    rw [crossEntropy_eq (AbsCont.refl Q), klDiv_self, add_zero]
  refine ⟨hself, fun p hp hQp => ?_⟩
  rw [hself, crossEntropy_eq hQp]
  refine ⟨by linarith [klDiv_nonneg_of_absCont hQ hp hQp], ?_⟩
  rw [add_eq_left, klDiv_eq_zero_iff_of_absCont hQ hp hQp, eq_comm]

open scoped Classical in
/-- **The true KL divergence**, valued in `WithTop ℝ`: `KL(Q ‖ π₀)` when `Q ≪ π₀`, and `⊤` (the
value `+∞`) when `Q` puts mass where `π₀` puts none. -/
noncomputable def klDivTop (Q p : Y → ℝ) : WithTop ℝ :=
  if AbsCont Q p then (klDiv Q p : WithTop ℝ) else ⊤

/-- **The true KL divergence is infinite exactly off the base support**: `KL(Q ‖ π₀) = ∞` when and
only when some output has `π₀(y) = 0 < Q(y)`. -/
theorem klDivTop_eq_top_iff (Q p : Y → ℝ) : klDivTop Q p = ⊤ ↔ ∃ y, p y = 0 ∧ Q y ≠ 0 := by
  unfold klDivTop AbsCont
  split_ifs with h
  · simp only [WithTop.coe_ne_top, false_iff, not_exists, not_and, not_not]
    exact h
  · push Not at h
    simpa using h

/-- **The RL optimum has finite true KL divergence from the base.** -/
theorem klDivTop_gibbsPolicy {ref : Y → ℝ} (href : IsProbabilityVector ref) (r : Y → ℝ)
    (β : ℝ) : klDivTop (gibbsPolicy ref r β) ref = (klDiv (gibbsPolicy ref r β) ref : ℝ) := by
  simp only [klDivTop, gibbsPolicy_absCont href r β, ↓reduceIte]

/-- **A data law outside the base support is no RL optimum.** If `Q` gives positive probability to
an output that `π₀` never produces, then `Q` differs from the Gibbs policy for every reward and
every KL weight. SFT on `Q` reaches `Q` (`sft_isUniqueMinimizer`); RL does not. -/
theorem rl_ne_of_not_absCont {ref Q : Y → ℝ} (href : IsProbabilityVector ref)
    (hQ : ∃ y, ref y = 0 ∧ Q y ≠ 0) (r : Y → ℝ) (β : ℝ) : gibbsPolicy ref r β ≠ Q := by
  rintro rfl
  obtain ⟨y, hy, hQy⟩ := hQ
  exact hQy (gibbsPolicy_absCont href r β y hy)

/-- The base law `(1 − ε, ε)` on two outputs. -/
noncomputable def skewedBase (ε : ℝ) : Fin 2 → ℝ := ![1 - ε, ε]

/-- The data law `(1/2, 1/2)` on two outputs. -/
noncomputable def halfHalf : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- `halfHalf` is a probability vector of full support. -/
theorem halfHalf_isProbabilityVector : IsProbabilityVector halfHalf :=
  ⟨fun y => by fin_cases y <;> norm_num [halfHalf], by
    simp only [halfHalf, Fin.sum_univ_two]; norm_num⟩

/-- `skewedBase ε` is a probability vector of full support for `0 < ε < 1`. -/
theorem skewedBase_isProbabilityVector {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    IsProbabilityVector (skewedBase ε) ∧ ∀ y, 0 < skewedBase ε y := by
  have hpos : ∀ y, 0 < skewedBase ε y := fun y => by
    fin_cases y <;> simp [skewedBase] <;> linarith
  exact ⟨⟨fun y => (hpos y).le, by simp [skewedBase, Fin.sum_univ_two]⟩, hpos⟩

/-- The KL divergence of `(1/2, 1/2)` from `(1 − ε, ε)` is at least `(1/2) ln (1/(2ε)) − ln 2`. -/
theorem klDiv_halfHalf_skewed_ge {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    (1 / 2) * log (1 / (2 * ε)) - log 2 ≤ klDiv halfHalf (skewedBase ε) := by
  simp only [klDiv, halfHalf, skewedBase, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hfirst : -log 2 ≤ 1 / 2 * log (1 / 2 / (1 - ε)) := by
    have hge : (1 : ℝ) / 4 ≤ 1 / 2 / (1 - ε) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hlog : log (1 / 4) ≤ log (1 / 2 / (1 - ε)) := log_le_log (by norm_num) hge
    have h4 : log ((1 : ℝ) / 4) = -(2 * log 2) := by
      rw [one_div, log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
    linarith
  have hsecond : 1 / 2 / ε = 1 / (2 * ε) := by field_simp
  rw [hsecond]
  linarith

/-- **The KL distance of the SFT target from the base is unbounded**, even for laws of full
support. For every bound `C` there is a full-support base `π₀` such that
`KL((1/2, 1/2) ‖ π₀) > C`. -/
theorem exists_klDiv_gt (C : ℝ) :
    ∃ ε, 0 < ε ∧ ε < 1 ∧ C < klDiv halfHalf (skewedBase ε) := by
  set ε := exp (-(2 * |C| + 2 * log 2 + 2)) / 2 with hε
  have hexp : exp (-(2 * |C| + 2 * log 2 + 2)) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith [abs_nonneg C, log_pos (by norm_num : (1 : ℝ) < 2)]
  have h0 : 0 < ε := by positivity
  have h1 : ε < 1 / 2 := by rw [hε]; linarith
  refine ⟨ε, h0, by linarith, ?_⟩
  have hge := klDiv_halfHalf_skewed_ge h0 h1
  have hlog : log (1 / (2 * ε)) = 2 * |C| + 2 * log 2 + 2 := by
    rw [hε, show 2 * (exp (-(2 * |C| + 2 * log 2 + 2)) / 2) = exp (-(2 * |C| + 2 * log 2 + 2))
      by ring, one_div, log_inv, log_exp]
    ring
  rw [hlog] at hge
  linarith [le_abs_self C]

/-- **SFT reaches laws that no RL optimum reaches.** For every reward range `[lo, hi]` and every
KL weight `β > 0` there is a full-support base `π₀` such that the full-support data law
`Q = (1/2, 1/2)`, which SFT reaches exactly, differs from the Gibbs policy `π₀ exp(r / β) / Z` for
every reward `r` with values in `[lo, hi]`. The KL budget of RL is too small: `KL(Q ‖ π₀)` exceeds
`(hi − lo) / β`. -/
theorem sft_beyond_rl_budget {lo hi β : ℝ} (hβ : 0 < β) :
    ∃ ref : Fin 2 → ℝ, IsProbabilityVector ref ∧ (∀ y, 0 < ref y) ∧
      ∀ r : Fin 2 → ℝ, (∀ y, lo ≤ r y) → (∀ y, r y ≤ hi) → gibbsPolicy ref r β ≠ halfHalf := by
  obtain ⟨ε, h0, h1, hgt⟩ := exists_klDiv_gt ((hi - lo) / β)
  obtain ⟨href, hpos⟩ := skewedBase_isProbabilityVector h0 h1
  refine ⟨skewedBase ε, href, hpos, fun r hlo hhi heq => ?_⟩
  have hle := BehaviorDynamics.rlhf_klDiv_le href hpos hβ hlo hhi
  rw [heq] at hle
  linarith

/-- **Sanity check: SFT leaves the base support and pays an infinite divergence.** With the base
`(1/2, 1/2, 0)` and the data law `(0, 0, 1)`, the true KL divergence is `⊤`, no RL optimum equals
the data law, and the data law is the unique cross-entropy minimizer. -/
theorem sft_sanity :
    klDivTop ![0, 0, 1] halfHalfZero = ⊤ ∧
    (∀ r β, gibbsPolicy halfHalfZero r β ≠ ![0, 0, 1]) ∧
    crossEntropy (![0, 0, 1] : Fin 3 → ℝ) ![0, 0, 1] = 0 := by
  have hwit : ∃ y, halfHalfZero y = 0 ∧ (![0, 0, 1] : Fin 3 → ℝ) y ≠ 0 :=
    ⟨2, by simp [halfHalfZero], by simp⟩
  refine ⟨(klDivTop_eq_top_iff _ _).2 hwit,
    fun r β => rl_ne_of_not_absCont halfHalfZero_isProbabilityVector hwit r β, ?_⟩
  simp [crossEntropy, Fin.sum_univ_three]

end LeanInterp.RLvsSFT
