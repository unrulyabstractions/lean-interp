import LeanInterp.Persuasion.Signal

/-!
# Every Bayes-plausible distribution of posteriors comes from a signal (Section I.B)

`Signal.lean` shows that the posteriors of a signal average to the prior. This file proves the
converse, the step of Proposition 1 that the paper calls "simple algebra". Take a Bayes-plausible
distribution `τ` with finite support. Index its support by itself and define

`π(μ | ω) = μ(ω) τ(μ) / μ₀(ω)`.

This is a signal, and it induces exactly `τ`. The construction divides by `μ₀(ω)`, so it needs
the paper's standing assumption that the prior is interior. The paper's footnote 4 notes that the
statement concerns distributions with finite support; ours have finite support by construction.

## Main declarations

* `splittingSignal`: the signal built from `τ`.
* `induced_splittingSignal`: it induces `τ`.
* `exists_signal_induces`: every Bayes-plausible `τ` is induced by some signal.
* `bayesPlausible_iff_exists_signal`: Bayes plausibility is the only restriction on induced
  posteriors.
-/

namespace LeanInterp.Persuasion

open Finset

universe u

variable {Ω : Type u} [Fintype Ω] {μ₀ : Ω → ℝ} {τ : PosteriorDist Ω}

/-- **The splitting signal.** Its realizations are the beliefs in the support of `τ`. In state
`ω` it sends the belief `μ` with probability `μ(ω) τ(μ) / μ₀(ω)`. Bayes plausibility makes these
probabilities add up to one. -/
noncomputable def splittingSignal (hμ₀ : IsInterior μ₀) (hτ : BayesPlausible μ₀ τ) :
    Signal Ω τ.support where
  prob ω μ := μ.val ω * τ μ.val / μ₀ ω
  nonneg ω μ := div_nonneg
    (mul_nonneg ((hτ.1.support_isBelief μ.val μ.property).1 ω) (hτ.1.nonneg μ.val)) (hμ₀.2 ω).le
  sum_eq_one ω := by
    rw [← sum_div, div_eq_one_iff_eq (hμ₀.2 ω).ne']
    have h := congrFun hτ.2 ω
    rw [mean_apply] at h
    rw [← h, ← sum_coe_sort τ.support]
    exact sum_congr rfl fun μ _ => mul_comm _ _

/-- Under the splitting signal, realization `μ` has probability `τ(μ)`. -/
theorem signalProb_splittingSignal (hμ₀ : IsInterior μ₀) (hτ : BayesPlausible μ₀ τ)
    (μ : τ.support) : signalProb μ₀ (splittingSignal hμ₀ hτ) μ = τ μ.val := by
  have hcancel : ∀ ω, μ.val ω * τ μ.val / μ₀ ω * μ₀ ω = τ μ.val * μ.val ω := fun ω => by
    rw [div_mul_cancel₀ _ (hμ₀.2 ω).ne', mul_comm]
  simp only [signalProb, splittingSignal, hcancel, ← mul_sum,
    (hτ.1.support_isBelief μ.val μ.property).2, mul_one]

/-- Under the splitting signal, realization `μ` leads to the posterior `μ`. -/
theorem posterior_splittingSignal (hμ₀ : IsInterior μ₀) (hτ : BayesPlausible μ₀ τ)
    (μ : τ.support) : posterior μ₀ (splittingSignal hμ₀ hτ) μ = μ.val := by
  have hpos : 0 < τ μ.val :=
    (hτ.1.nonneg μ.val).lt_of_ne' (Finsupp.mem_support_iff.1 μ.property)
  funext ω
  rw [posterior, signalProb_splittingSignal]
  simp only [splittingSignal]
  rw [div_mul_cancel₀ _ (hμ₀.2 ω).ne', mul_div_assoc, div_self hpos.ne', mul_one]

/-- **The splitting signal induces `τ`.** -/
theorem induced_splittingSignal (hμ₀ : IsInterior μ₀) (hτ : BayesPlausible μ₀ τ) :
    induced μ₀ (splittingSignal hμ₀ hτ) = τ := by
  simp only [induced, ofFamily, signalProb_splittingSignal, posterior_splittingSignal]
  rw [sum_coe_sort τ.support (fun μ => Finsupp.single μ (τ μ))]
  exact Finsupp.sum_single τ

/-- **Every Bayes-plausible distribution of posteriors is induced by a signal** (the step
(iii) ⇒ (i) of Proposition 1). It needs an interior prior, as the paper assumes. -/
theorem exists_signal_induces (hμ₀ : IsInterior μ₀) (hτ : BayesPlausible μ₀ τ) :
    ∃ (S : Type u) (_ : Fintype S) (π : Signal Ω S), induced μ₀ π = τ :=
  ⟨τ.support, inferInstance, splittingSignal hμ₀ hτ, induced_splittingSignal hμ₀ hτ⟩

/-- **Bayes plausibility is the only restriction** (Section I.B). For an interior prior, a
distribution of posteriors is induced by some signal if and only if it is Bayes plausible. -/
theorem bayesPlausible_iff_exists_signal (hμ₀ : IsInterior μ₀) :
    BayesPlausible μ₀ τ ↔ ∃ (S : Type u) (_ : Fintype S) (π : Signal Ω S), induced μ₀ π = τ := by
  refine ⟨exists_signal_induces hμ₀, ?_⟩
  rintro ⟨S, _, π, rfl⟩
  exact bayesPlausible_induced hμ₀.1

end LeanInterp.Persuasion
