import Mathlib

/-!
# Signals, posteriors and Bayes plausibility (Kamenica and Gentzkow 2011, Section I)

Two players share a prior belief `μ₀` about a finite state `ω`. Sender designs a **signal**: for
each state, a probability distribution over a finite set `S` of realizations. Receiver sees the
realization `s` and updates her belief by Bayes's rule to the **posterior** `μ_s`. Each signal
therefore induces a **distribution of posteriors** `τ`: posterior `μ_s` occurs with the
probability of `s`.

Bayes's rule restricts this distribution in exactly one way. The average posterior is the prior.
The paper calls a distribution of posteriors with this property **Bayes plausible**. This file
proves that every signal induces a Bayes-plausible distribution (`bayesPlausible_induced`). The
converse is in `Splitting.lean`.

## Main declarations

* `IsBelief`, `IsInterior`: a probability vector on the states, and one with full support.
* `Signal`: the paper's `π`, a family of distributions `π(· | ω)` on a finite set `S`.
* `signalProb`, `posterior`: the probability of a realization and Bayes's rule.
* `PosteriorDist`, `mean`, `expect`: a finitely supported distribution of beliefs, its average
  belief, and the expectation of a function of beliefs under it.
* `IsDistOfPosteriors`, `BayesPlausible`: the paper's `τ ∈ Δ(Δ(Ω))` and Bayes plausibility.
* `ofFamily`: the distribution of beliefs given by a finite weighted family.
* `induced`, `induced_apply`: the distribution of posteriors a signal induces.
* `bayesPlausible_induced`: the mean of the induced posteriors is the prior.
-/

namespace LeanInterp.Persuasion

open Finset

universe u v

variable {Ω : Type u} [Fintype Ω]

/-- A **belief** is a probability vector on the finite set of states: nonnegative entries that
add up to one. The paper writes `Δ(Ω)` for the set of beliefs. -/
def IsBelief (μ : Ω → ℝ) : Prop := (∀ ω, 0 ≤ μ ω) ∧ ∑ ω, μ ω = 1

/-- A belief is **interior** if every state has positive probability. The paper assumes the prior
lies in the interior `int(Δ(Ω))`. -/
def IsInterior (μ : Ω → ℝ) : Prop := IsBelief μ ∧ ∀ ω, 0 < μ ω

/-- The set of all beliefs, `Δ(Ω)`. -/
def beliefs (Ω : Type u) [Fintype Ω] : Set (Ω → ℝ) := {μ | IsBelief μ}

/-- The set of beliefs is convex: mixing two probability vectors gives a probability vector. -/
theorem convex_beliefs : Convex ℝ (beliefs Ω) := by
  intro μ hμ ν hν a b ha hb hab
  refine ⟨fun ω => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hμ.1 ω)) (mul_nonneg hb (hν.1 ω))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hμ.2, hν.2,
      mul_one, hab]

/-- **A signal** (Section I.A). It has a finite realization space `S` and, for each state `ω`, a
probability distribution `π(· | ω)` on `S`. We write `π.prob ω s` for `π(s | ω)`: the chance of
seeing `s` when the state is `ω`. -/
structure Signal (Ω : Type u) (S : Type v) [Fintype S] where
  /-- `prob ω s` is `π(s | ω)`, the probability of realization `s` in state `ω`. -/
  prob : Ω → S → ℝ
  /-- Probabilities are nonnegative. -/
  nonneg : ∀ ω s, 0 ≤ prob ω s
  /-- In each state the probabilities of the realizations add up to one. -/
  sum_eq_one : ∀ ω, ∑ s, prob ω s = 1

variable {S : Type v} [Fintype S]

/-- The probability of realization `s` before the state is known:
`∑_ω π(s | ω) μ₀(ω)`. -/
def signalProb (μ₀ : Ω → ℝ) (π : Signal Ω S) (s : S) : ℝ := ∑ ω, π.prob ω s * μ₀ ω

/-- **Bayes's rule.** The posterior after seeing `s` is
`μ_s(ω) = π(s | ω) μ₀(ω) / ∑_ω' π(s | ω') μ₀(ω')`. A realization of probability zero gets the
zero vector, by Lean's convention `x / 0 = 0`; such a posterior never matters, since it carries
no weight. -/
noncomputable def posterior (μ₀ : Ω → ℝ) (π : Signal Ω S) (s : S) : Ω → ℝ :=
  fun ω => π.prob ω s * μ₀ ω / signalProb μ₀ π s

variable {μ₀ : Ω → ℝ} {π : Signal Ω S}

/-- Realization probabilities are nonnegative. -/
theorem signalProb_nonneg (hμ : ∀ ω, 0 ≤ μ₀ ω) (s : S) : 0 ≤ signalProb μ₀ π s :=
  sum_nonneg fun ω _ => mul_nonneg (π.nonneg ω s) (hμ ω)

/-- Realization probabilities add up to one. -/
theorem sum_signalProb (hμ : IsBelief μ₀) : ∑ s, signalProb μ₀ π s = 1 := by
  unfold signalProb
  rw [sum_comm]
  simp only [← sum_mul, π.sum_eq_one, one_mul, hμ.2]

/-- **The joint probability.** The probability of `s` times the posterior of `ω` given `s` is the
probability of seeing `s` in state `ω`, `π(s | ω) μ₀(ω)`. It holds also when `s` has probability
zero, because then every `π(s | ω) μ₀(ω)` is zero. -/
theorem signalProb_mul_posterior (hμ : ∀ ω, 0 ≤ μ₀ ω) (s : S) (ω : Ω) :
    signalProb μ₀ π s * posterior μ₀ π s ω = π.prob ω s * μ₀ ω := by
  by_cases h : signalProb μ₀ π s = 0
  · have hnn : ∀ ω' ∈ (univ : Finset Ω), 0 ≤ π.prob ω' s * μ₀ ω' := fun ω' _ =>
      mul_nonneg (π.nonneg ω' s) (hμ ω')
    have hz := (sum_eq_zero_iff_of_nonneg hnn).1 h ω (mem_univ ω)
    rw [h, zero_mul, hz]
  · exact mul_div_cancel₀ _ h

/-- A realization of positive probability leads to a posterior that is a belief. -/
theorem posterior_isBelief (hμ : IsBelief μ₀) {s : S} (hs : 0 < signalProb μ₀ π s) :
    IsBelief (posterior μ₀ π s) := by
  refine ⟨fun ω => div_nonneg (mul_nonneg (π.nonneg ω s) (hμ.1 ω)) hs.le, ?_⟩
  unfold posterior
  rw [← sum_div]
  exact div_self hs.ne'

/-! ### Distributions of posteriors -/

/-- **A distribution of beliefs with finite support**, the paper's `τ ∈ Δ(Δ(Ω))`. It assigns a
weight `τ μ` to finitely many beliefs `μ`. The predicate `IsDistOfPosteriors` says that the
weights form a probability distribution on beliefs. -/
abbrev PosteriorDist (Ω : Type u) := (Ω → ℝ) →₀ ℝ

/-- The **average belief** `∑_μ τ(μ) μ` of a distribution of beliefs. -/
noncomputable def mean (τ : PosteriorDist Ω) : Ω → ℝ := Finsupp.linearCombination ℝ id τ

/-- The **expectation** `E_τ f = ∑_μ τ(μ) f(μ)` of a function of beliefs. -/
noncomputable def expect (τ : PosteriorDist Ω) (f : (Ω → ℝ) → ℝ) : ℝ :=
  Finsupp.linearCombination ℝ f τ

omit [Fintype Ω] in
/-- The average belief as a finite sum over the support. -/
theorem mean_eq_sum (τ : PosteriorDist Ω) : mean τ = ∑ μ ∈ τ.support, τ μ • μ := by
  simp only [mean, Finsupp.linearCombination_apply, Finsupp.sum, id]

omit [Fintype Ω] in
/-- The average of a distribution of beliefs, read at one state, as a sum over the support. -/
theorem mean_apply (τ : PosteriorDist Ω) (ω : Ω) : mean τ ω = ∑ μ ∈ τ.support, τ μ * μ ω := by
  rw [mean_eq_sum, Finset.sum_apply]
  rfl

omit [Fintype Ω] in
/-- The expectation as a finite sum over the support. -/
theorem expect_eq_sum (τ : PosteriorDist Ω) (f : (Ω → ℝ) → ℝ) :
    expect τ f = ∑ μ ∈ τ.support, τ μ * f μ := by
  simp only [expect, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]

/-- **A distribution of posteriors**: nonnegative weights, on beliefs only, with total weight
one. -/
structure IsDistOfPosteriors (τ : PosteriorDist Ω) : Prop where
  /-- Every weight is nonnegative. -/
  nonneg : ∀ μ, 0 ≤ τ μ
  /-- Every belief with positive weight is a probability vector. -/
  support_isBelief : ∀ μ ∈ τ.support, IsBelief μ
  /-- The weights add up to one. -/
  mass : expect τ (fun _ => 1) = 1

/-- **Bayes plausibility** (Section I.A). A distribution of posteriors `τ` is Bayes plausible for
the prior `μ₀` if the expected posterior is the prior: `∑_μ τ(μ) μ = μ₀`. -/
def BayesPlausible (μ₀ : Ω → ℝ) (τ : PosteriorDist Ω) : Prop :=
  IsDistOfPosteriors τ ∧ mean τ = μ₀

/-- **A distribution of beliefs from a finite family.** Weight `w i` goes to belief `p i`; equal
beliefs pool their weights. -/
noncomputable def ofFamily {ι : Type*} (t : Finset ι) (w : ι → ℝ) (p : ι → Ω → ℝ) :
    PosteriorDist Ω :=
  ∑ i ∈ t, Finsupp.single (p i) (w i)

section OfFamily

variable {ι : Type*} (t : Finset ι) (w : ι → ℝ) (p : ι → Ω → ℝ)

omit [Fintype Ω] in
/-- The expectation under a family is the weighted sum `∑ w i f(p i)`. -/
theorem expect_ofFamily (f : (Ω → ℝ) → ℝ) :
    expect (ofFamily t w p) f = ∑ i ∈ t, w i * f (p i) := by
  simp only [expect, ofFamily, map_sum, Finsupp.linearCombination_single, smul_eq_mul]

omit [Fintype Ω] in
/-- The average belief of a family is the weighted sum `∑ w i • p i`. -/
theorem mean_ofFamily : mean (ofFamily t w p) = ∑ i ∈ t, w i • p i := by
  simp only [mean, ofFamily, map_sum, Finsupp.linearCombination_single, id]

open Classical in
/-- The weight of a belief is the total weight of the members of the family equal to it. -/
theorem ofFamily_apply (μ : Ω → ℝ) : ofFamily t w p μ = ∑ i ∈ t with p i = μ, w i := by
  simp only [ofFamily, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_ite, sum_const_zero,
    add_zero]

/-- A family with nonnegative weights adding up to one, whose members of nonzero weight are
beliefs, gives a distribution of posteriors. -/
theorem isDistOfPosteriors_ofFamily (hw : ∀ i ∈ t, 0 ≤ w i) (hsum : ∑ i ∈ t, w i = 1)
    (hp : ∀ i ∈ t, w i ≠ 0 → IsBelief (p i)) : IsDistOfPosteriors (ofFamily t w p) := by
  classical
  refine ⟨fun μ => ?_, fun μ hμ => ?_, ?_⟩
  · rw [ofFamily_apply]
    exact sum_nonneg fun i hi => hw i (mem_filter.1 hi).1
  · rw [Finsupp.mem_support_iff, ofFamily_apply] at hμ
    obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hμ
    rw [mem_filter] at hi
    rw [← hi.2]
    exact hp i hi.1 hne
  · rw [expect_ofFamily]
    simpa only [mul_one] using hsum

end OfFamily

/-- **The distribution of posteriors induced by a signal** (Section I.A). Realization `s` puts
weight `Pr(s)` on its posterior `μ_s`, so each belief `μ` gets `∑_{s : μ_s = μ} Pr(s)`
(`induced_apply`). -/
noncomputable def induced (μ₀ : Ω → ℝ) (π : Signal Ω S) : PosteriorDist Ω :=
  ofFamily univ (signalProb μ₀ π) (posterior μ₀ π)

open Classical in
/-- The induced weight of a belief is the total probability of the realizations that lead to it,
as in the paper's formula `τ(μ) = ∑_{s : μ_s = μ} ∑_ω' π(s | ω') μ₀(ω')`. -/
theorem induced_apply (μ : Ω → ℝ) :
    induced μ₀ π μ = ∑ s with posterior μ₀ π s = μ, signalProb μ₀ π s := by
  rw [induced, ofFamily_apply]

/-- The expectation of `f` under the induced distribution is `∑_s Pr(s) f(μ_s)`. -/
theorem expect_induced (f : (Ω → ℝ) → ℝ) :
    expect (induced μ₀ π) f = ∑ s, signalProb μ₀ π s * f (posterior μ₀ π s) :=
  expect_ofFamily _ _ _ f

/-- The average induced belief is `∑_s Pr(s) μ_s`. -/
theorem mean_induced : mean (induced μ₀ π) = ∑ s, signalProb μ₀ π s • posterior μ₀ π s :=
  mean_ofFamily _ _ _

/-- **Bayes plausibility of induced posteriors** (Section I.A). For every signal, the posteriors
average to the prior: `∑_s Pr(s) μ_s = μ₀`. The induced distribution is also a genuine
distribution of posteriors. -/
theorem bayesPlausible_induced (hμ : IsBelief μ₀) : BayesPlausible μ₀ (induced μ₀ π) := by
  refine ⟨isDistOfPosteriors_ofFamily _ _ _ (fun s _ => signalProb_nonneg hμ.1 s)
    (sum_signalProb hμ) fun s _ hne => ?_, ?_⟩
  · exact posterior_isBelief hμ ((signalProb_nonneg hμ.1 s).lt_of_ne' hne)
  · funext ω
    rw [mean_induced, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, signalProb_mul_posterior hμ.1]
    rw [← sum_mul, π.sum_eq_one, one_mul]

end LeanInterp.Persuasion
