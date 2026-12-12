import LeanInterp.Persuasion.Prosecutor

/-!
# Two senders with opposed goals: when neither wants more information

Gentzkow and Kamenica (2017) study several senders who can each add information. With rich
signal spaces they characterize equilibrium outcomes through the condition that no sender gains
from revealing more at any induced belief. We do not formalize their game or their
characterization. We formalize only the condition, for a finite state space.

Sender `f` **gains nothing from more information** at a belief `μ` if no Bayes-plausible split
of `μ` raises `E_τ f` above `f(μ)` (`NoGainFromMoreInformation`). This holds exactly when
`V(μ) ≤ f(μ)` (`noGain_iff_concaveClosure_le`). For two senders with **zero-sum** payoffs `f` and
`-f`, both gain nothing exactly when every split leaves `E_τ f = f(μ)`
(`noGain_both_iff`). A point mass always qualifies, since it cannot be split
(`noGain_pointBelief`).

In the prosecutor example, add a defense attorney whose payoff is `1 - v̂`. The beliefs where
neither side gains from more information are exactly the two certain beliefs
(`prosecutorDefense_noGain_iff`). Below `1/2` the prosecutor gains from full disclosure; from
`1/2` up to certainty the defense does.

## Main declarations

* `NoGainFromMoreInformation`, `noGain_iff_concaveClosure_le`.
* `noGain_both_iff`, `noGain_pointBelief`.
* `prosecutorDefense_noGain_iff`.
-/

namespace LeanInterp.Persuasion

open Finset

universe u

variable {Ω : Type u} [Fintype Ω]

/-- **No gain from more information.** A sender with payoff `f` cannot raise his expected payoff
by splitting the belief `μ` into any Bayes-plausible distribution of posteriors. -/
def NoGainFromMoreInformation (f : (Ω → ℝ) → ℝ) (μ : Ω → ℝ) : Prop :=
  ∀ τ : PosteriorDist Ω, BayesPlausible μ τ → expect τ f ≤ f μ

/-- No gain from more information is the statement `V(μ) ≤ f(μ)` about the concave closure, for a
bounded `f` at a belief. -/
theorem noGain_iff_concaveClosure_le {f : (Ω → ℝ) → ℝ} {M : ℝ} (hf : ∀ ν, IsBelief ν → f ν ≤ M)
    {μ : Ω → ℝ} (hμ : IsBelief μ) :
    NoGainFromMoreInformation f μ ↔ concaveClosure f μ ≤ f μ := by
  constructor
  · intro h
    rw [concaveClosure_eq_sSup]
    refine csSup_le ⟨_, _, bayesPlausible_single hμ, rfl⟩ ?_
    rintro z ⟨τ, hτ, rfl⟩
    exact h τ hτ
  · intro h τ hτ
    exact (expect_le_concaveClosure hf hτ).trans h

omit [Fintype Ω] in
/-- The expectation of `-f` is minus the expectation of `f`. -/
theorem expect_neg (τ : PosteriorDist Ω) (f : (Ω → ℝ) → ℝ) : expect τ (-f) = -expect τ f := by
  rw [expect_eq_sum, expect_eq_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun ν _ => by simp only [Pi.neg_apply, mul_neg]

/-- **Zero-sum senders.** Senders with payoffs `f` and `-f` both gain nothing from more
information at `μ` exactly when every Bayes-plausible split of `μ` leaves `E_τ f = f(μ)`. -/
theorem noGain_both_iff (f : (Ω → ℝ) → ℝ) (μ : Ω → ℝ) :
    NoGainFromMoreInformation f μ ∧ NoGainFromMoreInformation (-f) μ ↔
      ∀ τ : PosteriorDist Ω, BayesPlausible μ τ → expect τ f = f μ := by
  constructor
  · rintro ⟨h1, h2⟩ τ hτ
    have h2' := h2 τ hτ
    rw [expect_neg, Pi.neg_apply, neg_le_neg_iff] at h2'
    exact le_antisymm (h1 τ hτ) h2'
  · intro h
    refine ⟨fun τ hτ => (h τ hτ).le, fun τ hτ => ?_⟩
    rw [expect_neg, Pi.neg_apply, h τ hτ]

/-- **A point mass cannot be split.** If the mean of a distribution of posteriors is the point
mass `δ_ω`, every belief in its support is `δ_ω`. So every sender gains nothing from more
information at `δ_ω`. -/
theorem noGain_pointBelief [DecidableEq Ω] (f : (Ω → ℝ) → ℝ) (ω : Ω) :
    ∀ τ : PosteriorDist Ω, BayesPlausible (pointBelief ω) τ → expect τ f = f (pointBelief ω) := by
  intro τ ⟨hτ, hmean⟩
  -- Every belief in the support vanishes off `ω`, so it is `δ_ω`.
  have hsupp : ∀ ν ∈ τ.support, ν = pointBelief ω := by
    intro ν hν
    have hν0 : ∀ ω', ω' ≠ ω → ν ω' = 0 := by
      intro ω' hne
      have h0 : ∑ ν' ∈ τ.support, τ ν' * ν' ω' = 0 := by
        rw [← mean_apply, hmean]
        simp only [pointBelief, hne, ite_false]
      have hnn : ∀ ν' ∈ τ.support, 0 ≤ τ ν' * ν' ω' := fun ν' hν' =>
        mul_nonneg (hτ.nonneg ν') ((hτ.support_isBelief ν' hν').1 ω')
      have hprod := (sum_eq_zero_iff_of_nonneg hnn).1 h0 ν hν
      exact (mul_eq_zero.1 hprod).resolve_left (Finsupp.mem_support_iff.1 hν)
    have hνω : ν ω = 1 := by
      have h1 := (hτ.support_isBelief ν hν).2
      rwa [← add_sum_erase _ _ (mem_univ ω),
        sum_eq_zero fun ω' hω' => hν0 ω' (ne_of_mem_erase hω'), add_zero] at h1
    funext ω'
    by_cases h : ω' = ω
    · subst h; simp only [pointBelief, ite_true, hνω]
    · simp only [pointBelief, h, ite_false, hν0 ω' h]
  have hm := hτ.mass
  rw [expect_eq_sum] at hm ⊢
  simp only [mul_one] at hm
  have hconst : ∀ ν ∈ τ.support, τ ν * f ν = τ ν * f (pointBelief ω) := fun ν hν => by
    rw [hsupp ν hν]
  rw [sum_congr rfl hconst, ← sum_mul, hm, one_mul]

/-- **Prosecutor against defense.** Let the prosecutor's payoff be `v̂(μ) = 1[μ(guilty) ≥ 1/2]`
and the defense's be `1 - v̂`, which is `-v̂` up to a constant. At a belief `μ`, neither side
gains from more information exactly when `μ` is certain: `μ(guilty) = 0` or `μ(guilty) = 1`.
At every uncertain belief full disclosure helps one of them. -/
theorem prosecutorDefense_noGain_iff {μ : Bool → ℝ} (hμ : IsBelief μ) :
    (NoGainFromMoreInformation (thresholdValue {true} (1 / 2)) μ ∧
        NoGainFromMoreInformation (-thresholdValue {true} (1 / 2)) μ) ↔
      (μ true = 0 ∨ μ true = 1) := by
  have hsum : μ true + μ false = 1 := by simpa only [Fintype.sum_bool] using hμ.2
  rw [noGain_both_iff]
  constructor
  · intro h
    -- Full disclosure gives the prosecutor `μ(guilty)`.
    have hfull := h _ (bayesPlausible_induced (π := fullDisclosure) hμ)
    rw [expect_induced_fullDisclosure hμ.1, Fintype.sum_bool] at hfull
    norm_num [thresholdValue, eventProb_guilty, pointBelief] at hfull
    by_contra hne
    push Not at hne
    have h0 : 0 < μ true := (hμ.1 true).lt_of_ne' hne.1
    have h1 : μ true < 1 := by
      have := hμ.1 false
      exact lt_of_le_of_ne (by linarith) hne.2
    split_ifs at hfull <;> linarith
  · rintro (h0 | h1)
    · have hμeq : μ = pointBelief false := by
        funext ω
        cases ω
        · simp only [pointBelief, ite_true]; linarith
        · simp only [pointBelief, Bool.true_eq_false, ite_false, h0]
      rw [hμeq]
      exact noGain_pointBelief _ false
    · have hμeq : μ = pointBelief true := by
        funext ω
        cases ω
        · simp only [pointBelief, Bool.false_eq_true, ite_false]; linarith
        · simp only [pointBelief, ite_true, h1]
      rw [hμeq]
      exact noGain_pointBelief _ true

end LeanInterp.Persuasion
