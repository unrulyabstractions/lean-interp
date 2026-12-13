import LeanInterp.SpectralHomogenization.ArrangementRefit

/-!
# Order four: the refit eigenfunction that replaces the fourth cumulant

For two and three statistics, the joint cumulant is an exact refit eigenfunction on average
(`retrain_centralCov`, `retrain_centralMoment3`). For four statistics it is not. The classical
repair, from the bias of the sample fourth central moment, subtracts a multiple of the three
pairings of covariances that depends on the number `m` of draws:
`f₄ = 3(m - 1) μ₀₁₂₃ - (2m - 3)(c₀₁ c₂₃ + c₀₂ c₁₃ + c₀₃ c₁₂)`.
The claim is that `E f₄(p̂) = λ₄ f₄(p)` with `λ₄ = (1 - 1/m)(1 - 2/m)(1 - 3/m)`. This file states
the claim. Its proof is open here.

## Main declarations

* `centralMoment4`, `covPairings`, `orderFourStatistic`.
* Open: `RetrainOrderFourEigen`.
-/

namespace LeanInterp.SpectralHomogenization

open Finset LeanInterp.BehaviorDynamics

variable {n : ℕ}

/-- **The joint fourth central moment** of four statistics under `q`:
`E_q ∏ₖ (fₖ - E_q fₖ)`. -/
def centralMoment4 (q f₀ f₁ f₂ f₃ : Fin n → ℝ) : ℝ :=
  lawMean q (fun i => (f₀ i - lawMean q f₀) * (f₁ i - lawMean q f₁) *
    (f₂ i - lawMean q f₂) * (f₃ i - lawMean q f₃))

/-- **The three pairings of covariances**: `c₀₁ c₂₃ + c₀₂ c₁₃ + c₀₃ c₁₂`. The joint fourth
cumulant is `μ₀₁₂₃` minus this sum. -/
def covPairings (q f₀ f₁ f₂ f₃ : Fin n → ℝ) : ℝ :=
  centralCov q f₀ f₁ * centralCov q f₂ f₃ + centralCov q f₀ f₂ * centralCov q f₁ f₃ +
    centralCov q f₀ f₃ * centralCov q f₁ f₂

/-- **The order-four refit statistic** for `m` draws:
`f₄ = 3(m - 1) μ₀₁₂₃ - (2m - 3)(c₀₁ c₂₃ + c₀₂ c₁₃ + c₀₃ c₁₂)`. It shares its top-degree part with
`3(m - 1)` times the joint fourth cumulant. -/
def orderFourStatistic (m : ℕ) (q f₀ f₁ f₂ f₃ : Fin n → ℝ) : ℝ :=
  3 * ((m : ℝ) - 1) * centralMoment4 q f₀ f₁ f₂ f₃ - (2 * m - 3) * covPairings q f₀ f₁ f₂ f₃

/-- **Open: the order-four statistic is a refit eigenfunction.** For every law of total mass `1`
and every four statistics, one round of refitting on `m` draws multiplies `f₄` by `λ₄` on
average. It is the classical identity `E[3(n - 1)m₄ - 3(2n - 3)m₂²] = λ₄ [3(n - 1)μ₄ -
3(2n - 3)μ₂²]` for the sample central moments, read for four statistics. It was checked
numerically to `8e-16` for `m = 4, …, 7`. -/
def RetrainOrderFourEigen : Prop :=
  ∀ (n m : ℕ), 0 < m → ∀ p : Fin n → ℝ, ∑ i, p i = 1 → ∀ f₀ f₁ f₂ f₃ : Fin n → ℝ,
    retrainStep m (fun q => orderFourStatistic m q f₀ f₁ f₂ f₃) p =
      refitEigenvalue m 4 * orderFourStatistic m p f₀ f₁ f₂ f₃

end LeanInterp.SpectralHomogenization
