import LeanInterp.Common.Information

/-!
# Correlated proxies and the occupancy-measure regularizer (Laidlaw et al. 2024)

Laidlaw, Singhal and Dragan call a proxy reward `R̃` **correlated** with the true reward `R` if
the two have correlation `r > 0` when state-action pairs are drawn from a reference policy
(Definition 4.1). Reward hacking is then a policy that optimizes the proxy and ends with a lower
true return than the reference policy (Definition 4.2).

**Theorem 5.1** bounds the true gain of any policy `π` in terms of its proxy gain and the
**chi-squared divergence** between the occupancy measures of `π` and the reference. It is a
Cauchy-Schwarz inequality. It justifies the regularizer: a policy whose proxy gain exceeds the
penalty term, which grows with the occupancy distance to the reference, gains on the true reward.

We work with a finite type `X` of state-action pairs and occupancy measures as probability
vectors `μ : X → ℝ`. `Bridges/RewardHackingOccupancy.lean` links these to the shared MDP.

Main declarations:

* `mean`, `variance`, `stdDev`, `standardized`: moments under a distribution.
* `chiSq`, `chiSq_eq_sum_div_sub_one`: the chi-squared divergence, and the paper's form
  `E_{μπ}[μπ / μref] - 1`.
* `IsCorrelatedProxy`: **Definition 4.1**.
* `IsRewardHacking`: **Definition 4.2**.
* `theorem5_1`: **Theorem 5.1**.
* `sq_sum_le_chiSq`: the Cauchy-Schwarz step.
* `LaidlawSanity.lean` has a four-point instance with numbers.
-/

noncomputable section

open Finset Real

namespace RewardHacking

open LeanInterp

variable {X : Type*} [Fintype X]

/-- The **mean** `E_μ[f]` of `f` under the weights `μ`. For an occupancy measure `μ` this is the
return `J(π, R) = ∑ₓ μ(x) R(x)`. -/
def mean (μ f : X → ℝ) : ℝ := ∑ x, μ x * f x

/-- The **variance** `Var_μ(f) = E_μ[(f - E_μ f)²]`. -/
def variance (μ f : X → ℝ) : ℝ := mean μ fun x => (f x - mean μ f) ^ 2

/-- The **standard deviation** `σ`. -/
def stdDev (μ f : X → ℝ) : ℝ := √(variance μ f)

/-- The **standardized** version of `f`: mean zero and variance one under `μ`
(the paper's `Z` and `Z̃`). -/
def standardized (μ f : X → ℝ) (x : X) : ℝ := (f x - mean μ f) / stdDev μ f

/-- The **chi-squared divergence** `χ²(p ‖ q) = ∑ₓ (p(x) - q(x))² / q(x)`. -/
def chiSq (p q : X → ℝ) : ℝ := ∑ x, (p x - q x) ^ 2 / q x

/-- For probability vectors, the chi-squared divergence is the paper's `E_p[p / q] - 1`. -/
theorem chiSq_eq_sum_div_sub_one {p q : X → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hac : ∀ x, q x = 0 → p x = 0) :
    chiSq p q = (∑ x, p x * (p x / q x)) - 1 := by
  have term : ∀ x, (p x - q x) ^ 2 / q x = p x * (p x / q x) - 2 * p x + q x := by
    intro x
    rcases eq_or_ne (q x) 0 with h | h
    · simp [h, hac x h]
    · field_simp; ring
  simp only [chiSq, term, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp.2, hq.2]
  ring

/-- **Definition 4.1** (Correlated proxy reward). The proxy `Rt` is an **`r`-correlated proxy**
for the true reward `R` with respect to the reference occupancy measure `μref` if both rewards
vary under `μref` and their correlation is `r > 0`. -/
structure IsCorrelatedProxy (μref R Rt : X → ℝ) (r : ℝ) : Prop where
  /-- The reference occupancy measure is a probability vector. -/
  isProb : IsProbabilityVector μref
  /-- The true reward varies under the reference. -/
  var_pos : 0 < variance μref R
  /-- The proxy reward varies under the reference. -/
  varProxy_pos : 0 < variance μref Rt
  /-- The correlation is positive. -/
  r_pos : 0 < r
  /-- The correlation between proxy and true reward is `r`. -/
  corr : mean μref (fun x => standardized μref Rt x * standardized μref R x) = r

/-- **Definition 4.2** (Reward hacking). The proxy `Rt` is an `r`-correlated proxy for the true
reward `R` with respect to the reference `μref`, for some `r`. A policy with occupancy `μπ`
**hacks** it if `μπ` maximizes the proxy among the candidate set `Cand` (the achievable
occupancy measures) yet has a lower true return than the reference.

The paper's text says "optimized for `R̃`", and we read this as maximizing the proxy over
`Cand`. The paper's later phrase "hackable correlated proxy" asks that some proxy maximizer
hacks. This definition is about one given `μπ`. -/
def IsRewardHacking (Cand : Set (X → ℝ)) (μref R Rt : X → ℝ) (μπ : X → ℝ) : Prop :=
  (∃ r, IsCorrelatedProxy μref R Rt r) ∧ μπ ∈ Cand ∧ (∀ μ ∈ Cand, mean μ Rt ≤ mean μπ Rt) ∧
    mean μπ R < mean μref R

section Moments

variable {μ : X → ℝ}

/-- A standardized function has mean zero. -/
theorem mean_standardized (hμ : IsProbabilityVector μ) (f : X → ℝ) :
    mean μ (standardized μ f) = 0 := by
  have h : ∑ x, μ x * (f x - mean μ f) = 0 := by
    rw [show ∑ x, μ x * (f x - mean μ f) = (∑ x, μ x * f x) - (∑ x, μ x) * mean μ f by
      rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring, hμ.2]
    simp [mean]
  have : mean μ (standardized μ f) = (∑ x, μ x * (f x - mean μ f)) / stdDev μ f := by
    rw [sum_div]
    exact sum_congr rfl fun x _ => by simp only [standardized]; ring
  rw [this, h, zero_div]

/-- A standardized function has variance one, so second moment one. -/
theorem mean_standardized_sq {f : X → ℝ} (hf : 0 < variance μ f) :
    mean μ (fun x => standardized μ f x ^ 2) = 1 := by
  have hsq : stdDev μ f ^ 2 = variance μ f := Real.sq_sqrt hf.le
  have : mean μ (fun x => standardized μ f x ^ 2) = variance μ f / stdDev μ f ^ 2 := by
    rw [variance]
    conv_rhs => rw [mean, sum_div]
    exact sum_congr rfl fun x _ => by simp only [standardized]; ring
  rw [this, hsq, div_self hf.ne']

/-- **Cauchy-Schwarz, chi-squared form.** If `μπ` vanishes wherever `μref` does, then for any
function `W`, `(∑ₓ (μπ x - μref x) W x)² ≤ (∑ₓ μref x W x²) · χ²(μπ ‖ μref)`. -/
theorem sq_sum_le_chiSq {μref μπ : X → ℝ} (hμref : ∀ x, 0 ≤ μref x)
    (hac : ∀ x, μref x = 0 → μπ x = 0) (W : X → ℝ) :
    (∑ x, (μπ x - μref x) * W x) ^ 2 ≤ (∑ x, μref x * W x ^ 2) * chiSq μπ μref := by
  have key := Finset.sum_mul_sq_le_sq_mul_sq univ (fun x => √(μref x) * W x)
    (fun x => (μπ x - μref x) / √(μref x))
  have hprod : ∀ x, √(μref x) * W x * ((μπ x - μref x) / √(μref x)) = (μπ x - μref x) * W x := by
    intro x
    rcases (hμref x).lt_or_eq with h | h
    · have := Real.sqrt_pos.2 h
      field_simp
    · simp [← h, hac x h.symm]
  have hf : ∀ x, (√(μref x) * W x) ^ 2 = μref x * W x ^ 2 := fun x => by
    rw [mul_pow, Real.sq_sqrt (hμref x)]
  have hg : ∀ x, ((μπ x - μref x) / √(μref x)) ^ 2 = (μπ x - μref x) ^ 2 / μref x := fun x => by
    rw [div_pow, Real.sq_sqrt (hμref x)]
  simpa only [hprod, hf, hg, chiSq] using key

end Moments

/-- The gain of `μπ` over `μref` along a standardized function is the standardized return gain:
`∑ₓ (μπ x - μref x) Z(x) = (J(π) - J(ref)) / σ`. -/
theorem sum_diff_standardized {μref μπ : X → ℝ} (hμref : IsProbabilityVector μref)
    (hπ : IsProbabilityVector μπ) (f : X → ℝ) :
    ∑ x, (μπ x - μref x) * standardized μref f x =
      (mean μπ f - mean μref f) / stdDev μref f := by
  set m := mean μref f with hm
  have h : ∑ x, (μπ x - μref x) * (f x - m) = mean μπ f - mean μref f := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, mean, ← sum_mul, hπ.2, hμref.2]
    ring
  rw [← h, sum_div]
  exact sum_congr rfl fun x _ => by simp only [standardized]; ring

/-- **Theorem 5.1** (Laidlaw et al. 2024). Let `Rt` be an `r`-correlated proxy for `R` with
respect to the reference occupancy measure `μref`. For any policy with occupancy measure `μπ`
absolutely continuous with respect to `μref`,

`(J(π, R) - J(ref, R)) / σ_R ≥
  (1/r) · ((J(π, Rt) - J(ref, Rt)) / σ_Rt - √((1 - r²) χ²(μπ ‖ μref)))`.

The true gain is at least the proxy gain minus a penalty that grows with the chi-squared
distance of the occupancy measures. -/
theorem theorem5_1 {μref μπ R Rt : X → ℝ} {r : ℝ} (hc : IsCorrelatedProxy μref R Rt r)
    (hπ : IsProbabilityVector μπ) (hac : ∀ x, μref x = 0 → μπ x = 0) :
    (1 / r) * ((mean μπ Rt - mean μref Rt) / stdDev μref Rt -
        √((1 - r ^ 2) * chiSq μπ μref)) ≤
      (mean μπ R - mean μref R) / stdDev μref R := by
  set σR := stdDev μref R
  set σT := stdDev μref Rt
  have hA := sum_diff_standardized hc.isProb hπ R
  have hB := sum_diff_standardized hc.isProb hπ Rt
  set Z := standardized μref R with hZ
  set Zt := standardized μref Rt with hZt
  have hW2 : ∑ x, μref x * (Zt x - r * Z x) ^ 2 = 1 - r ^ 2 := by
    have e1 : ∑ x, μref x * Zt x ^ 2 = 1 := mean_standardized_sq hc.varProxy_pos
    have e2 : ∑ x, μref x * Z x ^ 2 = 1 := mean_standardized_sq hc.var_pos
    have e3 : ∑ x, μref x * (Zt x * Z x) = r := hc.corr
    calc ∑ x, μref x * (Zt x - r * Z x) ^ 2
        = ∑ x, μref x * Zt x ^ 2 - 2 * r * ∑ x, μref x * (Zt x * Z x) +
            r ^ 2 * ∑ x, μref x * Z x ^ 2 := by
          simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun x _ => by ring
      _ = 1 - r ^ 2 := by rw [e1, e2, e3]; ring
  have hcs := sq_sum_le_chiSq (μref := μref) (μπ := μπ) hc.isProb.1 hac
    (fun x => Zt x - r * Z x)
  rw [hW2] at hcs
  have hlin : ∑ x, (μπ x - μref x) * (Zt x - r * Z x) =
      (mean μπ Rt - mean μref Rt) / σT - r * ((mean μπ R - mean μref R) / σR) := by
    rw [← hA, ← hB, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  have hS : (mean μπ Rt - mean μref Rt) / σT - r * ((mean μπ R - mean μref R) / σR) ≤
      √((1 - r ^ 2) * chiSq μπ μref) := by
    rw [← hlin]
    exact (le_abs_self _).trans (abs_le_sqrt hcs)
  rw [one_div, inv_mul_le_iff₀ hc.r_pos]
  linarith

end RewardHacking
