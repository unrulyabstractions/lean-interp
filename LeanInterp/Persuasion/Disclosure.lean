import LeanInterp.Persuasion.ConcaveClosure

/-!
# No disclosure, full disclosure, and Remark 1 (Kamenica and Gentzkow 2011, Sections II and III)

Two signals are benchmarks. **No disclosure** sends one realization, so Receiver keeps the prior.
**Full disclosure** reveals the state, so each posterior is a point mass `δ_ω`.

* **Remark 1, first part.** If `v̂` is concave, Sender does not benefit from persuasion for any
  prior (`Game.not_benefits_of_concaveOn`). Every signal's value is at most `v̂(μ₀)`
  (`Game.signalValue_le_of_concaveOn`). So no disclosure is optimal (Section III).
* **Section III, convex case.** If `v̂` is convex, full disclosure is optimal
  (`Game.signalValue_le_fullDisclosure`).

The second part of Remark 1 (convex and not concave implies a benefit at every prior) is not
formalized here.

## Main declarations

* `pointBelief`: the point mass `δ_ω`.
* `fullDisclosure`, `expect_induced_fullDisclosure`: the fully revealing signal and its value
  `∑_ω μ₀(ω) f(δ_ω)`.
* `Game.signalValue_le_of_concaveOn`, `Game.not_benefits_of_concaveOn`: Remark 1, first part.
* `Game.signalValue_le_fullDisclosure`: full disclosure is optimal for a convex `v̂`.
-/

namespace LeanInterp.Persuasion

open Finset

universe u

section

variable {Ω : Type u} [Fintype Ω] [DecidableEq Ω]

/-- **The point mass** `δ_ω`: the belief that is certain the state is `ω`. -/
def pointBelief (ω : Ω) : Ω → ℝ := fun ω' => if ω' = ω then 1 else 0

/-- A point mass is a belief. -/
theorem pointBelief_isBelief (ω : Ω) : IsBelief (pointBelief ω) := by
  refine ⟨fun ω' => ?_, ?_⟩
  · unfold pointBelief
    split_ifs <;> norm_num
  · simp only [pointBelief, sum_ite_eq', mem_univ, ite_true]

/-- Every belief is the mixture `∑_ω μ(ω) δ_ω` of point masses. -/
theorem sum_smul_pointBelief (μ : Ω → ℝ) : ∑ ω, μ ω • pointBelief ω = μ := by
  funext ω'
  simp only [Finset.sum_apply, Pi.smul_apply, pointBelief, smul_eq_mul, mul_ite, mul_one,
    mul_zero, sum_ite_eq, mem_univ, ite_true]

/-- **Full disclosure.** The realization is the state itself: `π(s | ω) = 1[s = ω]`. -/
def fullDisclosure : Signal Ω Ω where
  prob ω s := if s = ω then 1 else 0
  nonneg ω s := by split_ifs <;> norm_num
  sum_eq_one ω := by simp only [sum_ite_eq', mem_univ, ite_true]

variable {μ₀ : Ω → ℝ}

/-- Under full disclosure, realization `s` has the prior probability of state `s`. -/
theorem signalProb_fullDisclosure (s : Ω) : signalProb μ₀ fullDisclosure s = μ₀ s := by
  simp only [signalProb, fullDisclosure, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
    ite_true]

/-- Under full disclosure, a realization of positive probability reveals its state. -/
theorem posterior_fullDisclosure {s : Ω} (hs : 0 < μ₀ s) :
    posterior μ₀ fullDisclosure s = pointBelief s := by
  funext ω
  rw [posterior, signalProb_fullDisclosure]
  simp only [fullDisclosure, pointBelief]
  by_cases h : ω = s
  · subst h
    simp only [ite_true, one_mul, div_self hs.ne']
  · simp only [Ne.symm h, h, ite_false, zero_mul, zero_div]

/-- **The value of full disclosure**: `E_τ f = ∑_ω μ₀(ω) f(δ_ω)`. -/
theorem expect_induced_fullDisclosure (hμ : ∀ ω, 0 ≤ μ₀ ω) (f : (Ω → ℝ) → ℝ) :
    expect (induced μ₀ fullDisclosure) f = ∑ ω, μ₀ ω * f (pointBelief ω) := by
  rw [expect_induced]
  refine sum_congr rfl fun s _ => ?_
  rw [signalProb_fullDisclosure]
  rcases (hμ s).lt_or_eq with hpos | hzero
  · rw [posterior_fullDisclosure hpos]
  · rw [← hzero, zero_mul, zero_mul]

end

/-! ### Concave and convex `v̂` -/

namespace Game

variable {Ω A : Type} [Fintype Ω] [Fintype A] [Nonempty A] (G : Game Ω A) {μ₀ : Ω → ℝ}

/-- **No disclosure is optimal for a concave `v̂`** (Section III). If `v̂` is concave on beliefs,
no signal's value exceeds `v̂(μ₀)`: by Jensen's inequality the concave closure is `v̂` itself. -/
theorem signalValue_le_of_concaveOn (hconc : ConcaveOn ℝ (beliefs Ω) G.senderValue)
    (hμ : IsBelief μ₀) {S : Type} [Fintype S] (π : Signal Ω S) :
    G.signalValue μ₀ π ≤ G.senderValue μ₀ :=
  (G.signalValue_le_concaveClosure hμ π).trans
    (concaveClosure_le hconc (fun _ _ => le_rfl) hμ)

/-- **Remark 1, first part.** If `v̂` is concave, Sender does not benefit from persuasion, for
any prior. -/
theorem not_benefits_of_concaveOn (hconc : ConcaveOn ℝ (beliefs Ω) G.senderValue)
    (hμ : IsBelief μ₀) : ¬ G.BenefitsFromPersuasion μ₀ := by
  rintro ⟨S, _, π, hπ⟩
  exact absurd (G.signalValue_le_of_concaveOn hconc hμ π) (not_le.2 hπ)

/-- **Full disclosure is optimal for a convex `v̂`** (Section III). Each posterior `ν` mixes the
point masses with weights `ν(ω)`, so convexity gives `v̂(ν) ≤ ∑_ω ν(ω) v̂(δ_ω)`. Averaging over
posteriors and using Bayes plausibility bounds every signal's value by the value of full
disclosure. -/
theorem signalValue_le_fullDisclosure [DecidableEq Ω]
    (hconv : ConvexOn ℝ (beliefs Ω) G.senderValue) (hμ : IsBelief μ₀) {S : Type} [Fintype S]
    (π : Signal Ω S) : G.signalValue μ₀ π ≤ G.signalValue μ₀ fullDisclosure := by
  rw [G.signalValue_eq_expect hμ.1, G.signalValue_eq_expect hμ.1,
    expect_induced_fullDisclosure hμ.1]
  have hτ := bayesPlausible_induced (π := π) hμ
  -- Convexity at each posterior of positive weight.
  have hpoint : ∀ ν, IsBelief ν → G.senderValue ν ≤ ∑ ω, ν ω * G.senderValue (pointBelief ω) := by
    intro ν hν
    have h := hconv.map_sum_le (t := univ) (w := ν) (p := pointBelief) (fun ω _ => hν.1 ω) hν.2
      fun ω _ => pointBelief_isBelief ω
    rw [sum_smul_pointBelief] at h
    simpa only [smul_eq_mul] using h
  calc expect (induced μ₀ π) G.senderValue
      ≤ expect (induced μ₀ π) (fun ν => ∑ ω, ν ω * G.senderValue (pointBelief ω)) := by
        rw [expect_eq_sum, expect_eq_sum]
        exact sum_le_sum fun ν hν => mul_le_mul_of_nonneg_left
          (hpoint ν (hτ.1.support_isBelief ν hν)) (hτ.1.nonneg ν)
    _ = ∑ ω, μ₀ ω * G.senderValue (pointBelief ω) := by
        set τ := induced μ₀ π
        have hmean : ∀ ω, μ₀ ω = ∑ ν ∈ τ.support, τ ν * ν ω := fun ω => by
          rw [← mean_apply, hτ.2]
        rw [expect_eq_sum]
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun ω _ => ?_
        rw [hmean ω, sum_mul]
        exact sum_congr rfl fun ν _ => by ring

end Game

end LeanInterp.Persuasion
