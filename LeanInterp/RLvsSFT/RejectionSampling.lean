import LeanInterp.RLvsSFT.SFT
import LeanInterp.RLvsSFT.Limit

/-!
# Rejection sampling is the KL projection of the base onto the success set

Rejection sampling draws from the base model `π₀` and keeps a draw only when it lands in a success
set `S`. Its output law is `π₀` conditioned on `S`. Among all laws that put all their mass on `S`
and stay absolutely continuous with respect to `π₀`, this law has the least divergence
`KL(μ ‖ π₀)`, the value is `−ln π₀(S)`, and no other law attains it. This is the
**information projection** of `π₀` onto the laws carried by `S`, Lemma A.1 of Shenfeld et al.
(*RL's Razor*, arXiv 2509.04259); laws that are not absolutely continuous have infinite true KL
divergence (`klDivTop`).

The KL price `−ln π₀(S)` is the binary price `kl(1 ‖ π₀(S))` of `KLChain.binaryKL_isLeast`. The
conditioned law is also the unregularized limit of RL with the binary reward `1_S`
(`argmaxCond_indicator`), so rejection sampling, the limit of RL with a verifier reward and the
KL projection are one law.

## Main declarations

* `conditionOn`: `π₀` conditioned on `S`.
* `klDiv_eq_klDiv_conditionOn_sub`: for `μ` carried by `S`,
  `KL(μ ‖ π₀) = KL(μ ‖ π₀(· | S)) − ln π₀(S)`.
* `rejectionSampling_isUniqueMinimizer`: the conditioned law is the unique KL projection.
* `argmaxCond_indicator`: it is the RL limit with the binary reward.
* `rejectionSampling_sanity`: a base without full support.
-/

namespace LeanInterp.RLvsSFT

open Finset Real LeanInterp LeanInterp.RLForLLM LeanInterp.KLChain LeanInterp.Bridges

variable {Y : Type*} [Fintype Y] {ref : Y → ℝ} {S : Finset Y}

open scoped Classical in
/-- **The base conditioned on a success set**: `π₀(y) / π₀(S)` on `S`, and `0` off `S`. It is the
output law of rejection sampling. -/
noncomputable def conditionOn (ref : Y → ℝ) (S : Finset Y) (y : Y) : ℝ :=
  if y ∈ S then ref y / successMass ref S else 0

/-- The conditioned law is a probability vector when `S` has positive base probability. -/
theorem conditionOn_isProbabilityVector (href : IsProbabilityVector ref)
    (hS : 0 < successMass ref S) : IsProbabilityVector (conditionOn ref S) := by
  classical
  refine ⟨fun y => ?_, ?_⟩
  · unfold conditionOn
    split_ifs
    exacts [div_nonneg (href.1 y) hS.le, le_rfl]
  · simp only [conditionOn, ← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div]
    exact div_self hS.ne'

omit [Fintype Y] in
/-- The conditioned law vanishes off `S` and where the base vanishes. -/
theorem conditionOn_eq_zero_iff (hS : 0 < successMass ref S) (y : Y) :
    conditionOn ref S y = 0 ↔ y ∉ S ∨ ref y = 0 := by
  classical
  unfold conditionOn
  split_ifs with hy
  · rw [div_eq_zero_iff, or_iff_left hS.ne']
    simp [hy]
  · simp [hy]

/-- **The KL divergence splits for a law carried by `S`**:
`KL(μ ‖ π₀) = KL(μ ‖ π₀(· | S)) − ln π₀(S)`. -/
theorem klDiv_eq_klDiv_conditionOn_sub (href : IsProbabilityVector ref)
    (hS : 0 < successMass ref S) {μ : Y → ℝ} (hμ : IsProbabilityVector μ)
    (hμS : ∀ y, y ∉ S → μ y = 0) (hμr : AbsCont μ ref) :
    klDiv μ ref = klDiv μ (conditionOn ref S) - log (successMass ref S) := by
  classical
  have term : ∀ y, μ y * log (μ y / ref y) =
      μ y * log (μ y / conditionOn ref S y) - log (successMass ref S) * μ y := fun y => by
    by_cases hy : μ y = 0
    · simp [hy]
    · have hyS : y ∈ S := by_contra fun h => hy (hμS y h)
      have hr : ref y ≠ 0 := fun h => hy (hμr y h)
      have hμpos : 0 < μ y := (hμ.1 y).lt_of_ne (Ne.symm hy)
      have hrpos : 0 < ref y := (href.1 y).lt_of_ne (Ne.symm hr)
      simp only [conditionOn, hyS, ↓reduceIte]
      rw [log_div hμpos.ne' hrpos.ne', log_div hμpos.ne' (div_pos hrpos hS).ne',
        log_div hrpos.ne' hS.ne']
      ring
  simp only [klDiv, term, sum_sub_distrib, ← mul_sum, hμ.2, mul_one]

/-- **Rejection sampling is the unique KL projection onto the success set.** Let `π₀` be a
probability vector and `S` a set of positive base probability. The conditioned law
`π₀(· | S)` is a probability vector carried by `S` and absolutely continuous with respect to
`π₀`, with `KL(π₀(· | S) ‖ π₀) = −ln π₀(S)`. Every other such law `μ` has
`KL(μ ‖ π₀) ≥ −ln π₀(S)`, with equality only at `μ = π₀(· | S)`. -/
theorem rejectionSampling_isUniqueMinimizer (href : IsProbabilityVector ref)
    (hS : 0 < successMass ref S) :
    IsProbabilityVector (conditionOn ref S) ∧ (∀ y, y ∉ S → conditionOn ref S y = 0) ∧
    AbsCont (conditionOn ref S) ref ∧ klDiv (conditionOn ref S) ref = -log (successMass ref S) ∧
    ∀ μ, IsProbabilityVector μ → (∀ y, y ∉ S → μ y = 0) → AbsCont μ ref →
      -log (successMass ref S) ≤ klDiv μ ref ∧
      (klDiv μ ref = -log (successMass ref S) ↔ μ = conditionOn ref S) := by
  have hc := conditionOn_isProbabilityVector href hS
  have hcS : ∀ y, y ∉ S → conditionOn ref S y = 0 := fun y hy =>
    (conditionOn_eq_zero_iff hS y).2 (Or.inl hy)
  have hcr : AbsCont (conditionOn ref S) ref := fun y hy =>
    (conditionOn_eq_zero_iff hS y).2 (Or.inr hy)
  have hμc : ∀ μ, (∀ y, y ∉ S → μ y = 0) → AbsCont μ ref → AbsCont μ (conditionOn ref S) :=
    fun μ hμS hμr y hy => by
      rcases (conditionOn_eq_zero_iff hS y).1 hy with h | h
      exacts [hμS y h, hμr y h]
  refine ⟨hc, hcS, hcr, ?_, fun μ hμ hμS hμr => ?_⟩
  · rw [klDiv_eq_klDiv_conditionOn_sub href hS hc hcS hcr, klDiv_self, zero_sub]
  · rw [klDiv_eq_klDiv_conditionOn_sub href hS hμ hμS hμr]
    refine ⟨by linarith [klDiv_nonneg_of_absCont hμ hc (hμc μ hμS hμr)], ?_⟩
    rw [← klDiv_eq_zero_iff_of_absCont hμ hc (hμc μ hμS hμr)]
    constructor <;> intro h <;> linarith

open scoped Classical in
/-- **Rejection sampling is the RL limit with a binary reward.** With the reward `1_S` and a set
`S` that meets the base support, the unregularized RL limit `argmaxCond` of `RLvsSFT.Limit` is the
conditioned law. -/
theorem argmaxCond_indicator (ref : Y → ℝ) (S : Finset Y) :
    argmaxCond ref (fun y => if y ∈ S then 1 else 0) 1 = conditionOn ref S := by
  have hmass : argmaxMass ref (fun y => if y ∈ S then (1 : ℝ) else 0) 1 = successMass ref S := by
    simp only [argmaxMass, successMass]
    rw [← sum_filter]
    congr 1
    ext y
    by_cases hy : y ∈ S <;> simp [hy]
  funext y
  simp only [argmaxCond, conditionOn, hmass]
  by_cases hy : y ∈ S <;> simp [hy]

/-- **Sanity check: a base without full support.** For the base `(1/2, 1/2, 0)` and the success
set `{1, 2}`, the success probability is `1/2`. Rejection sampling returns the point mass on `1`,
at KL price `ln 2`, and the missing output `2` stays at zero. -/
theorem rejectionSampling_sanity :
    successMass halfHalfZero {1, 2} = 1 / 2 ∧
    conditionOn halfHalfZero {1, 2} = ![0, 1, 0] ∧
    klDiv (conditionOn halfHalfZero {1, 2}) halfHalfZero = log 2 := by
  have hmass : successMass halfHalfZero {1, 2} = 1 / 2 := by
    simp [successMass, halfHalfZero]
  have hS : 0 < successMass halfHalfZero {1, 2} := by rw [hmass]; norm_num
  refine ⟨hmass, ?_, ?_⟩
  · funext y
    simp only [conditionOn, hmass]
    fin_cases y <;> norm_num [halfHalfZero]
  · rw [(rejectionSampling_isUniqueMinimizer halfHalfZero_isProbabilityVector hS).2.2.2.1, hmass,
      one_div, log_inv, neg_neg]

end LeanInterp.RLvsSFT
