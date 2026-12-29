import LeanInterp.DifferentialTreatment.Behavior

/-!
# Averages of reply laws, empirical laws and rate gaps (CDT paper, Section 3 and Eq. 3)

The files on discovery compare a group with the rest. They meet the same four notions in different
settings. This file defines each of them once.

* **The average law** (`averageLaw`). Several members each have a reply law and a weight. Their
  average law is the weighted average of the reply laws. A member can be a prompt or a group. The
  law of a group is the average over its prompts. The law of the rest of a group is an average over
  the other groups.
* **Two averages for the rest of a group.** With the **equal average** (`equalRest`) every other
  group counts the same, as in Eq. 3. To **pool** the prompts of the other groups means to weight
  each group by the mass of its prompts, as in Eq. 1. The two agree when all groups have the same
  mass. In these files "pooled" always refers to the weights by mass.
* **The empirical law** of finitely many replies (`sampleLaw`): the share of the replies that equal
  each possible reply.
* **The rate gap** (`rateGap`): the rates of all axes under one law minus those under another.

## Who uses these definitions

* `JointDiscovery.lean`: `groupLaw`, `restLaw` and `groupMass`, for groups given as sets of prompts
  inside a `Grouping`.
* `UniformDiscovery.lean`: `equalRest`, for groups given as labels inside a `Split`.
* `ConsistentDiscoveryDivergence.lean`: `peerLaw`, the equal average over a chosen set of peers.
* `GroupSearch.lean`: `mass`, for groups given as sets of prompts without a grouping.

## Main declarations

* `groupMass`, `averageLaw`, `averageLaw_one`, `averageLaw_isProbabilityVector`,
  `axisMean_averageLaw`.
* `equalRest`, `equalRest_apply`, `sampleLaw`, `rateGap`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {A Y : Type*}

/-- The **mass** of a set of members under the weights `μ`: the sum of their weights. The members
are prompts in most uses. -/
def groupMass (μ : A → ℝ) (S : Finset A) : ℝ := ∑ x ∈ S, μ x

/-- The **average law** of the members of `S`, with weights `μ`: the average of the laws `law x`. If
every member is a prompt, it is the law of the reply to a prompt drawn from `μ` restricted to `S`.
-/
noncomputable def averageLaw (μ : A → ℝ) (law : A → Y → ℝ) (S : Finset A) (y : Y) : ℝ :=
  (∑ x ∈ S, μ x * law x y) / groupMass μ S

/-- With equal weights the average law is the plain average. -/
theorem averageLaw_one (law : A → Y → ℝ) (S : Finset A) (y : Y) :
    averageLaw (fun _ => 1) law S y = (∑ x ∈ S, law x y) / #S := by
  simp only [averageLaw, groupMass, one_mul, sum_const, nsmul_eq_mul, mul_one]

/-- An average of probability vectors is a probability vector, when no weight is negative and the
total weight is positive. -/
theorem averageLaw_isProbabilityVector [Fintype Y] {μ : A → ℝ} {law : A → Y → ℝ} {S : Finset A}
    (weights : ∀ x ∈ S, 0 ≤ μ x) (total : 0 < groupMass μ S)
    (laws : ∀ x ∈ S, IsProbabilityVector (law x)) : IsProbabilityVector (averageLaw μ law S) := by
  refine ⟨fun y => div_nonneg (sum_nonneg fun x hx => mul_nonneg (weights x hx) ((laws x hx).1 y))
    total.le, ?_⟩
  simp only [averageLaw]
  rw [← sum_div, sum_comm]
  simp only [← mul_sum]
  rw [sum_congr rfl fun x hx => by rw [(laws x hx).2, mul_one]]
  exact div_self total.ne'

/-- The rate of an axis under an average law is the average of the rates. -/
theorem axisMean_averageLaw [Fintype Y] {K : ℕ} (Λ : Characterization Y K) (μ : A → ℝ)
    (law : A → Y → ℝ) (S : Finset A) (j : Fin K) :
    axisMean Λ (averageLaw μ law S) j = (∑ x ∈ S, μ x * axisMean Λ (law x) j) / groupMass μ S := by
  simp only [axisMean, averageLaw, mul_sum]
  rw [sum_comm, sum_div]
  exact sum_congr rfl fun y _ => by rw [div_mul_eq_mul_div, sum_mul]; simp only [mul_assoc]

/-- The **equal average of the other groups**: the law of the rest of `U` in the grouping `𝒰`, where
every other group counts the same, as in Eq. 3. Groups are labels here. -/
noncomputable def equalRest [DecidableEq A] (𝒰 : Finset A) (U : A) (law : A → Y → ℝ) : Y → ℝ :=
  averageLaw (fun _ => 1) law (𝒰.erase U)

/-- For a group `U` of the grouping `𝒰`, the equal average divides by the number of other groups. -/
theorem equalRest_apply [DecidableEq A] {𝒰 : Finset A} {U : A} (hU : U ∈ 𝒰) (law : A → Y → ℝ)
    (y : Y) : equalRest 𝒰 U law y = (1 / ((#𝒰 : ℝ) - 1)) * ∑ V ∈ 𝒰.erase U, law V y := by
  rw [equalRest, averageLaw_one, card_erase_of_mem hU, Nat.cast_sub (card_pos.2 ⟨U, hU⟩),
    Nat.cast_one]
  ring

/-- The **empirical law** of `n` replies: the share of the replies that equal `y`. -/
noncomputable def sampleLaw [DecidableEq Y] {n : ℕ} (replies : Fin n → Y) (y : Y) : ℝ :=
  (∑ k, if replies k = y then 1 else 0) / n

/-- The **rate gap** between two reply laws, one entry per axis: entry `j` is the rate of behavior
`j` under `p` minus its rate under `q`. -/
def rateGap [Fintype Y] {K : ℕ} (Λ : Characterization Y K) (p q : Y → ℝ) : Fin K → ℝ :=
  axisMean Λ p - axisMean Λ q

end LeanInterp.DifferentialTreatment
