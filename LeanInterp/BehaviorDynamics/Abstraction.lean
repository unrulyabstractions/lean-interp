import LeanInterp.BehaviorDynamics.Pinsker

/-!
# Interpretability bounds on alteration

Theorem 5 of the behavior-dynamics program. An interpretability claim says a low-level model
(say, a network's activations) is summarized by a high-level model (say, an algorithm) through an
**abstraction map** `τ` from low-level outcomes to high-level outcomes. We read "the summary is
within `ε`" as a total variation bound on the distributions of high-level outcomes.

* `pushforward τ q`: the high-level distribution induced by a low-level distribution `q`.
* `expect_comp_eq_expect_pushforward`: the low-level mean of `b ∘ τ` is the mean of `b` under the
  pushforward.
* `alteration_bound`: if `TV(τ_* q, p) ≤ ε`, then for every behavior `b` on high-level outcomes
  with values in `[0, 1]`, `|E_q[b ∘ τ] - E_p[b]| ≤ ε`.
* `ApproxAbstracts`: a family of low-level interventional distributions is `ε`-abstracted by a
  family of high-level ones, in both directions.
* `reachable_close`: the behavior values reachable by interventions on the low-level model and on
  the high-level model agree up to `ε`, in both directions.
* `alteration_nondegenerate`: a two-outcome example where the bound is attained.

Relation to `CausalAbstraction/Approximate.lean`. Geiger et al. grade an abstraction by a
similarity score between the low-level and high-level outputs under matched interventions
(Definition 41). That is a different measure from total variation, so this file states its bound
in its own terms. We record the link as an analogy, not as a theorem.
-/

namespace LeanInterp.BehaviorDynamics

open Finset LeanInterp

variable {L H : Type*} [Fintype L] [Fintype H] [DecidableEq H]

/-- **The pushforward of a low-level distribution** along an abstraction map `τ`: the mass of a
high-level outcome `h` is the total mass of the low-level outcomes that map to `h`. -/
def pushforward (τ : L → H) (q : L → ℝ) (h : H) : ℝ := ∑ l ∈ univ.filter fun l => τ l = h, q l

/-- The pushforward of a probability vector is a probability vector. -/
theorem pushforward_isProbabilityVector (τ : L → H) {q : L → ℝ} (hq : IsProbabilityVector q) :
    IsProbabilityVector (pushforward τ q) := by
  refine ⟨fun h => sum_nonneg fun l _ => hq.1 l, ?_⟩
  unfold pushforward
  rw [sum_fiberwise univ τ q]
  exact hq.2

/-- **Change of variables.** The low-level mean of `b ∘ τ` equals the mean of `b` under the
pushforward. -/
theorem expect_comp_eq_expect_pushforward (τ : L → H) (q : L → ℝ) (b : H → ℝ) :
    ∑ l, q l * b (τ l) = ∑ h, pushforward τ q h * b h := by
  unfold pushforward
  rw [← sum_fiberwise univ τ fun l => q l * b (τ l)]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun l hl => by rw [(mem_filter.1 hl).2]

/-- **Interpretability bounds alteration** (Theorem 5). If the pushforward of the low-level
distribution `q` is within total variation `ε` of the high-level distribution `p`, then no
behavior `b` on high-level outcomes with values in `[0, 1]` tells the two apart by more than
`ε`: `|E_q[b ∘ τ] - E_p[b]| ≤ ε`. -/
theorem alteration_bound (τ : L → H) {q : L → ℝ} {p : H → ℝ} (hq : IsProbabilityVector q)
    (hp : IsProbabilityVector p) {ε : ℝ} (hε : totalVariationDist (pushforward τ q) p ≤ ε)
    {b : H → ℝ} (hb0 : ∀ h, 0 ≤ b h) (hb1 : ∀ h, b h ≤ 1) :
    |∑ l, q l * b (τ l) - ∑ h, p h * b h| ≤ ε := by
  rw [expect_comp_eq_expect_pushforward]
  exact (abs_expect_sub_le_tv hp (pushforward_isProbabilityVector τ hq) hb0 hb1).trans hε

/-- **`ε`-abstraction of intervention families.** `Qlow` is a set of low-level interventional
distributions and `Qhigh` a set of high-level ones. Every low-level one has a high-level one
within `ε` after pushforward, and every high-level one has a low-level one within `ε`. -/
def ApproxAbstracts (τ : L → H) (Qlow : Set (L → ℝ)) (Qhigh : Set (H → ℝ)) (ε : ℝ) : Prop :=
  (∀ q ∈ Qlow, ∃ p ∈ Qhigh, totalVariationDist (pushforward τ q) p ≤ ε) ∧
    ∀ p ∈ Qhigh, ∃ q ∈ Qlow, totalVariationDist (pushforward τ q) p ≤ ε

/-- **Reachable behaviors agree up to `ε`** (Theorem 5, set form). Suppose the two families of
interventional distributions consist of probability vectors and are `ε`-abstracted. Then every
value of `b ∘ τ` reachable by a low-level intervention lies within `ε` of a value of `b`
reachable by a high-level intervention, and the other way round. -/
theorem reachable_close (τ : L → H) {Qlow : Set (L → ℝ)} {Qhigh : Set (H → ℝ)} {ε : ℝ}
    (hlow : ∀ q ∈ Qlow, IsProbabilityVector q) (hhigh : ∀ p ∈ Qhigh, IsProbabilityVector p)
    (hab : ApproxAbstracts τ Qlow Qhigh ε) {b : H → ℝ} (hb0 : ∀ h, 0 ≤ b h)
    (hb1 : ∀ h, b h ≤ 1) :
    (∀ q ∈ Qlow, ∃ p ∈ Qhigh, |∑ l, q l * b (τ l) - ∑ h, p h * b h| ≤ ε) ∧
      ∀ p ∈ Qhigh, ∃ q ∈ Qlow, |∑ l, q l * b (τ l) - ∑ h, p h * b h| ≤ ε := by
  refine ⟨fun q hq => ?_, fun p hp => ?_⟩
  · obtain ⟨p, hp, hd⟩ := hab.1 q hq
    exact ⟨p, hp, alteration_bound τ (hlow q hq) (hhigh p hp) hd hb0 hb1⟩
  · obtain ⟨q, hq, hd⟩ := hab.2 p hp
    exact ⟨q, hq, alteration_bound τ (hlow q hq) (hhigh p hp) hd hb0 hb1⟩

/-- **The bound is attained, so it is not vacuous.** Four low-level outcomes `Fin 4` map to two
high-level outcomes by parity. The low-level distribution `(1/2, 0, 1/2, 0)` pushes forward to
`(1, 0)`. Against the high-level `(3/4, 1/4)` the total variation is `1/4`, and the behavior
`b = (1, 0)` separates the two means by exactly `1/4`. -/
theorem alteration_nondegenerate :
    ∃ (τ : Fin 4 → Fin 2) (q : Fin 4 → ℝ) (p b : Fin 2 → ℝ),
      IsProbabilityVector q ∧ IsProbabilityVector p ∧ (∀ h, 0 ≤ b h ∧ b h ≤ 1) ∧
      totalVariationDist (pushforward τ q) p = 1 / 4 ∧
      |∑ l, q l * b (τ l) - ∑ h, p h * b h| = 1 / 4 := by
  let τ : Fin 4 → Fin 2 := fun l => if (l : ℕ) % 2 = 0 then 0 else 1
  let q : Fin 4 → ℝ := ![1 / 2, 0, 1 / 2, 0]
  let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let b : Fin 2 → ℝ := ![1, 0]
  have hq : IsProbabilityVector q :=
    ⟨fun l => by fin_cases l <;> norm_num [q], by simp [q, Fin.sum_univ_succ]; norm_num⟩
  have hp : IsProbabilityVector p :=
    ⟨fun l => by fin_cases l <;> norm_num [p], by simp [p, Fin.sum_univ_two]; norm_num⟩
  have hpush : pushforward τ q = ![1, 0] := by
    funext h
    fin_cases h
    · simp [pushforward, τ, q, Fin.sum_univ_succ, Finset.sum_filter]
      norm_num
    · simp [pushforward, τ, q, Fin.sum_univ_succ, Finset.sum_filter]
  refine ⟨τ, q, p, b, hq, hp, fun h => by fin_cases h <;> norm_num [b], ?_, ?_⟩
  · rw [hpush]
    simp [totalVariationDist, p, Fin.sum_univ_two]
    norm_num [abs_of_nonneg, abs_of_nonpos]
  · rw [expect_comp_eq_expect_pushforward, hpush]
    simp [b, p, Fin.sum_univ_two]
    norm_num [abs_of_nonneg, abs_of_nonpos]

end LeanInterp.BehaviorDynamics
