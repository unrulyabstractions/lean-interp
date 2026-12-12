import LeanInterp.KLChain.TwoStage
import LeanInterp.BehaviorDynamics.Pinsker

/-!
# Pinsker's inequality under absolute continuity

`BehaviorDynamics.pinsker_finite` proves `2 TV(q, p)² ≤ D(q ‖ p)` for a reference law `p` of full
support. A law of whole runs rarely has full support: a run that a deterministic agent would never
produce has probability `0` under every configuration. What the inequality really needs is that
`q` puts no weight where `p` puts none, `q ≪ p`. We restrict both laws to the support of `p`,
where `p` is positive, and apply the full-support version there. Nothing is lost: off the
support both laws vanish, so neither the divergence nor the total variation changes.

## Main declarations

* `KLChain.sum_support_eq`: a sum that vanishes off the support of `p` is a sum over the support.
* `KLChain.pinsker_of_absCont`: Pinsker's inequality for `q ≪ p`.
* `KLChain.abs_expect_sub_le_sqrt_of_absCont`: the gap in means of a `[0, 1]` score is at most
  `√(D(q ‖ p) / 2)` for `q ≪ p`.
-/

namespace LeanInterp.KLChain

open Finset Real LeanInterp

variable {A : Type*} [Fintype A]

/-- **A sum over the support.** If `f` vanishes wherever `p` does, its sum over all outcomes equals
its sum over the outcomes `a` with `p a ≠ 0`. -/
theorem sum_support_eq (p f : A → ℝ) (hf : ∀ a, p a = 0 → f a = 0) :
    ∑ a : {a // p a ≠ 0}, f a = ∑ a, f a := by
  classical
  rw [← sum_subtype (univ.filter fun a => p a ≠ 0) (by simp)]
  exact sum_filter_of_ne fun a _ hfa h => hfa (hf a h)

/-- **Pinsker's inequality for `q ≪ p`**: `2 TV(q, p)² ≤ D(q ‖ p)` for probability vectors `p` and
`q` such that `q` vanishes wherever `p` does. -/
theorem pinsker_of_absCont {p q : A → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hqp : AbsCont q p) :
    2 * (totalVariationDist q p) ^ 2 ≤ klDiv q p := by
  let p' : {a // p a ≠ 0} → ℝ := fun a => p a
  let q' : {a // p a ≠ 0} → ℝ := fun a => q a
  have hp' : IsProbabilityVector p' :=
    ⟨fun a => hp.1 a, (sum_support_eq p p fun _ h => h).trans hp.2⟩
  have hq' : IsProbabilityVector q' :=
    ⟨fun a => hq.1 a, (sum_support_eq p q hqp).trans hq.2⟩
  have hpos : ∀ a, 0 < p' a := fun a => (hp.1 a).lt_of_ne (Ne.symm a.property)
  have kl : klDiv q' p' = klDiv q p :=
    sum_support_eq p (fun a => q a * Real.log (q a / p a)) fun a h => by rw [hqp a h, zero_mul]
  have tv : totalVariationDist q' p' = totalVariationDist q p := by
    rw [totalVariationDist, totalVariationDist,
      sum_support_eq p (fun a => |q a - p a|) fun a h => by rw [hqp a h, h, sub_zero, abs_zero]]
  rw [← kl, ← tv]
  exact pinsker_finite hp' hq' hpos

/-- **KL divergence bounds the gap in means, for `q ≪ p`.** For probability vectors with `q`
vanishing wherever `p` does, and a score `b` with values in `[0, 1]`,
`|E_q b - E_p b| ≤ √(D(q ‖ p) / 2)`. This is `BehaviorDynamics.abs_expect_sub_le_sqrt` without
the full support of `p`. -/
theorem abs_expect_sub_le_sqrt_of_absCont {p q : A → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hqp : AbsCont q p) {b : A → ℝ} (hb0 : ∀ a, 0 ≤ b a)
    (hb1 : ∀ a, b a ≤ 1) :
    |∑ a, q a * b a - ∑ a, p a * b a| ≤ √(klDiv q p / 2) := by
  refine (abs_expect_sub_le_tv hp hq hb0 hb1).trans ?_
  have pinsker := pinsker_of_absCont hp hq hqp
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))

/-- **Sanity check: the support may be smaller than the whole space.** The reference law
`p = (1/2, 1/2, 0)` has no full support, `q = (1/4, 3/4, 0)` vanishes where `p` does, and the
score `b = (0, 1, 1)` separates their means. So `abs_expect_sub_le_sqrt_of_absCont` applies where
the full-support version does not. -/
theorem absCont_pinsker_nondegenerate :
    IsProbabilityVector (![1/2, 1/2, 0] : Fin 3 → ℝ) ∧
      IsProbabilityVector (![1/4, 3/4, 0] : Fin 3 → ℝ) ∧
      AbsCont (![1/4, 3/4, 0] : Fin 3 → ℝ) ![1/2, 1/2, 0] ∧
      ¬ (∀ a, 0 < (![1/2, 1/2, 0] : Fin 3 → ℝ) a) ∧
      0 < |∑ a, (![1/4, 3/4, 0] : Fin 3 → ℝ) a * (![0, 1, 1] : Fin 3 → ℝ) a -
        ∑ a, (![1/2, 1/2, 0] : Fin 3 → ℝ) a * (![0, 1, 1] : Fin 3 → ℝ) a| := by
  refine ⟨⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩,
    ⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩,
    fun a h => by fin_cases a <;> simp_all, fun h => by simpa using h 2, ?_⟩
  simp [Fin.sum_univ_three]
  norm_num

end LeanInterp.KLChain
