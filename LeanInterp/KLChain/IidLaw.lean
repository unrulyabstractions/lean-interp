import LeanInterp.KLChain.Sequential
import LeanInterp.DifferentialTreatment.Product

/-!
# Tensorization of KL divergence as a case of the chain rule

`DifferentialTreatment.klDiv_iidLaw` proves `D(p^⊗n ‖ q^⊗n) = n D(p ‖ q)` for `n` independent
replies. Independent replies are a law of sequences whose kernels ignore the prefix: every reply
is drawn from `p` whatever came before. The chain rule then has `n` equal terms, each `D(p ‖ q)`.
This file derives the tensorization that way. The derivation needs less than the original: only
that `p` has total mass `1` and that `q` puts weight wherever `p` does.

## Main declarations

* `DifferentialTreatment.seqLaw_const_eq_iidLaw`: constant kernels give the product law.
* `DifferentialTreatment.klDiv_iidLaw_of_absCont`: tensorization from the chain rule, for
  `p ≪ q`.
* `DifferentialTreatment.klDiv_iidLaw_via_chainRule`: the original statement, reproved.
-/

namespace LeanInterp.DifferentialTreatment

open Finset LeanInterp.KLChain

variable {Y : Type*} [Fintype Y]

omit [Fintype Y] in
/-- **Independent replies are a law of sequences with constant kernels.** If every reply is drawn
from `p` whatever the earlier replies were, the law of `n` replies is the product law `p^⊗n`. -/
theorem seqLaw_const_eq_iidLaw (p : Y → ℝ) :
    ∀ n, seqLaw (fun _ _ => p) n = iidLaw p n
  | 0 => funext fun _ => by simp [iidLaw]
  | n + 1 => funext fun ys => by
    rw [iidLaw, Fin.prod_univ_castSucc, seqLaw, seqLaw_const_eq_iidLaw p n]
    rfl

/-- **KL divergence tensorizes, from the chain rule.** If `p` has total mass `1` and `q` puts weight
wherever `p` does, then `D(p^⊗n ‖ q^⊗n) = n D(p ‖ q)`. Each of the `n` steps of the chain rule
contributes `D(p ‖ q)`, and the prefix laws have total mass `1`. -/
theorem klDiv_iidLaw_of_absCont {p q : Y → ℝ} (hp : ∑ y, p y = 1) (hpq : AbsCont p q) (n : ℕ) :
    klDiv (iidLaw p n) (iidLaw q n) = n * klDiv p q := by
  have chain := klDiv_seqLaw (P := fun _ _ => p) (Q := fun _ _ => q) (fun _ _ => hp)
    (fun _ _ => hpq) n
  rw [seqLaw_const_eq_iidLaw, seqLaw_const_eq_iidLaw] at chain
  rw [chain]
  simp only [← sum_mul, sum_seqLaw (K := fun _ _ => p) (fun _ _ => hp), one_mul, sum_const,
    card_range, nsmul_eq_mul]

/-- **The original tensorization, reproved by the chain rule**: `D(p^⊗n ‖ q^⊗n) = n D(p ‖ q)` for a
probability vector `p` and `q > 0`, the hypotheses of `klDiv_iidLaw`. -/
theorem klDiv_iidLaw_via_chainRule {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : ∀ y, 0 < q y) (n : ℕ) : klDiv (iidLaw p n) (iidLaw q n) = n * klDiv p q :=
  klDiv_iidLaw_of_absCont hp.2 (absCont_of_ne_zero fun y => (hq y).ne') n

/-- **Sanity check: the absolutely continuous version covers a reference law without full
support.** The reference `q = (1/2, 1/2, 0)` vanishes on the third reply, and `p = (1/4, 3/4, 0)`
vanishes there too. So `klDiv_iidLaw_of_absCont` applies, while `klDiv_iidLaw` needs `q > 0` and
does not. -/
theorem klDiv_iidLaw_of_absCont_nondegenerate :
    ∑ y, (![1/4, 3/4, 0] : Fin 3 → ℝ) y = 1 ∧
      AbsCont (![1/4, 3/4, 0] : Fin 3 → ℝ) ![1/2, 1/2, 0] ∧
      ¬ (∀ y, 0 < (![1/2, 1/2, 0] : Fin 3 → ℝ) y) := by
  refine ⟨by simp [Fin.sum_univ_three]; norm_num, fun a h => by fin_cases a <;> simp_all,
    fun h => by simpa using h 2⟩

end LeanInterp.DifferentialTreatment
