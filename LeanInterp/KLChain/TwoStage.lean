import LeanInterp.Common.Information

/-!
# The chain rule for KL divergence in two stages, and data processing

A two-stage experiment first draws `a` from a law `u`, then draws `b` from a kernel `v(a, ·)`.
Its joint law on pairs is `u(a) v(a, b)`. Compare it with a second experiment built the same way
from `u'` and `v'`. The **chain rule** says that the KL divergence between the two joint laws is
the divergence of the first stage plus the average divergence of the second stage:

`D(u ⊗ v ‖ u' ⊗ v') = D(u ‖ u') + ∑ₐ u(a) D(v(a, ·) ‖ v'(a, ·))`.

Iterating this one step at a time gives the chain rule on sequences (`KLChain.Sequential`).

The repository's `klDiv` uses the convention `ln (p / 0) = 0`, which is false to the true value
`∞`. So every theorem here asks that the second law put weight wherever the first one does:
**absolute continuity**, `AbsCont p q`. Full support of `q` is the special case used elsewhere in
the repository.

The second half proves **data processing**: forgetting part of the outcome can only lower the KL
divergence. The tool is the **log-sum inequality**, Jensen's inequality for the convex function
`klFun` of Mathlib.

## Main declarations

* `KLChain.AbsCont`: absolute continuity of one vector with respect to another.
* `KLChain.mul_mul_log_div_mul`: the logarithm of a product ratio splits in two.
* `KLChain.klDiv_twoStage`: the two-stage chain rule.
* `KLChain.klDiv_comp_equiv`: relabeling the outcomes does not change the divergence.
* `KLChain.sum_mul_log_div_sum_le`: the log-sum inequality.
* `KLChain.klDiv_marginal_le`: a marginal is closer than the joint law.
* `KLChain.klDiv_pushforward_le`: data processing through a stochastic channel.
-/

namespace LeanInterp.KLChain

open Finset Real

/-- **Absolute continuity** `p ≪ q`: wherever `q` vanishes, `p` vanishes too. The repository's
`klDiv p q` is the true KL divergence exactly when this holds. -/
def AbsCont {A : Type*} (p q : A → ℝ) : Prop := ∀ a, q a = 0 → p a = 0

/-- A vector is absolutely continuous with respect to itself. -/
theorem AbsCont.refl {A : Type*} (p : A → ℝ) : AbsCont p p := fun _ h => h

/-- A vector of full support dominates every vector. -/
theorem absCont_of_ne_zero {A : Type*} {p q : A → ℝ} (hq : ∀ a, q a ≠ 0) : AbsCont p q :=
  fun a h => absurd h (hq a)

/-! ### The two-stage chain rule -/

/-- **The logarithm of a ratio of products splits.** If `q₁ = 0` forces `p₁ = 0` and `q₂ = 0`
forces `p₂ = 0`, then
`p₁ p₂ ln (p₁ p₂ / (q₁ q₂)) = p₂ (p₁ ln (p₁ / q₁)) + p₁ (p₂ ln (p₂ / q₂))`.
Where `p₁ p₂ = 0` both sides vanish; elsewhere all four numbers are nonzero. -/
theorem mul_mul_log_div_mul {p₁ p₂ q₁ q₂ : ℝ} (h₁ : q₁ = 0 → p₁ = 0) (h₂ : q₂ = 0 → p₂ = 0) :
    p₁ * p₂ * log (p₁ * p₂ / (q₁ * q₂)) =
      p₂ * (p₁ * log (p₁ / q₁)) + p₁ * (p₂ * log (p₂ / q₂)) := by
  rcases eq_or_ne p₁ 0 with rfl | hp₁
  · simp
  rcases eq_or_ne p₂ 0 with rfl | hp₂
  · simp
  have hq₁ : q₁ ≠ 0 := mt h₁ hp₁
  have hq₂ : q₂ ≠ 0 := mt h₂ hp₂
  rw [mul_div_mul_comm, log_mul (div_ne_zero hp₁ hq₁) (div_ne_zero hp₂ hq₂)]
  ring

variable {α β : Type*} [Fintype α] [Fintype β]

/-- **The chain rule for KL divergence in two stages.** Draw `a` from `u` and then `b` from
`v(a, ·)`, or draw `a` from `u'` and then `b` from `v'(a, ·)`. If each `v(a, ·)` has total mass
`1`, `u ≪ u'` and `v(a, ·) ≪ v'(a, ·)`, then the divergence between the joint laws is
`D(u ‖ u') + ∑ₐ u(a) D(v(a, ·) ‖ v'(a, ·))`. The second law need not be normalized. -/
theorem klDiv_twoStage {u u' : α → ℝ} {v v' : α → β → ℝ} (hv : ∀ a, ∑ b, v a b = 1)
    (hu : AbsCont u u') (hvv : ∀ a, AbsCont (v a) (v' a)) :
    klDiv (fun x : α × β => u x.1 * v x.1 x.2) (fun x => u' x.1 * v' x.1 x.2) =
      klDiv u u' + ∑ a, u a * klDiv (v a) (v' a) := by
  have split : ∀ a b, u a * v a b * log (u a * v a b / (u' a * v' a b)) =
      v a b * (u a * log (u a / u' a)) + u a * (v a b * log (v a b / v' a b)) :=
    fun a b => mul_mul_log_div_mul (hu a) (hvv a b)
  have first : ∀ a, ∑ b, v a b * (u a * log (u a / u' a)) = u a * log (u a / u' a) := fun a => by
    rw [← sum_mul, hv a, one_mul]
  simp only [klDiv, Fintype.sum_prod_type, split, sum_add_distrib, first, ← mul_sum]

/-- **Relabeling the outcomes does not change the KL divergence**: for a bijection `e`,
`D(p ∘ e ‖ q ∘ e) = D(p ‖ q)`. -/
theorem klDiv_comp_equiv (e : α ≃ β) (p q : β → ℝ) :
    klDiv (fun a => p (e a)) (fun a => q (e a)) = klDiv p q :=
  Fintype.sum_equiv e _ _ fun _ => rfl

/-! ### The log-sum inequality and data processing -/

/-- One term of the log-sum inequality through `klFun`: `b klFun(a / b) = a ln (a / b) + b - a`,
also when `b = 0` forces `a = 0`. -/
private theorem mul_klFun_div_of_absCont {a b : ℝ} (hab : b = 0 → a = 0) :
    b * InformationTheory.klFun (a / b) = a * log (a / b) + b - a := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [hab rfl]
  · exact mul_klFun_div hb

/-- **The log-sum inequality.** For `a ≥ 0`, `b ≥ 0` with `b i = 0 → a i = 0`,
`(∑ a) ln (∑ a / ∑ b) ≤ ∑ a ln (a / b)`. It is Jensen's inequality for the convex function
`klFun`, with weights `b / ∑ b`. -/
theorem sum_mul_log_div_sum_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) (hab : ∀ i ∈ s, b i = 0 → a i = 0) :
    (∑ i ∈ s, a i) * log ((∑ i ∈ s, a i) / ∑ i ∈ s, b i) ≤ ∑ i ∈ s, a i * log (a i / b i) := by
  set A := ∑ i ∈ s, a i
  set B := ∑ i ∈ s, b i
  rcases (sum_nonneg hb).eq_or_lt with hB | hB
  · -- No weight at all: every `b i` vanishes, so every `a i` does too.
    have hb0 : ∀ i ∈ s, b i = 0 := (sum_eq_zero_iff_of_nonneg hb).1 hB.symm
    have ha0 : ∀ i ∈ s, a i = 0 := fun i hi => hab i hi (hb0 i hi)
    have hA : A = 0 := sum_eq_zero ha0
    rw [hA, zero_mul]
    exact (sum_eq_zero fun i hi => by rw [ha0 i hi, zero_mul]).ge
  have weights : ∑ i ∈ s, b i / B = 1 := by rw [← sum_div, div_self hB.ne']
  have points : ∑ i ∈ s, (b i / B) • (a i / b i) = A / B := by
    rw [sum_div]
    refine sum_congr rfl fun i hi => ?_
    rcases eq_or_ne (b i) 0 with h | h
    · simp [h, hab i hi h]
    · rw [smul_eq_mul]
      field_simp
  have values : ∑ i ∈ s, (b i / B) • InformationTheory.klFun (a i / b i) =
      (∑ i ∈ s, a i * log (a i / b i) + B - A) / B := by
    have term : ∀ i ∈ s, (b i / B) • InformationTheory.klFun (a i / b i) =
        (a i * log (a i / b i) + b i - a i) / B := fun i hi => by
      rw [smul_eq_mul, div_mul_eq_mul_div, mul_klFun_div_of_absCont (hab i hi)]
    rw [sum_congr rfl term, ← sum_div, sum_sub_distrib, sum_add_distrib]
  have jensen := InformationTheory.convexOn_klFun.map_sum_le
    (fun i hi => div_nonneg (hb i hi) hB.le) weights
    (fun i hi => Set.mem_Ici.2 (div_nonneg (ha i hi) (hb i hi)))
  rw [points, values, InformationTheory.klFun_apply] at jensen
  have scaled := mul_le_mul_of_nonneg_left jensen hB.le
  rw [mul_div_cancel₀ _ hB.ne'] at scaled
  have hB0 : B ≠ 0 := hB.ne'
  have expand : B * (A / B * log (A / B) + 1 - A / B) = A * log (A / B) + B - A := by
    field_simp
  linarith

/-- **A marginal is closer than the joint law** (data processing for a projection). For
nonnegative laws `P ≪ Q` on pairs, forgetting the second coordinate can only lower the KL
divergence: `D(P₁ ‖ Q₁) ≤ D(P ‖ Q)`, where `P₁(a) = ∑_b P(a, b)`. -/
theorem klDiv_marginal_le {P Q : α × β → ℝ} (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (hPQ : AbsCont P Q) :
    klDiv (fun a => ∑ b, P (a, b)) (fun a => ∑ b, Q (a, b)) ≤ klDiv P Q := by
  rw [klDiv, klDiv, Fintype.sum_prod_type]
  exact sum_le_sum fun a _ => sum_mul_log_div_sum_le univ (fun b _ => hP (a, b))
    (fun b _ => hQ (a, b)) fun b _ => hPQ (a, b)

/-- **Data processing through a stochastic channel.** Push two laws `μ ≪ ν` through the same
kernel `k` (each row nonnegative with total mass `1`). The output laws are no further apart than
the inputs: `D(μ k ‖ ν k) ≤ D(μ ‖ ν)`. The proof forms the joint laws of input and output: by the
chain rule their divergence is `D(μ ‖ ν)`, and the output law is their marginal. -/
theorem klDiv_pushforward_le {μ ν : α → ℝ} {k : α → β → ℝ} (hμ : ∀ m, 0 ≤ μ m)
    (hν : ∀ m, 0 ≤ ν m) (hk : ∀ m y, 0 ≤ k m y) (hk1 : ∀ m, ∑ y, k m y = 1)
    (hμν : AbsCont μ ν) :
    klDiv (fun y => ∑ m, μ m * k m y) (fun y => ∑ m, ν m * k m y) ≤ klDiv μ ν := by
  have joint := klDiv_twoStage hk1 hμν fun m => AbsCont.refl (k m)
  simp only [klDiv_self, mul_zero, sum_const_zero, add_zero] at joint
  have swap : klDiv (fun x : β × α => μ x.2 * k x.2 x.1) (fun x => ν x.2 * k x.2 x.1) =
      klDiv (fun x : α × β => μ x.1 * k x.1 x.2) (fun x => ν x.1 * k x.1 x.2) :=
    klDiv_comp_equiv (Equiv.prodComm β α) (fun x : α × β => μ x.1 * k x.1 x.2)
      (fun x => ν x.1 * k x.1 x.2)
  have dominated : AbsCont (fun x : β × α => μ x.2 * k x.2 x.1) (fun x => ν x.2 * k x.2 x.1) :=
    fun x h => by
      change μ x.2 * k x.2 x.1 = 0
      rcases mul_eq_zero.1 h with h | h
      · rw [hμν _ h, zero_mul]
      · rw [h, mul_zero]
  calc klDiv (fun y => ∑ m, μ m * k m y) (fun y => ∑ m, ν m * k m y)
      ≤ klDiv (fun x : β × α => μ x.2 * k x.2 x.1) (fun x => ν x.2 * k x.2 x.1) :=
        klDiv_marginal_le (P := fun x : β × α => μ x.2 * k x.2 x.1)
          (Q := fun x => ν x.2 * k x.2 x.1) (fun x => mul_nonneg (hμ _) (hk _ _))
          (fun x => mul_nonneg (hν _) (hk _ _)) dominated
    _ = klDiv μ ν := swap.trans joint

/-! ### Sanity check -/

/-- **The hypotheses of the two-stage chain rule hold in a case where both terms are positive.**
First stages `(1/4, 3/4)` against `(1/2, 1/2)`; second stages that copy the first draw against a
fair coin. Each `v(a, ·)` has mass `1`, and the second laws have full support. -/
theorem twoStage_hypotheses_nondegenerate :
    let u : Fin 2 → ℝ := ![1/4, 3/4]
    let u' : Fin 2 → ℝ := ![1/2, 1/2]
    let v : Fin 2 → Fin 2 → ℝ := fun a b => if a = b then 1 else 0
    let v' : Fin 2 → Fin 2 → ℝ := fun _ _ => 1/2
    (∀ a, ∑ b, v a b = 1) ∧ AbsCont u u' ∧ (∀ a, AbsCont (v a) (v' a)) ∧
      0 < klDiv u u' ∧ 0 < ∑ a, u a * klDiv (v a) (v' a) := by
  intro u u' v v'
  have hu' : ∀ a, u' a ≠ 0 := fun a => by fin_cases a <;> norm_num [u']
  refine ⟨fun a => by fin_cases a <;> simp [v], absCont_of_ne_zero hu',
    fun a => absCont_of_ne_zero fun b => by norm_num [v'], ?_, ?_⟩
  · have hp : IsProbabilityVector u :=
      ⟨fun a => by fin_cases a <;> norm_num [u], by simp [u, Fin.sum_univ_two]; norm_num⟩
    have hq : ∀ a, 0 < u' a := fun a => by fin_cases a <;> norm_num [u']
    have mass : ∑ a, u a = ∑ a, u' a := by simp [u, u', Fin.sum_univ_two]; norm_num
    refine (klDiv_nonneg hp.1 hq mass).lt_of_ne fun h => ?_
    have := congrFun ((klDiv_eq_zero_iff hp.1 hq mass).1 h.symm) 0
    norm_num [u, u'] at this
  · have each : ∀ a : Fin 2, klDiv (v a) (v' a) = Real.log 2 := fun a => by
      fin_cases a <;> simp [klDiv, v, v']
    simp only [each, ← sum_mul, u, Fin.sum_univ_two]
    norm_num
    exact Real.log_pos one_lt_two

end LeanInterp.KLChain
