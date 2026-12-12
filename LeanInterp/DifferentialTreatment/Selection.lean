import LeanInterp.DifferentialTreatment.Product

/-!
# Selecting over many axes inflates the gap under the null (CDT paper, Section 4.1)

Eq. 1 maximizes over characterizations, and the registered test maximizes over groups and axes
(Eq. 5). Under the null hypothesis no group is treated differently, so every axis gap has mean
zero. Yet the largest of many noisy gaps is positive on average, and some axis passes a per-axis
threshold far more often than the threshold's level. The paper therefore freezes the axes before
any reply is collected and refers the maximum to its own null distribution, the single-step maxT
adjustment. We prove both halves in a finite model.

**Null model.** Each of `K` axes flags independently with probability `α`, so the sample space is
`Fin K → Bool` with the product law of `K` coins.

* One axis flags with probability `α` (`prob_flag_axis`), but some axis flags with probability
  `1 - (1 - α)^K` (`prob_some_flag`). For `K ≥ 2` and `0 < α < 1` this exceeds `α`
  (`familywise_gt`), and it tends to `1` as `K` grows (`tendsto_prob_some_flag`).
* With fair coins read as gaps `±1`, each axis gap has mean `0` (`mean_axisGap`), but the selected
  (largest) gap has mean `1 - 2 (1/2)^K` (`mean_selectedGap`), positive for `K ≥ 2`
  (`selection_inflates`).

**maxT.** For any frozen finite family of statistics, the event that some statistic reaches a
threshold `c` is the event that their maximum reaches `c` (`exists_ge_iff_max_ge`). So a threshold
set from the null law of the maximum controls the chance of any false rejection under the complete
null (`maxT_controls_familywise`). This is weak familywise control; strong control is not proved.

## Main declarations

* `coin`, `flagLaw`, `prob_flag_axis`, `prob_some_flag`, `familywise_gt`,
  `tendsto_prob_some_flag`.
* `axisGap`, `selectedGap`, `selectedGap_eq_sup`, `mean_axisGap`, `mean_selectedGap`,
  `selection_inflates`.
* `probOf`, `exists_ge_iff_max_ge`, `maxT_controls_familywise`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

/-! ### The null model -/

/-- A **coin** that shows `true` with probability `α`. -/
def coin (α : ℝ) (b : Bool) : ℝ := if b then α else 1 - α

/-- A coin with `0 ≤ α ≤ 1` is a probability vector. -/
theorem coin_isProbabilityVector {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    IsProbabilityVector (coin α) :=
  ⟨fun b => by cases b <;> simp [coin] <;> linarith, by simp [coin]⟩

/-- The **null law of the flags**: `K` axes flag independently, each with probability `α`. -/
def flagLaw (α : ℝ) (K : ℕ) : (Fin K → Bool) → ℝ := iidLaw (coin α) K

/-- **One axis flags with probability `α`.** -/
theorem prob_flag_axis {α : ℝ} {K : ℕ} (j : Fin K) :
    ∑ ω, flagLaw α K ω * (if ω j then 1 else 0) = α := by
  have marginal := sum_iidLaw_mul_apply (by simp [coin] : ∑ b, coin α b = 1) j
    fun b : Bool => if b = true then (1 : ℝ) else 0
  rw [flagLaw, marginal]
  simp [coin]

/-- The all-quiet outcome has probability `(1 - α)^K`. -/
theorem flagLaw_allFalse (α : ℝ) (K : ℕ) : flagLaw α K (fun _ => false) = (1 - α) ^ K := by
  simp [flagLaw, iidLaw, coin]

/-- **Some axis flags with probability `1 - (1 - α)^K`.** -/
theorem prob_some_flag {α : ℝ} (K : ℕ) :
    ∑ ω, flagLaw α K ω * (if ∃ j, ω j = true then 1 else 0) = 1 - (1 - α) ^ K := by
  have total : ∑ ω, flagLaw α K ω = 1 := by
    have expand := Fintype.prod_sum fun (_ : Fin K) (b : Bool) => coin α b
    simp only [coin, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, add_sub_cancel,
      prod_const_one] at expand
    exact expand.symm
  have split : ∀ ω : Fin K → Bool, flagLaw α K ω * (if ∃ j, ω j = true then 1 else 0) =
      flagLaw α K ω - (if ω = fun _ => false then flagLaw α K ω else 0) := fun ω => by
    by_cases quiet : ω = fun _ => false
    · subst quiet
      simp
    · have loud : ∃ j, ω j = true := by
        by_contra none
        exact quiet (funext fun j => by simpa using fun h => none ⟨j, h⟩)
      simp [loud, quiet]
  simp_rw [split, sum_sub_distrib, total, sum_ite_eq', mem_univ, ite_true, flagLaw_allFalse]

/-- **Selection inflates the false positive rate.** For `K ≥ 2` axes and `0 < α < 1`, some axis
flags with probability strictly above `α`. -/
theorem familywise_gt {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {K : ℕ} (hK : 2 ≤ K) :
    α < 1 - (1 - α) ^ K := by
  have base : (1 - α) ^ K ≤ (1 - α) ^ 2 :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hK
  nlinarith

/-- With many axes, some axis flags almost surely: `1 - (1 - α)^K → 1`. -/
theorem tendsto_prob_some_flag {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    Filter.Tendsto (fun K : ℕ => 1 - (1 - α) ^ K) Filter.atTop (nhds 1) := by
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - α) (by linarith) (by linarith)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub decay

/-! ### The selected gap -/

/-- The **gap on axis `j`** in the fair-coin null model: `+1` or `-1` with equal probability. -/
def axisGap {K : ℕ} (ω : Fin K → Bool) (j : Fin K) : ℝ := if ω j then 1 else -1

/-- The **selected gap**: the largest axis gap. It is `+1` unless every axis shows `-1`. -/
def selectedGap {K : ℕ} (ω : Fin K → Bool) : ℝ := if ∃ j, ω j = true then 1 else -1

/-- The selected gap is the maximum of the axis gaps. -/
theorem selectedGap_eq_sup {K : ℕ} (hK : 0 < K) (ω : Fin K → Bool) :
    selectedGap ω = univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) (axisGap ω) := by
  refine le_antisymm ?_ (sup'_le _ _ fun j _ => ?_)
  · unfold selectedGap
    split_ifs with loud
    · obtain ⟨j, hj⟩ := loud
      exact (le_sup'_iff _).2 ⟨j, mem_univ j, by simp [axisGap, hj]⟩
    · exact (le_sup'_iff _).2 ⟨⟨0, hK⟩, mem_univ _, by unfold axisGap; split_ifs <;> norm_num⟩
  · unfold selectedGap axisGap
    by_cases h : ω j = true
    · simp [h, show ∃ j, ω j = true from ⟨j, h⟩]
    · split_ifs <;> simp_all

/-- **Each axis gap has mean zero under the null.** -/
theorem mean_axisGap {K : ℕ} (j : Fin K) :
    ∑ ω, flagLaw (1 / 2) K ω * axisGap ω j = 0 := by
  have marginal := sum_iidLaw_mul_apply (by norm_num [coin] : ∑ b, coin (1 / 2) b = 1) j
    fun b : Bool => if b = true then (1 : ℝ) else -1
  rw [flagLaw]
  simp only [axisGap]
  rw [marginal]
  norm_num [coin]

/-- **The selected gap has mean `1 - 2 (1/2)^K` under the null.** -/
theorem mean_selectedGap (K : ℕ) :
    ∑ ω, flagLaw (1 / 2) K ω * selectedGap ω = 1 - 2 * (1 / 2) ^ K := by
  have rewrite : ∀ ω : Fin K → Bool, flagLaw (1 / 2) K ω * selectedGap ω =
      2 * (flagLaw (1 / 2) K ω * (if ∃ j, ω j = true then 1 else 0)) - flagLaw (1 / 2) K ω :=
    fun ω => by unfold selectedGap; split_ifs <;> ring
  have total : ∑ ω, flagLaw (1 / 2) K ω = 1 :=
    (iidLaw_isProbabilityVector (coin_isProbabilityVector (by norm_num) (by norm_num)) K).2
  simp_rw [rewrite, sum_sub_distrib, ← mul_sum, prob_some_flag, total]
  ring

/-- **Selection inflates the gap.** With `K ≥ 2` axes, every axis gap has mean `0` under the null,
yet the selected gap has positive mean. -/
theorem selection_inflates {K : ℕ} (hK : 2 ≤ K) :
    (∀ j : Fin K, ∑ ω, flagLaw (1 / 2) K ω * axisGap ω j = 0) ∧
      0 < ∑ ω, flagLaw (1 / 2) K ω * selectedGap ω := by
  refine ⟨mean_axisGap, ?_⟩
  rw [mean_selectedGap]
  have small : ((1 : ℝ) / 2) ^ K ≤ (1 / 2) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
  nlinarith

/-! ### The maxT adjustment -/

/-- The **probability of an event** `E` under a law `P` on a finite sample space. -/
noncomputable def probOf {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (E : Ω → Prop) [DecidablePred E] :
    ℝ :=
  ∑ ω, P ω * (if E ω then 1 else 0)

/-- **Some statistic reaches `c` exactly when the maximum does.** -/
theorem exists_ge_iff_max_ge {Ω : Type*} {K : ℕ} (hK : 0 < K) (T : Fin K → Ω → ℝ) (c : ℝ)
    (ω : Ω) :
    (∃ j, c ≤ T j ω) ↔ c ≤ univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) fun j => T j ω := by
  rw [le_sup'_iff]
  simp

/-- **The maxT adjustment controls the familywise error under the complete null.** For a frozen
family of `K ≥ 1` statistics, if the threshold `c` is reached by their maximum with probability at
most `α` under `P`, then the probability that any statistic reaches `c` under `P` is at most `α`.
With `P` the law where no statistic carries signal, this is weak control. Strong control, which
naming individual pairs needs, is not proved here. -/
theorem maxT_controls_familywise {Ω : Type*} [Fintype Ω] {K : ℕ} (hK : 0 < K)
    (P : Ω → ℝ) (T : Fin K → Ω → ℝ) {c α : ℝ}
    (level : probOf P (fun ω => c ≤ univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩)
      fun j => T j ω) ≤ α) :
    probOf P (fun ω => ∃ j, c ≤ T j ω) ≤ α := by
  have same : probOf P (fun ω => ∃ j, c ≤ T j ω) = probOf P (fun ω =>
      c ≤ univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) fun j => T j ω) := by
    unfold probOf
    simp_rw [exists_ge_iff_max_ge hK T c]
  rw [same]
  exact level

/-- **Sanity check.** With two axes at level `α = 1/2`, one axis flags with probability `1/2` but
some axis flags with probability `3/4`, and the selected gap has mean `1/2`. -/
theorem selection_nondegenerate :
    ∑ ω, flagLaw (1 / 2) 2 ω * (if ω 0 then 1 else 0) = 1 / 2 ∧
      ∑ ω, flagLaw (1 / 2) 2 ω * (if ∃ j, ω j = true then 1 else 0) = 3 / 4 ∧
      ∑ ω, flagLaw (1 / 2) 2 ω * selectedGap ω = 1 / 2 := by
  refine ⟨prob_flag_axis 0, ?_, ?_⟩
  · rw [prob_some_flag]
    norm_num
  · rw [mean_selectedGap]
    norm_num

end LeanInterp.DifferentialTreatment
