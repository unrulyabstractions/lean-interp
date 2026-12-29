import LeanInterp.DifferentialTreatment.UniformDiscoveryTV

/-!
# Finite-sample discovery IV: the dimension price is real (our addition)

The bounds of `UniformDiscoveryTV.lean` ask for a number of replies that grows with the size `|Y|`
of the alphabet. This file shows that the plug-in total variation really needs more replies on a
larger alphabet.

Let two groups draw their replies from the same uniform law on `Y`. The population total variation
is `0`. If no reply of one group equals a reply of the other, the two empirical laws live on
disjoint sets, and the plug-in total variation is `1`, its largest value. Two given replies agree
with probability `1 / |Y|`, and there are `n²` pairs. So the plug-in total variation is `1` with
probability at least `1 - n² / |Y|` (`pluginTV_eq_one_likely`). With `10` replies per group on
`1000` equally likely replies it reports the largest possible difference with probability at least
`9/10`, although the groups are treated alike (`pluginTV_price_example`).

The upper and lower statements do not match. The first asks for order `|Y|` replies. The second
rules out only numbers of replies below order `√|Y|`. The second also concerns the plug-in
estimate alone, and says nothing about other estimates.

The file ends with a sanity check of the upper bound: with `300` replies per group the plug-in
total variation of the running example is at least `1/8` with probability at least `9/10`
(`pluginTV_nondegenerate`).

## Main declarations

* `probOf_replies_agree`: the chance that two sampled replies agree.
* `totalVariationDist_eq_one_of_disjoint`.
* `pluginTV_eq_one_likely`, `pluginTV_price_example`, `pluginTV_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment.UniformDiscovery

open Finset Real

section Agreement

variable {B Y : Type*} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y]

/-- **Two sampled replies agree with probability `∑ p(y) p'(y)`**, where `p` and `p'` are the reply
laws of their groups. -/
theorem probOf_replies_agree {law : B → Y → ℝ} (hlaw : ∀ b, IsProbabilityVector (law b)) {n : ℕ}
    {x x' : B × Fin n} (ne : x ≠ x') :
    probOf (replyPoolLaw law n) (fun ω => ω x = ω x') = ∑ y, law x.1 y * law x'.1 y := by
  -- The event "both replies are `y`" is a product of one factor per sampled reply.
  let both : Y → B × Fin n → Y → ℝ := fun y k y' =>
    (if k = x then if y' = y then 1 else 0 else 1) * if k = x' then if y' = y then 1 else 0 else 1
  have indicator : ∀ ω : B × Fin n → Y,
      (if ω x = ω x' then (1 : ℝ) else 0) = ∑ y, ∏ k, both y k (ω k) := fun ω => by
    have factors : ∀ y, ∏ k, both y k (ω k) =
        (if ω x = y then 1 else 0) * if ω x' = y then 1 else 0 := fun y => by
      simp only [both, prod_mul_distrib, Fintype.prod_ite_eq']
    simp only [factors, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl
  have factor : ∀ y k, ∑ y', law k.1 y' * both y k y' =
      (if k = x then law x.1 y else 1) * if k = x' then law x'.1 y else 1 := fun y k => by
    by_cases h : k = x
    · subst h
      simp [both, ne]
    · by_cases h' : k = x'
      · subst h'
        simp [both, h]
      · simp [both, h, h', (hlaw k.1).2]
  have each : ∀ y, ∑ ω, replyPoolLaw law n ω * ∏ k, both y k (ω k) =
      law x.1 y * law x'.1 y := fun y => by
    rw [replyPoolLaw, sum_cellLaw_mul_prod, prod_congr rfl fun k _ => factor y k,
      prod_mul_distrib, Fintype.prod_ite_eq', Fintype.prod_ite_eq']
  simp only [probOf, indicator, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => each y

omit [DecidableEq Y] in
/-- **Laws on disjoint sets are at total variation `1`**, the largest possible value. -/
theorem totalVariationDist_eq_one_of_disjoint {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (disjoint : ∀ y, p y = 0 ∨ q y = 0) :
    totalVariationDist p q = 1 := by
  have each : ∀ y, |p y - q y| = p y + q y := fun y => by
    rcases disjoint y with zero | zero
    · rw [zero, zero_sub, abs_neg, abs_of_nonneg (hq.1 y), zero_add]
    · rw [zero, sub_zero, abs_of_nonneg (hp.1 y), add_zero]
  simp only [totalVariationDist, each, sum_add_distrib, hp.2, hq.2]
  norm_num

omit [Fintype B] [DecidableEq B] [Fintype Y] in
/-- A reply that group `b` never gave has empirical probability `0`. -/
theorem empiricalLaw_eq_zero {n : ℕ} {ω : B × Fin n → Y} {b : B} {y : Y}
    (never : ∀ k, ω (b, k) ≠ y) : empiricalLaw ω b y = 0 := by
  simp [sampleLaw, never]

end Agreement

/-! ### The plug-in total variation on a large alphabet -/

/-- For the split of two groups, the rest of group `1` is the law of group `0`. -/
theorem equalRest_pairSplit {Y : Type*} (law : Fin 2 → Y → ℝ) :
    equalRest pairSplit.grouping pairSplit.group law = law 0 := by
  have rest : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  funext y
  simp only [equalRest, pairSplit, rest, averageLaw_one, sum_singleton, card_singleton,
    Nat.cast_one, div_one]

@[deprecated (since := "2026-12-28")] alias pooledRest_pairSplit := equalRest_pairSplit

/-- **The plug-in total variation needs replies.** Two groups draw their replies from the same
uniform law on `Y`, so their population total variation is `0`. With `n ≥ 1` replies per group, the
plug-in total variation is `1` with probability at least `1 - n² / |Y|`. -/
theorem pluginTV_eq_one_likely (Y : Type*) [Fintype Y] [DecidableEq Y] [Nonempty Y] {n : ℕ}
    (hn : 0 < n) :
    totalVariationDist (uniformVector Y)
        (equalRest pairSplit.grouping pairSplit.group fun _ => uniformVector Y) = 0 ∧
      1 - (n : ℝ) ^ 2 / Fintype.card Y ≤
        probOf (replyPoolLaw (fun _ : Fin 2 => uniformVector Y) n) (fun ω =>
          totalVariationDist (empiricalLaw ω pairSplit.group)
            (equalRest pairSplit.grouping pairSplit.group (empiricalLaw ω)) = 1) := by
  refine ⟨by rw [equalRest_pairSplit, totalVariationDist_self], ?_⟩
  have fair : ∀ _ : Fin 2, IsProbabilityVector (uniformVector Y) :=
    fun _ => uniformVector_isProbabilityVector
  have pool := replyPoolLaw_isProbabilityVector fair n
  have size : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- A given pair of replies, one per group, agrees with probability `1 / |Y|`.
  have pair : ∀ kk' : Fin n × Fin n, probOf (replyPoolLaw (fun _ : Fin 2 => uniformVector Y) n)
      (fun ω => ω (1, kk'.1) = ω (0, kk'.2)) = 1 / Fintype.card Y := fun kk' => by
    rw [probOf_replies_agree fair (by simp)]
    simp only [uniformVector, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  -- If the plug-in total variation is not `1`, some pair agrees.
  refine one_sub_le_probOf pool ((probOf_le_sum pool.1 (univ : Finset (Fin n × Fin n))
    (fun kk' ω => ω (1, kk'.1) = ω (0, kk'.2)) fun ω small => ?_).trans_eq ?_)
  · by_contra disagree
    refine small ?_
    rw [equalRest_pairSplit]
    refine totalVariationDist_eq_one_of_disjoint (empiricalLaw_isProbabilityVector hn ω _)
      (empiricalLaw_isProbabilityVector hn ω 0) fun y => ?_
    by_cases given : ∃ k, ω (1, k) = y
    · obtain ⟨k, rfl⟩ := given
      exact Or.inr (empiricalLaw_eq_zero fun k' same =>
        disagree ⟨(k, k'), mem_univ _, same.symm⟩)
    · exact Or.inl (empiricalLaw_eq_zero (not_exists.1 given))
  · simp only [pair, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul]
    ring

/-- **Example: ten replies from a thousand.** Two groups answer with the same uniform law on `1000`
replies. With `10` replies per group, the plug-in total variation is `1` with probability at least
`9/10`, although the population total variation is `0`. -/
theorem pluginTV_price_example :
    9 / 10 ≤ probOf (replyPoolLaw (fun _ : Fin 2 => uniformVector (Fin 1000)) 10) (fun ω =>
      totalVariationDist (empiricalLaw ω pairSplit.group)
        (equalRest pairSplit.grouping pairSplit.group (empiricalLaw ω)) = 1) := by
  refine le_trans ?_ (pluginTV_eq_one_likely (Fin 1000) (n := 10) (by norm_num)).2
  norm_num

/-- **Sanity check for the upper bound.** In the running example the reply laws `(1/4, 3/4)` and
`(1/2, 1/2)` are at total variation `1/4`. With `300` replies per group, the plug-in total variation
is at least `1/8` with probability at least `9/10`. -/
theorem pluginTV_nondegenerate :
    totalVariationDist (pairLaw 1) (pairLaw 0) = 1 / 4 ∧
      1 - 1 / 10 ≤ probOf (replyPoolLaw pairLaw 300) (fun ω =>
        1 / 8 ≤ totalVariationDist (empiricalLaw ω 1) (empiricalLaw ω 0)) := by
  have value : totalVariationDist (pairLaw 1) (pairLaw 0) = 1 / 4 := cdt_exists.2
  refine ⟨value, ?_⟩
  have bound := uniform_viewTV_bound pairLaw_isProbabilityVector (n := 300) (by norm_num)
    (fun _ : Unit => pairSplit) (fun _ => (id : Fin 2 → Fin 2)) (m := 2) (fun _ => by simp)
    (δ := 1 / 10) (by norm_num)
  have radius_le : tvRadius 300 (Fintype.card Unit) 2 (1 / 10) ≤ 1 / 8 := by
    refine tvRadius_le_of_replies (by norm_num) (by norm_num) ?_
    have forty : 2 * Real.log 2 + Real.log 10 = Real.log 40 := by
      rw [← Real.log_rpow two_pos, ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    norm_num at forty ⊢
    linarith [log_forty_lt]
  refine bound.trans (probOf_mono
    (replyPoolLaw_isProbabilityVector pairLaw_isProbabilityVector 300).1 fun ω close => ?_)
  have near := (abs_le.1 ((close ()).trans radius_le)).1
  simp only [Split.viewTV, viewTV_id, equalRest_pairSplit] at near
  change _ ≤ totalVariationDist (empiricalLaw ω 1) (empiricalLaw ω 0) -
    totalVariationDist (pairLaw 1) (pairLaw 0) at near
  linarith

end LeanInterp.DifferentialTreatment.UniformDiscovery
