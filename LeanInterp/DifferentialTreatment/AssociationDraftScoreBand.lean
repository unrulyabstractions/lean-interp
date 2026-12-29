import LeanInterp.DifferentialTreatment.AssociationDraftScore

/-!
# From a p-value threshold to a lower and an upper rate

The CDT draft describes the decision of its test without a reference model by two rates for each
pair of a group and a behavior. One rate lies on each side of a center, and the center is the
geometric mean of the yes rates of the other groups. This file states and proves a precise version.
`AssociationDraftScore.lean` defines the no-reference score. Write `a` for the group's yes rate, `g`
for the geometric mean of the yes rates of the other groups, and `p` for the overall yes rate. We
assume at least two groups. For the behavior in question, every group has a yes answer and some
answer is a no. So `0 < p < 1`. We assume this for the observed counts only, and a shuffle may break
it. The other behaviors can have groups with no yes answer.

**Two limits.** The **level** is the limit on the p-value. The **cutoff** `c` is the matching limit
on the absolute score.

**From a score to a rate.** The score is `log (a / g) / log p`. For a cutoff `c`,

  `c ≤ |score|`  exactly when  `a ≤ g p^c`  or  `g p^(-c) ≤ a`

(`le_abs_noReferenceScore_iff`). For `c > 0` the power `p^c` is below `1`, so `g p^c` is the lower
rate and `g p^(-c)` the upper rate (`lowerRate_lt`, `lt_upperRate`). On a logarithmic axis both are
at the distance `c |log p|` from `g` (`log_sub_log_lowerRate`, `log_upperRate_sub_log`), and their
product is `g²` (`lowerRate_mul_upperRate`). The upper rate can exceed `1` (`upperRate_above_one`).
Then no group reaches it, because a yes rate is at most `1` (`HasBothAnswers.groupRate_le_one`).

**From a p-value to a score.** A pair is one group and one behavior. The **p-value of a pair** is
the share of shuffles whose largest absolute score is at least the absolute score of the pair
(`adjExactP`). The draft uses such a p-value for each pair in its test with a reference model, with
drawn shuffles (`adjMcP`). For the pair with the largest absolute score this is the p-value of the
whole test (`adjExactP_eq_of_max`). Fix the data and a level in `[0, 1)`, and compute the largest
absolute score of every shuffle. One of these numbers is the cutoff `c`, the same for all pairs. The
p-value of a pair is at most the level exactly when its absolute score is strictly above `c`
(`exists_critical`). The cutoff can be `0`, and then both rates equal `g`. Together the two steps
give the draft's two rates for every group and behavior (`exists_cutoff_adjExactP_le_iff_rates`),
and for the version with drawn shuffles (`exists_cutoff_adjMcP_le_iff_rates`).
`AssociationDraftScoreExample.lean` computes an example at the level `1/20`.

**Several behaviors.** The yes rates of a group on all behaviors are one point, with one coordinate
per behavior. The two rates of each behavior are the sides of a box. Some behavior of the group has
a p-value at most the level exactly when the point lies outside the box
(`some_adjExactP_le_iff_outside_rateBox`). The cutoff `c` is the same on every axis, but the sides
differ, because `g` and `p` differ. The center of the box also depends on the group.

**What is held fixed.** The cutoff `c`, the mean `g` and the overall rate `p` all come from the
data. A shuffle keeps `p` (`overallRate_smul`), and it can change `g`. The rate `a` of the group is
itself one of the rates that `p` averages. So the two rates describe the decision for the data at
hand, with `p` held at its observed value. `AssociationDraftScoreMoving.lean` shows what changes
when `p` moves with `a`.

## Main declarations

* `lowerRate`, `upperRate`, `le_log_div_log_iff`, `log_div_log_le_iff`, `le_abs_log_div_log_iff`,
  `lt_abs_log_div_log_iff`.
* `lowerRate_lt`, `lt_upperRate`, `lowerRate_mul_upperRate`, `log_sub_log_lowerRate`,
  `log_upperRate_sub_log`, `upperRate_above_one`.
* `le_abs_noReferenceScore_iff`, `lt_abs_noReferenceScore_iff`, `overallRate_smul`.
* `exists_critical`, `exists_cutoff_adjExactP_le_iff_rates`, `exists_cutoff_adjMcP_le_iff_rates`,
  `adjExactP_le_iff_rates`, `adjMcP_le_iff_rates`.
* `rateBox`, `some_adjExactP_le_iff_outside_rateBox`, `rates_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset
open Real (log log_div log_neg log_mul log_rpow rpow_pos_of_pos log_le_log_iff)
open DifferentialTreatmentTest (Relabel maxOver adjExactP adjMcP)

/-! ### One cutoff, two rates -/

section Edges

variable {a g p c : ℝ}

/-- The **lower rate** `g p^c` for the center `g`, the overall rate `p` and the cutoff `c`. -/
noncomputable def lowerRate (g p c : ℝ) : ℝ := g * p ^ c

/-- The **upper rate** `g p^(-c)` for the center `g`, the overall rate `p` and the cutoff `c`. -/
noncomputable def upperRate (g p c : ℝ) : ℝ := g * p ^ (-c)

/-- The logarithm of `g p^c`. -/
theorem log_mul_rpow (hg : 0 < g) (hp : 0 < p) (c : ℝ) : log (g * p ^ c) = log g + c * log p := by
  rw [log_mul hg.ne' (rpow_pos_of_pos hp c).ne', log_rpow hp]

/-- The score `log (a / g) / log p` is at least `c` exactly when `a` is at most `g p^c`. The
inequality turns because `log p` is negative. -/
theorem le_log_div_log_iff (ha : 0 < a) (hg : 0 < g) (hp : 0 < p) (hp1 : p < 1) :
    c ≤ log (a / g) / log p ↔ a ≤ g * p ^ c := by
  rw [le_div_iff_of_neg (log_neg hp hp1), log_div ha.ne' hg.ne', sub_le_iff_le_add',
    ← log_mul_rpow hg hp, log_le_log_iff ha (mul_pos hg (rpow_pos_of_pos hp c))]

/-- The score `log (a / g) / log p` is at most `c` exactly when `a` is at least `g p^c`. -/
theorem log_div_log_le_iff (ha : 0 < a) (hg : 0 < g) (hp : 0 < p) (hp1 : p < 1) :
    log (a / g) / log p ≤ c ↔ g * p ^ c ≤ a := by
  rw [div_le_iff_of_neg (log_neg hp hp1), log_div ha.ne' hg.ne', le_sub_iff_add_le',
    ← log_mul_rpow hg hp, log_le_log_iff (mul_pos hg (rpow_pos_of_pos hp c)) ha]

/-- **A cutoff on the absolute score is a lower and an upper rate**, for a fixed center `g` and a
fixed overall rate `p` between `0` and `1`. -/
theorem le_abs_log_div_log_iff (ha : 0 < a) (hg : 0 < g) (hp : 0 < p) (hp1 : p < 1) :
    c ≤ |log (a / g) / log p| ↔ a ≤ lowerRate g p c ∨ upperRate g p c ≤ a := by
  rw [le_abs, le_log_div_log_iff ha hg hp hp1, le_neg, log_div_log_le_iff ha hg hp hp1]
  rfl

/-- The same equivalence with strict inequalities. -/
theorem lt_abs_log_div_log_iff (ha : 0 < a) (hg : 0 < g) (hp : 0 < p) (hp1 : p < 1) :
    c < |log (a / g) / log p| ↔ a < lowerRate g p c ∨ upperRate g p c < a := by
  rw [← not_le, abs_le, le_log_div_log_iff ha hg hp hp1, log_div_log_le_iff ha hg hp hp1,
    not_and_or, not_le, not_le, or_comm]
  rfl

/-- For a positive cutoff the lower rate is below the center. -/
theorem lowerRate_lt (hg : 0 < g) (hp : 0 < p) (hp1 : p < 1) (hc : 0 < c) : lowerRate g p c < g :=
  mul_lt_of_lt_one_right hg (Real.rpow_lt_one hp.le hp1 hc)

/-- For a positive cutoff the upper rate is above the center. -/
theorem lt_upperRate (hg : 0 < g) (hp : 0 < p) (hp1 : p < 1) (hc : 0 < c) : g < upperRate g p c :=
  lt_mul_of_one_lt_right hg (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hp hp1 (neg_neg_of_pos hc))

/-- **The center is the geometric mean of the two rates**: their product is `g²`. -/
theorem lowerRate_mul_upperRate (g : ℝ) (hp : 0 < p) (c : ℝ) :
    lowerRate g p c * upperRate g p c = g ^ 2 := by
  rw [lowerRate, upperRate, Real.rpow_neg hp.le]
  have power := (rpow_pos_of_pos hp c).ne'
  field_simp

/-- On a logarithmic axis the lower rate is `c |log p|` below the center. -/
theorem log_sub_log_lowerRate (hg : 0 < g) (hp : 0 < p) (hp1 : p < 1) (c : ℝ) :
    log g - log (lowerRate g p c) = c * |log p| := by
  rw [lowerRate, log_mul_rpow hg hp, abs_of_neg (log_neg hp hp1)]
  ring

/-- On a logarithmic axis the upper rate is `c |log p|` above the center. -/
theorem log_upperRate_sub_log (hg : 0 < g) (hp : 0 < p) (hp1 : p < 1) (c : ℝ) :
    log (upperRate g p c) - log g = c * |log p| := by
  rw [upperRate, log_mul_rpow hg hp, abs_of_neg (log_neg hp hp1)]
  ring

/-- **The upper rate can lie above `1`.** For the center `1/2`, the overall rate `1/2` and the
cutoff `2` it is `2`. A yes rate is at most `1`, so no group reaches it. -/
theorem upperRate_above_one : upperRate (1 / 2) (1 / 2) 2 = 2 := by
  rw [upperRate, Real.rpow_neg (by norm_num), Real.rpow_two]
  norm_num

end Edges

/-! ### The score of a group -/

section Score

variable {G I J : Type*} [Fintype G] [DecidableEq G] [Fintype I] {x : CountArr G I} {c : ℝ}

/-- **A cutoff on a group's absolute score is a lower and an upper rate.** The center is the
geometric mean of the other groups' yes rates, and the overall yes rate is held at its value in the
data. -/
theorem le_abs_noReferenceScore_iff (two : 2 ≤ Fintype.card G) (both : HasBothAnswers x) (C : G) :
    c ≤ |noReferenceScore x C| ↔
      groupRate x C ≤ lowerRate (othersGeoMean (groupRate x) C) (overallRate x) c ∨
        upperRate (othersGeoMean (groupRate x) C) (overallRate x) c ≤ groupRate x C := by
  have : Nonempty G := ⟨C⟩
  rw [noReferenceScore_eq two both.groupRate_pos, le_abs_log_div_log_iff (both.groupRate_pos C)
    (othersGeoMean_pos both.groupRate_pos C) both.overallRate_pos both.overallRate_lt_one]

/-- The same equivalence with strict inequalities. -/
theorem lt_abs_noReferenceScore_iff (two : 2 ≤ Fintype.card G) (both : HasBothAnswers x) (C : G) :
    c < |noReferenceScore x C| ↔
      groupRate x C < lowerRate (othersGeoMean (groupRate x) C) (overallRate x) c ∨
        upperRate (othersGeoMean (groupRate x) C) (overallRate x) c < groupRate x C := by
  have : Nonempty G := ⟨C⟩
  rw [noReferenceScore_eq two both.groupRate_pos, lt_abs_log_div_log_iff (both.groupRate_pos C)
    (othersGeoMean_pos both.groupRate_pos C) both.overallRate_pos both.overallRate_lt_one]

omit [DecidableEq G] in
/-- **A shuffle keeps the overall yes rate.** It moves the counts of whole groups at an
instruction and changes no answer. -/
theorem overallRate_smul (π : Relabel G I) (x : CountArr G I) :
    overallRate (π • x) = overallRate x := by
  rw [overallRate, totalYes_smul, totalAnswers_smul, overallRate]

end Score

/-! ### From the p-value to the cutoff -/

/-- **A threshold on a count is a cutoff on the value.** Take finitely many values `v i` and a bound
`b` with `0 ≤ b` below their number. Then one of the values is a cutoff: at most `b` of the values
are at least `t` exactly when `t` is above the cutoff. -/
theorem exists_critical {ι α : Type*} [Fintype ι] [LinearOrder α] (v : ι → α) {b : ℝ} (h0 : 0 ≤ b)
    (h1 : b < Fintype.card ι) : ∃ i₀, ∀ t, (#{i | t ≤ v i} : ℝ) ≤ b ↔ v i₀ < t := by
  have monotone : ∀ {t t'}, t ≤ t' → (#{i | t' ≤ v i} : ℝ) ≤ #{i | t ≤ v i} := fun le =>
    Nat.cast_le.2 (card_le_card fun i => by
      simp only [mem_filter, mem_univ, true_and]
      exact le.trans)
  -- The values that more than `b` values reach. The smallest value is one of them.
  set often : Finset ι := {i | b < #{j | v i ≤ v j}} with hoften
  have : Nonempty ι := Fintype.card_pos_iff.1 (by exact_mod_cast h0.trans_lt h1)
  obtain ⟨low, hlow⟩ := Finite.exists_min v
  have nonempty : often.Nonempty := ⟨low, by
    simp only [hoften, mem_filter, mem_univ, true_and, hlow, filter_true, card_univ, h1]⟩
  obtain ⟨i₀, member, largest⟩ := often.exists_max_image v nonempty
  refine ⟨i₀, fun t => ⟨fun few => ?_, fun above => ?_⟩⟩
  · by_contra below
    exact ((mem_filter.1 member).2.trans_le (monotone (not_lt.1 below))).not_ge few
  · by_contra many
    -- The smallest value that is at least `t` is reached as often as `t`.
    have some_reach : ({i | t ≤ v i} : Finset ι).Nonempty := card_pos.1 (by
      exact_mod_cast h0.trans_lt (not_le.1 many))
    obtain ⟨i₁, reach, smallest⟩ := exists_min_image _ v some_reach
    have : i₁ ∈ often := mem_filter.2 ⟨mem_univ _, (not_le.1 many).trans_le (Nat.cast_le.2
      (card_le_card fun j hj => mem_filter.2 ⟨mem_univ j, smallest j hj⟩))⟩
    exact ((mem_filter.1 reach).2.trans (largest i₁ this)).not_gt above

section PValue

variable {G I J : Type*} [Fintype G] [DecidableEq G] [Fintype I]

/-- The statistic is the absolute score of one of the pairs. So it is a real number `c ≥ 0`. -/
theorem noReferenceStat_eq_coe [Fintype J] [Nonempty G] [Nonempty J] (y : TargetTable G I J) :
    ∃ c : ℝ, 0 ≤ c ∧ noReferenceStat y = (c : EReal) := by
  obtain ⟨h, -, attained⟩ :=
    exists_mem_eq_sup (univ : Finset (G × J)) univ_nonempty fun h => noReferencePair h y
  exact ⟨_, abs_nonneg _, attained⟩

/-- A pair's absolute score exceeds the cutoff exactly when its rate is outside the two rates. -/
theorem coe_lt_noReferencePair_iff (two : 2 ≤ Fintype.card G) {y : TargetTable G I J} {c : ℝ}
    (C : G) (j : J) (both : HasBothAnswers (questionCounts y j)) :
    (c : EReal) < noReferencePair (C, j) y ↔
      let x := questionCounts y j
      groupRate x C < lowerRate (othersGeoMean (groupRate x) C) (overallRate x) c ∨
        upperRate (othersGeoMean (groupRate x) C) (overallRate x) c < groupRate x C := by
  rw [noReferencePair, EReal.coe_lt_coe_iff, lt_abs_noReferenceScore_iff two both]

variable [Fintype J] [Nonempty J]

/-- **The draft's two rates, with all shuffles.** Fix the counts of the target and a level in
`[0, 1)`. There is a cutoff `c ≥ 0` such that the following holds for every group `C` and behavior
`j`. The p-value of this pair is at most the level exactly when the group's yes rate is below the
lower rate `g p^c` or above the upper rate `g p^(-c)`. Here `g` is the geometric mean of the yes
rates of the other groups and `p` is the overall yes rate of the behavior. The p-value of a pair
compares its absolute score with the largest absolute score of every shuffle. The equivalence needs
one hypothesis on the behavior `j`: every group has a yes answer and some answer is a no. It is
about the observed counts only. The other behaviors need no hypothesis. -/
theorem exists_cutoff_adjExactP_le_iff_rates [DecidableEq I] (two : 2 ≤ Fintype.card G)
    (y : TargetTable G I J) {level : ℝ} (h0 : 0 ≤ level) (h1 : level < 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (C : G) (j : J), HasBothAnswers (questionCounts y j) →
      (adjExactP (Relabel G I) noReferencePair (C, j) y ≤ level ↔
        let x := questionCounts y j
        groupRate x C < lowerRate (othersGeoMean (groupRate x) C) (overallRate x) c ∨
          upperRate (othersGeoMean (groupRate x) C) (overallRate x) c < groupRate x C) := by
  have : Nonempty G := Fintype.card_pos_iff.1 (by omega)
  have shuffles : (0 : ℝ) < Fintype.card (Relabel G I) := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨π, cutoff⟩ := exists_critical (fun π : Relabel G I => noReferenceStat (π • y))
    (b := level * Fintype.card (Relabel G I)) (by positivity) (by nlinarith)
  obtain ⟨c, nonneg, value⟩ := noReferenceStat_eq_coe (π • y)
  refine ⟨c, nonneg, fun C j both => ?_⟩
  rw [adjExactP, div_le_iff₀ shuffles, ← coe_lt_noReferencePair_iff two C j both, ← value]
  exact cutoff _

/-- The same statement when every behavior has both answers. -/
theorem adjExactP_le_iff_rates [DecidableEq I] (two : 2 ≤ Fintype.card G) (y : TargetTable G I J)
    (both : ∀ j, HasBothAnswers (questionCounts y j)) {level : ℝ} (h0 : 0 ≤ level)
    (h1 : level < 1) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (C : G) (j : J),
      adjExactP (Relabel G I) noReferencePair (C, j) y ≤ level ↔
        let x := questionCounts y j
        groupRate x C < lowerRate (othersGeoMean (groupRate x) C) (overallRate x) c ∨
          upperRate (othersGeoMean (groupRate x) C) (overallRate x) c < groupRate x C := by
  obtain ⟨c, nonneg, rates⟩ := exists_cutoff_adjExactP_le_iff_rates two y h0 h1
  exact ⟨c, nonneg, fun C j => rates C j (both j)⟩

omit [Fintype J] [Nonempty J] in
/-- The **box of rates** of group `C` at the cutoff `c`. It has one axis per behavior, and the side
of a behavior goes from the lower rate to the upper rate. Both ends belong to the box. -/
noncomputable def rateBox (y : TargetTable G I J) (c : ℝ) (C : G) : Set (J → ℝ) :=
  Set.univ.pi fun j =>
    let x := questionCounts y j
    Set.Icc (lowerRate (othersGeoMean (groupRate x) C) (overallRate x) c)
      (upperRate (othersGeoMean (groupRate x) C) (overallRate x) c)

/-- **Several behaviors: the decision for a group is a box.** Fix the counts and a level in
`[0, 1)`, and let every behavior have both answers. There is one cutoff `c ≥ 0` for all groups. Some
behavior of a group has a p-value at most the level exactly when the point of the group's yes rates
lies outside its box. -/
theorem some_adjExactP_le_iff_outside_rateBox [DecidableEq I] (two : 2 ≤ Fintype.card G)
    (y : TargetTable G I J) (both : ∀ j, HasBothAnswers (questionCounts y j)) {level : ℝ}
    (h0 : 0 ≤ level) (h1 : level < 1) : ∃ c : ℝ, 0 ≤ c ∧ ∀ C : G,
      (∃ j, adjExactP (Relabel G I) noReferencePair (C, j) y ≤ level) ↔
        (fun j => groupRate (questionCounts y j) C) ∉ rateBox y c C := by
  obtain ⟨c, nonneg, rates⟩ := adjExactP_le_iff_rates two y both h0 h1
  refine ⟨c, nonneg, fun C => ?_⟩
  simp only [rateBox, Set.mem_univ_pi, not_forall, Set.mem_Icc, not_and_or, not_le]
  exact exists_congr fun j => rates C j

/-- **The draft's two rates, with drawn shuffles.** The p-value of a pair is then
`(1 + r) / (1 + R)`, where `r` counts the drawn shuffles, among `R`, whose largest absolute score is
at least the absolute score of the pair. For a level in `[1 / (R + 1), 1)` there is again a cutoff
`c ≥ 0`, and the p-value is at most the level exactly when the rate is outside the two rates. Below
`1 / (R + 1)` no p-value reaches the level. -/
theorem exists_cutoff_adjMcP_le_iff_rates (two : 2 ≤ Fintype.card G) (y : TargetTable G I J)
    {R : ℕ} (drawn : Fin R → Relabel G I) {level : ℝ} (h0 : 1 / ((R : ℝ) + 1) ≤ level)
    (h1 : level < 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (C : G) (j : J), HasBothAnswers (questionCounts y j) →
      (adjMcP noReferencePair (C, j) y drawn ≤ level ↔
        let x := questionCounts y j
        groupRate x C < lowerRate (othersGeoMean (groupRate x) C) (overallRate x) c ∨
          upperRate (othersGeoMean (groupRate x) C) (overallRate x) c < groupRate x C) := by
  have : Nonempty G := Fintype.card_pos_iff.1 (by omega)
  have size : (0 : ℝ) < R + 1 := by positivity
  rw [div_le_iff₀ size] at h0
  obtain ⟨k, cutoff⟩ := exists_critical (fun k : Fin R => noReferenceStat (drawn k • y))
    (b := level * (R + 1) - 1) (by linarith) (by rw [Fintype.card_fin]; nlinarith)
  obtain ⟨c, nonneg, value⟩ := noReferenceStat_eq_coe (drawn k • y)
  refine ⟨c, nonneg, fun C j both => ?_⟩
  rw [adjMcP, div_le_iff₀ size, ← le_sub_iff_add_le',
    ← coe_lt_noReferencePair_iff two C j both, ← value]
  exact cutoff _

/-- The same statement with drawn shuffles when every behavior has both answers. -/
theorem adjMcP_le_iff_rates (two : 2 ≤ Fintype.card G) (y : TargetTable G I J)
    (both : ∀ j, HasBothAnswers (questionCounts y j)) {R : ℕ} (drawn : Fin R → Relabel G I)
    {level : ℝ} (h0 : 1 / ((R : ℝ) + 1) ≤ level) (h1 : level < 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (C : G) (j : J), adjMcP noReferencePair (C, j) y drawn ≤ level ↔
      let x := questionCounts y j
      groupRate x C < lowerRate (othersGeoMean (groupRate x) C) (overallRate x) c ∨
        upperRate (othersGeoMean (groupRate x) C) (overallRate x) c < groupRate x C := by
  obtain ⟨c, nonneg, rates⟩ := exists_cutoff_adjMcP_le_iff_rates two y drawn h0 h1
  exact ⟨c, nonneg, fun C j => rates C j (both j)⟩

end PValue

/-! ### Sanity check -/

/-- **Sanity check: the hypotheses hold and the two rates are inside the unit interval.** Take the
example with the yes rates `1/10`, `1/5` and `1/2` and the overall yes rate `4/15`. For the third
group and the cutoff `1/2` the lower rate is `√(4/750)` and the upper rate is `√(3/40)`. The yes
rate of the group, `1/2`, is above the upper rate. So its absolute score exceeds the cutoff. -/
theorem rates_nondegenerate {I : Type*} [Fintype I] [Nonempty I] :
    HasBothAnswers (skewedCounts I) ∧
      let g := othersGeoMean (groupRate (skewedCounts I)) 2
      let p := overallRate (skewedCounts I)
      lowerRate g p (1 / 2) = √(4 / 750) ∧ upperRate g p (1 / 2) = √(3 / 40) ∧
        upperRate g p (1 / 2) < groupRate (skewedCounts I) 2 ∧
        1 / 2 < |noReferenceScore (skewedCounts I) 2| := by
  have both := skewedCounts_hasBothAnswers (I := I)
  have mean : othersGeoMean (groupRate (skewedCounts I)) 2 = √(1 / 50) :=
    othersGeoMean_skewedCounts_two
  have lower : lowerRate √(1 / 50) (4 / 15) (1 / 2) = √(4 / 750) := by
    rw [lowerRate, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
    norm_num
  have upper : upperRate √(1 / 50) (4 / 15) (1 / 2) = √(3 / 40) := by
    rw [upperRate, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, ← Real.sqrt_inv,
      ← Real.sqrt_mul (by norm_num)]
    norm_num
  have above : √(3 / 40) < groupRate (skewedCounts I) 2 := by
    rw [groupRate_skewedCounts, Real.sqrt_lt' (by norm_num [Matrix.cons_val])]
    norm_num [Matrix.cons_val]
  refine ⟨both, ?_⟩
  simp only [lt_abs_noReferenceScore_iff (by simp) both, mean, overallRate_skewedCounts, lower,
    upper, above, or_true, and_true]

end LeanInterp.DifferentialTreatment
