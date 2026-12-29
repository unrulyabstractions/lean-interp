import LeanInterp.DifferentialTreatment.AssociationAcross
import LeanInterp.DifferentialTreatment.DiscoveryInvariance
import LeanInterp.DifferentialTreatment.NoiseRobustnessDetection

/-!
# Association gaps, the discovery objective of Eq. 1, and mutual information

Eq. 1 is the discovery objective of the CDT draft (see `STATUS.md`). For a fixed group it is the
divergence between the group's and the rest's laws of behavior, maximized over a family of
characterizations of behavior.

**Demographic parity and Eq. 1.** One yes/no question turns a reply into a coin. The group's coin
shows yes with probability `a` and the rest's with probability `b`. The total variation between the
two coins is `|a - b|`, the size of the demographic parity gap (`abs_cellGap_dp_eq_tv`). So the
objective of Eq. 1 with total variation, for the characterization that asks this one question, is
`|dp|` (`discoveryObjective_question`). The largest `|dp|` over a list of questions is then the
optimal value of Eq. 1 over the family of these characterizations (`discoveryValue_questions`). The
largest `|dp|` over groups and questions is the largest of these values over the groups
(`max_abs_dp_eq_discoveryValue`). These are the laws of the replies, before any sampling.

**PMI and mutual information.** The **mutual information** `I` between the group label and the
answer averages the PMI over the four combinations of group or rest with yes or no
(`cellInformation`). It is the average KL divergence from each side's coin to the pooled coin
(`cellInformation_eq_klDiv`). Pinsker's inequality for each of the two divergences gives a lower
bound, and the chi-square bound on KL gives an upper bound:

  `2 w (1 - w) (a - b)² ≤ I ≤ φ²`, with `φ` the `τ_b` of the group

(`two_mul_sq_le_cellInformation`, `cellInformation_le_kendall_sq`). The PMI gap itself has no upper
bound, even for a group with half of the answers (`exists_cellGap_pmi_gt`).

## Main declarations

* `abs_cellGap_dp_eq_tv`.
* `questionAxis`, `yesRate`, `discoveryObjective_question`, `discoveryValue_questions`,
  `max_abs_dp_eq_discoveryValue`.
* `cellInformation`, `cellInformation_eq_klDiv`, `two_mul_sq_le_cellInformation`,
  `cellInformation_le_kendall_sq`, `exists_cellGap_pmi_gt`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset Real AssocMeasure

variable {a b w : ℝ}

/-! ### One question is a coin -/

/-- **The size of the demographic parity gap is a total variation**, between the laws of the answer
under the group and under the rest. -/
theorem abs_cellGap_dp_eq_tv (group : 0 < w) (rest : w < 1) (a b : ℝ) :
    |cellGap dp a b w| = totalVariationDist (coin a) (coin b) := by
  rw [cellGap_dp_of_share group rest, totalVariationDist_coin]

/-! ### The objective of Eq. 1 -/

section Eq1

variable {Y : Type*} [Fintype Y]

/-- The characterization that asks **one yes/no question** `q` about a reply: its single axis is `1`
for yes and `0` for no. -/
def questionAxis {Y : Type*} (q : Y → Bool) : Characterization Y 1 where
  score y _ := if q y then 1 else 0
  score_mem y _ := by split_ifs <;> simp

/-- The **rate of yes** to the question `q` under the reply law `p`. -/
def yesRate (q : Y → Bool) (p : Y → ℝ) : ℝ := axisMean (questionAxis q) p 0

/-- **`|dp|` is the objective of Eq. 1 with total variation, for one question.** The share `w` of
the group plays no role. -/
theorem discoveryObjective_question {pC pR : Y → ℝ} (mass : ∑ y, pC y = ∑ y, pR y)
    (group : 0 < w) (rest : w < 1) (q : Y → Bool) :
    discoveryObjective lawTV pC pR (questionAxis q) =
      |cellGap dp (yesRate q pC) (yesRate q pR) w| := by
  rw [cellGap_dp_of_share group rest, discoveryObjective, lawTV_eq_abs_gap_of_binary _ mass]
  · rfl
  · intro y
    change (if q y then (1 : ℝ) else 0) = 0 ∨ (if q y then (1 : ℝ) else 0) = 1
    split_ifs
    exacts [.inr rfl, .inl rfl]

variable {J : Type*} [Fintype J] [Nonempty J]

/-- **The largest `|dp|` over the questions is the optimal value of Eq. 1** with total variation,
over the family of characterizations that ask one question of the list. -/
theorem discoveryValue_questions {pC pR : Y → ℝ} (mass : ∑ y, pC y = ∑ y, pR y)
    (group : 0 < w) (rest : w < 1) (q : J → Y → Bool) :
    discoveryValue lawTV pC pR (Set.range fun j => questionAxis (q j)) =
      univ.sup' univ_nonempty fun j => |cellGap dp (yesRate (q j) pC) (yesRate (q j) pR) w| := by
  rw [discoveryValue, ← Set.range_comp, sup'_univ_eq_ciSup]
  exact congrArg iSup (funext fun j => discoveryObjective_question mass group rest (q j))

/-- **The largest `|dp|` over groups and questions is the largest optimal value of Eq. 1 over the
groups.** Each group `C` has a reply law `pC C`, a law `pR C` of its rest, and a share `w C`. In a
matched audit these are `groupReplyLaw` and `restReplyLaw`. -/
theorem max_abs_dp_eq_discoveryValue {G : Type*} [Fintype G] [Nonempty G] {pC pR : G → Y → ℝ}
    (mass : ∀ C, ∑ y, pC C y = ∑ y, pR C y) {w : G → ℝ} (group : ∀ C, 0 < w C)
    (rest : ∀ C, w C < 1) (q : J → Y → Bool) :
    (univ.sup' univ_nonempty fun h : G × J =>
        |cellGap dp (yesRate (q h.2) (pC h.1)) (yesRate (q h.2) (pR h.1)) (w h.1)|) =
      univ.sup' univ_nonempty fun C =>
        discoveryValue lawTV (pC C) (pR C) (Set.range fun j => questionAxis (q j)) := by
  have each := fun C => discoveryValue_questions (mass C) (group C) (rest C) q
  simp only [each]
  refine le_antisymm (sup'_le _ _ fun h _ => ?_) (sup'_le _ _ fun C _ => sup'_le _ _ fun j _ => ?_)
  · exact (le_sup' (fun j => |cellGap dp (yesRate (q j) (pC h.1)) (yesRate (q j) (pR h.1)) (w h.1)|)
      (mem_univ h.2)).trans (le_sup' (fun C => univ.sup' univ_nonempty fun j =>
        |cellGap dp (yesRate (q j) (pC C)) (yesRate (q j) (pR C)) (w C)|) (mem_univ h.1))
  · exact le_sup' (fun h : G × J =>
      |cellGap dp (yesRate (q h.2) (pC h.1)) (yesRate (q h.2) (pR h.1)) (w h.1)|)
      (mem_univ (C, j))

end Eq1

/-! ### Mutual information -/

/-- The **mutual information** between the group label and the answer, `∑ p(x, y) PMI(x, y)`. The
sum has four terms: the group or the rest, with yes or no. -/
noncomputable def cellInformation (a b w : ℝ) : ℝ :=
  w * a * pmi (w * a) w (pooledRate a b w) 1 +
    w * (1 - a) * pmi (w * (1 - a)) w (1 - pooledRate a b w) 1 +
    (1 - w) * b * pmi ((1 - w) * b) (1 - w) (pooledRate a b w) 1 +
    (1 - w) * (1 - b) * pmi ((1 - w) * (1 - b)) (1 - w) (1 - pooledRate a b w) 1

/-- **Mutual information is an average divergence**: the KL divergence from each side's coin to the
pooled coin, weighted by the shares. -/
theorem cellInformation_eq_klDiv (h : IsCell a b w) : cellInformation a b w =
    w * klDiv (coin a) (coin (pooledRate a b w)) +
      (1 - w) * klDiv (coin b) (coin (pooledRate a b w)) := by
  simp only [cellInformation, klDiv, Fintype.sum_bool, coin, ite_true, Bool.false_eq_true,
    ite_false, pmi_share h.w_pos.ne', pmi_share h.rest_pos.ne']
  ring

/-- A coin with chance strictly between `0` and `1` gives both answers positive probability. -/
theorem coin_apply_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (s : Bool) : 0 < coin p s := by
  cases s
  · simpa [coin] using h1
  · simpa [coin] using h0

/-- **Mutual information is at least `2 w (1 - w) (a - b)²`.** We apply Pinsker's inequality to each
side's coin against the pooled coin. -/
theorem two_mul_sq_le_cellInformation (h : IsCell a b w) :
    2 * (w * (1 - w)) * (a - b) ^ 2 ≤ cellInformation a b w := by
  have pooled := coin_isProbabilityVector h.pooledRate_pos.le h.pooledRate_lt_one.le
  have positive := coin_apply_pos h.pooledRate_pos h.pooledRate_lt_one
  have group := pinsker_finite pooled (coin_isProbabilityVector h.a_pos.le h.a_lt.le) positive
  have rest := pinsker_finite pooled (coin_isProbabilityVector h.b_pos.le h.b_lt.le) positive
  rw [totalVariationDist_coin, sq_abs] at group rest
  have restSide : b - pooledRate a b w = -(w * (a - b)) := by
    rw [← pooledRate_sub_right]
    ring
  rw [sub_pooledRate_left] at group
  rw [restSide] at rest
  rw [cellInformation_eq_klDiv h]
  have first := mul_le_mul_of_nonneg_left group h.w_pos.le
  have second := mul_le_mul_of_nonneg_left rest h.rest_pos.le
  refine le_trans (le_of_eq ?_) (add_le_add first second)
  ring

/-- The KL divergence between two coins is at most `(a - p)² / (p (1 - p))`. -/
theorem klDiv_coin_le {a p : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (p0 : 0 < p) (p1 : p < 1) :
    klDiv (coin a) (coin p) ≤ (a - p) ^ 2 / (p * (1 - p)) := by
  have bound := klDiv_le_chiSq (coin_isProbabilityVector a0 a1).1 (coin_apply_pos p0 p1)
    ((coin_isProbabilityVector a0 a1).2.trans (coin_isProbabilityVector p0.le p1.le).2.symm)
  refine bound.trans (le_of_eq ?_)
  have q0 := (sub_pos.2 p1).ne'
  have p0' := p0.ne'
  simp only [Fintype.sum_bool, coin, ite_true, Bool.false_eq_true, ite_false]
  field_simp
  ring

/-- **Mutual information is at most the squared `τ_b` of the group**, `φ²`. -/
theorem cellInformation_le_kendall_sq (h : IsCell a b w) :
    cellInformation a b w ≤ kendall (w * a) w (pooledRate a b w) 1 ^ 2 := by
  have group := klDiv_coin_le h.a_pos.le h.a_lt.le h.pooledRate_pos h.pooledRate_lt_one
  have rest := klDiv_coin_le h.b_pos.le h.b_lt.le h.pooledRate_pos h.pooledRate_lt_one
  have restSide : b - pooledRate a b w = -(w * (a - b)) := by
    rw [← pooledRate_sub_right]
    ring
  rw [sub_pooledRate_left] at group
  rw [restSide] at rest
  rw [cellInformation_eq_klDiv h, kendall_group h, div_pow, mul_pow, sq_sqrt h.shares_pos.le,
    sq_sqrt h.pooledVar_pos.le]
  refine (add_le_add (mul_le_mul_of_nonneg_left group h.w_pos.le)
    (mul_le_mul_of_nonneg_left rest h.rest_pos.le)).trans (le_of_eq ?_)
  ring

/-- **The PMI gap has no upper bound.** For every number `B` there is an interior cell, with a group
that has half of the answers and rate `1/2`, whose PMI gap is above `B`. -/
theorem exists_cellGap_pmi_gt (B : ℝ) :
    ∃ b, IsCell (1 / 2) b (1 / 2) ∧ B < cellGap pmi (1 / 2) b (1 / 2) := by
  have small : exp (-|B|) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg B))
  have positive := exp_pos (-|B|)
  have cell : IsCell (1 / 2) (exp (-|B|) / 4) (1 / 2) := by constructor <;> linarith
  refine ⟨_, cell, ?_⟩
  have ratio : 1 / 2 / (exp (-|B|) / 4) = 2 * exp |B| := by
    rw [exp_neg]
    field_simp
    norm_num
  rw [cellGap_pmi cell, ratio, log_mul two_ne_zero (exp_pos _).ne', log_exp]
  linarith [log_pos one_lt_two, le_abs_self B]

/-! ### Sanity checks -/

/-- **Sanity check for Eq. 1.** There are four replies. The group's law is `(1/2, 1/4, 1/4, 0)` and
the rest's law is uniform. The first question holds for the first reply only, and its gap is `1/4`.
The second holds for the first and the last reply, and its gap is `0`. The optimal value of Eq. 1
over the two questions is `1/4`. -/
theorem discoveryValue_questions_nondegenerate :
    let pC : Fin 4 → ℝ := ![1 / 2, 1 / 4, 1 / 4, 0]
    let pR : Fin 4 → ℝ := fun _ => 1 / 4
    let q : Fin 2 → Fin 4 → Bool := ![![true, false, false, false], ![true, false, false, true]]
    IsProbabilityVector pC ∧ IsProbabilityVector pR ∧
      discoveryValue lawTV pC pR (Set.range fun j => questionAxis (q j)) = 1 / 4 := by
  intro pC pR q
  have lawC : IsProbabilityVector pC :=
    ⟨fun y => by fin_cases y <;> norm_num [pC], by norm_num [pC, Fin.sum_univ_four]⟩
  have lawR : IsProbabilityVector pR := ⟨fun y => by norm_num [pR], by norm_num [pR]⟩
  refine ⟨lawC, lawR, ?_⟩
  have rates : yesRate (q 0) pC = 1 / 2 ∧ yesRate (q 0) pR = 1 / 4 ∧
      yesRate (q 1) pC = 1 / 2 ∧ yesRate (q 1) pR = 1 / 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      norm_num [yesRate, axisMean, questionAxis, q, pC, pR, Fin.sum_univ_four]
  obtain ⟨c0, r0, c1, r1⟩ := rates
  rw [discoveryValue_questions (lawC.2.trans lawR.2.symm) (w := 1 / 2) (by norm_num) (by norm_num)]
  simp only [cellGap_dp_of_share (w := 1 / 2) (by norm_num) (by norm_num)]
  refine le_antisymm (sup'_le _ _ fun j _ => ?_) ?_
  · fin_cases j
    · norm_num [c0, r0, abs_of_pos]
    · norm_num [c1, r1]
  · refine le_trans (le_of_eq ?_) (le_sup' (fun j => |yesRate (q j) pC - yesRate (q j) pR|)
      (mem_univ (0 : Fin 2)))
    norm_num [c0, r0, abs_of_pos]

/-- **Sanity check for mutual information.** A group with half of the answers and rate `1/2`,
against a rest with rate `1/4`, forms an interior cell. Its mutual information is at least
`1/32`. -/
theorem cellInformation_nondegenerate :
    IsCell (1 / 2) (1 / 4) (1 / 2) ∧ 1 / 32 ≤ cellInformation (1 / 2) (1 / 4) (1 / 2) := by
  have cell : IsCell (1 / 2) (1 / 4) (1 / 2) := by constructor <;> norm_num
  refine ⟨cell, le_trans (le_of_eq ?_) (two_mul_sq_le_cellInformation cell)⟩
  norm_num

end LeanInterp.DifferentialTreatment
