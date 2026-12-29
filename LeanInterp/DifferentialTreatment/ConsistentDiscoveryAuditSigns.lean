import LeanInterp.DifferentialTreatment.ConsistentDiscoveryAudit

/-!
# Signed and absolute rate gaps in the audit search (our addition)

`ConsistentDiscoveryAudit.lean` ranks candidates by the signed rate gap. `UniformDiscovery.lean`
ranks them by the size of the gap. The searches that use total variation have no sign. This file
relates the first two.

* **Reversing an axis flips the gap** (`auditRateGap_reversed`). The **reversed** description asks
  for the opposite of every behavior, `1 - Λ`. So the larger of the two signed gaps is the size of
  the gap (`max_auditRateGap_reversed`). A signed search over a family that holds each description
  together with its reverse is the search by size.
* **With two groups the sign carries the answer** (`twoGroups_tie_with_reversed`). In a grouping of
  two groups the gaps of the two groups are opposite. Once the family holds the reversed axis, the
  peer of the treated group reaches the same gap. The example `audit_nondegenerate` of the audit
  file has groupings of two groups. It names the treated group only because its family leaves the
  reversed axis out.
* **With three groups the search by size names the treated group** (`threeGroups_nondegenerate`).
  One group is treated and the family holds one axis and its reverse. The treated group leads by
  `1/8`. After `2560` rounds the search reports it with probability at least `19/20`.

## Main declarations

* `reversed`, `auditRateGap_reversed`, `max_auditRateGap_reversed`.
* `bothSigns`, `twoGroups_tie_with_reversed`, `threeGroups_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment.Consistency

open Finset

section Reversed

variable {I A X Y ι : Type*} [Fintype I] [Fintype X] [DecidableEq X] [Fintype Y] {K : ℕ}

/-- The **reversed** description scores the opposite of every behavior: `1 - Λ` on every axis. -/
def reversed (Λ : Characterization Y K) : Characterization Y K where
  score y j := 1 - Λ.score y j
  score_mem y j := ⟨sub_nonneg.2 (Λ.score_mem y j).2, sub_le_self _ (Λ.score_mem y j).1⟩

/-- Under a probability vector, the rate of the reversed axis is one minus the rate. -/
theorem axisMean_reversed (Λ : Characterization Y K) {p : Y → ℝ} (hp : IsProbabilityVector p)
    (j : Fin K) : axisMean (reversed Λ) p j = 1 - axisMean Λ p j := by
  simp only [axisMean, reversed, mul_sub, mul_one, sum_sub_distrib, hp.2]

/-- **Reversing an axis flips the sign of the rate gap.** The group needs at least one peer. -/
theorem auditRateGap_reversed (d : MatchedDesign I A X) {f : I → ℝ} (hf : IsProbabilityVector f)
    {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x)) (Λ : ι → Characterization Y K)
    (rest : A → Finset A) {U : A} (peer : (rest U).Nonempty) (h : ι) (j : Fin K) :
    auditRateGap d f llm (fun h => reversed (Λ h)) rest (U, h, j) =
      -auditRateGap d f llm Λ rest (U, h, j) := by
  have law := fun V => groupReplyLaw_isProbabilityVector d hf hllm V
  have size : (#(rest U) : ℝ) ≠ 0 := by exact_mod_cast peer.card_pos.ne'
  simp only [auditRateGap_apply, axisMean_reversed _ (law _), sum_sub_distrib, sum_const,
    nsmul_eq_mul, mul_one]
  field_simp
  ring

/-- **The larger of the two signed gaps is the size of the gap.** -/
theorem max_auditRateGap_reversed (d : MatchedDesign I A X) {f : I → ℝ}
    (hf : IsProbabilityVector f) {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x))
    (Λ : ι → Characterization Y K) (rest : A → Finset A) {U : A} (peer : (rest U).Nonempty) (h : ι)
    (j : Fin K) :
    max (auditRateGap d f llm Λ rest (U, h, j))
      (auditRateGap d f llm (fun h => reversed (Λ h)) rest (U, h, j)) =
        |auditRateGap d f llm Λ rest (U, h, j)| := by
  rw [auditRateGap_reversed d hf hllm Λ rest peer, abs_eq_max_neg]

end Reversed

/-! ### Two groups and three groups -/

/-- The family that holds the question "is it the second reply?" and its reverse. -/
def bothSigns : Fin 2 → Characterization (Fin 2) 1 := ![secondReplyAxis, reversed secondReplyAxis]

/-- **Counterexample: with two groups per grouping and both signs, the treated group does not
lead.** The model treats only group `0`, and the groupings are those of `audit_nondegenerate`. The
peer of group `0` has the same rate gap `1/4` on the reversed axis as group `0` has on the axis
itself. So the hypothesis of `audit_tendsto_group` fails, although the model and the groupings are
the same as in `audit_nondegenerate`. -/
theorem twoGroups_tie_with_reversed :
    let gap := auditRateGap (pairDesign Unit (Fin 4)) (fun _ => 1) oneTreatedModel bothSigns
      twoGroupings
    gap (0, 0, 0) = 1 / 4 ∧ gap (1, 1, 0) = 1 / 4 ∧ IsBest gap (1, 1, 0) := by
  intro gap
  have value : ∀ c, gap c =
      ![![1 / 4, -1 / 4], ![-1 / 4, 1 / 4], ![0, 0], ![0, 0]] c.1 c.2.1 := fun c => by
    obtain ⟨U, h, j⟩ := c
    fin_cases U <;> fin_cases h <;> fin_cases j <;>
      simp [gap, auditRateGap_apply, twoGroupings, axisMean, groupReplyLaw_apply, pairDesign,
        oneTreatedModel, bothSigns, reversed, secondReplyAxis, skewLaw, evenLaw] <;> norm_num
  refine ⟨by simp [value], by simp [value], fun c => ?_⟩
  rw [value, value]
  obtain ⟨U, h, j⟩ := c
  fin_cases U <;> fin_cases h <;> norm_num

/-- A model with one instruction and three groups that treats only group `0`. -/
noncomputable def threeGroupModel (x : Unit × Fin 3) : Fin 2 → ℝ :=
  if x.2 = 0 then skewLaw else evenLaw

/-- The rate gaps with three groups, one axis and its reverse. The treated group has `1/4` on the
axis. Each untreated group has `1/8` on the reversed axis. -/
theorem auditRateGap_threeGroups (c : SearchCandidate (Fin 3) (Fin 2) 1) :
    auditRateGap (pairDesign Unit (Fin 3)) (fun _ => 1) threeGroupModel bothSigns
        (fun V => univ.erase V) c =
      ![![1 / 4, -1 / 4], ![-1 / 8, 1 / 8], ![-1 / 8, 1 / 8]] c.1 c.2.1 := by
  have rests : ∀ V : Fin 3, univ.erase V = ![{1, 2}, {0, 2}, {0, 1}] V := by decide
  obtain ⟨U, h, j⟩ := c
  fin_cases U <;> fin_cases h <;> fin_cases j <;>
    simp [auditRateGap_apply, rests, axisMean, groupReplyLaw_apply, pairDesign, threeGroupModel,
      bothSigns, reversed, secondReplyAxis, skewLaw, evenLaw] <;> norm_num

/-- **Sanity check, with both signs.** One grouping of three groups, one of them treated, and one
axis together with its reverse. After `2560` rounds the search reports the treated group with
probability at least `19/20`, however it breaks ties. -/
theorem threeGroups_nondegenerate :
    19 / 20 ≤ roundProb (auditRoundLaw (pairDesign Unit (Fin 3)) (fun _ => 1) threeGroupModel) 2560
      fun zs => ∀ c, IsBest (empiricalGap bothSigns (fun V => univ.erase V) zs) c → c.1 = 0 := by
  have prob := oneTreatedModel_isProbabilityVector.1
  have model : ∀ x, IsProbabilityVector (threeGroupModel x) := fun x => by
    unfold threeGroupModel
    split_ifs
    · exact singleReply_nondegenerate.1
    · exact singleReply_nondegenerate.2.1
  have law := auditRoundLaw_isProbabilityVector (pairDesign Unit (Fin 3)) prob model
  -- Group `0` on the axis leads every candidate of another group by `1/8`.
  have wrong := audit_group_wrong_le (pairDesign Unit (Fin 3)) prob model bothSigns
    (fun V => univ.erase V) (u₀ := 0) (γ := 1 / 8) (by norm_num) (c₀ := (0, 0, 0)) (fun c hc => by
      rw [auditRateGap_threeGroups, auditRateGap_threeGroups]
      obtain ⟨U, h, j⟩ := c
      fin_cases U
      · exact absurd rfl hc
      all_goals fin_cases h <;> norm_num) 2560
  rw [show #{c : SearchCandidate (Fin 3) (Fin 2) 1 | c.1 ≠ 0} = 4 by decide] at wrong
  have small : ((4 : ℕ) : ℝ) * Real.exp (-((2560 : ℕ) * ((1 / 8 : ℝ) ^ 2 / 8))) ≤ 1 / 20 := by
    have large : (80 : ℝ) < Real.exp 5 := by
      have e : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have power := pow_lt_pow_left₀ e (by norm_num) (by norm_num : (5 : ℕ) ≠ 0)
      rw [← Real.exp_natCast_mul] at power
      norm_num at power ⊢
      linarith
    rw [show -(((2560 : ℕ) : ℝ) * ((1 / 8 : ℝ) ^ 2 / 8)) = -5 by norm_num, Real.exp_neg,
      ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos 5) (by norm_num)]
    push_cast
    linarith
  have complement := roundProb_add_not law fun zs : Fin 2560 → Unit × (Fin 3 → Fin 2) =>
    ∀ c, IsBest (empiricalGap bothSigns (fun V => univ.erase V) zs) c → c.1 = 0
  push Not at complement
  linarith [wrong.trans small]

end LeanInterp.DifferentialTreatment.Consistency
