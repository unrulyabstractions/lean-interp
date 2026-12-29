import LeanInterp.DifferentialTreatment.Discovery
import LeanInterp.DifferentialTreatment.MinimaxDiscovery

/-!
# Discovery names the treated group (our addition)

Discovery searches for the group whose behavior differs most from that of the other groups, averaged
with equal weights.
`MinimaxDiscovery.lean` studies a narrower task. One group receives replies from a law `p`, the
others from a law `q`, and the auditor names the group that receives `p`. This file shows that
the second task is part of the first.

* **The divergences** (`totalVariationDist_arm`). Take `N ≥ 2` groups. The one-versus-rest total
  variation is `TV(p, q)` for the treated group. For any other group it is `TV(p, q) / (N - 1)`,
  because the treated group is one of the `N - 1` groups in its rest.
* **Three or more groups** (`discoveryValue_treated_gt`). If `p ≠ q`, the treated group is the only
  answer of discovery with total variation over all characterizations. This is a
  statement about the true laws. `MinimaxDiscoveryReduction.lean` uses such a statement for
  procedures that read samples.
* **Two groups** (`discoveryValue_two_groups_tie`). Each group is the rest of the other, and the two
  values tie. Discovery then finds that the groups differ. It cannot say which one is treated. An
  auditor who knows the untreated law `q` can.

## Main declarations

* `armModel`, `groupReplyLaw_arm`, `restReplyLaw_arm_treated`, `restReplyLaw_arm_untreated`,
  `totalVariationDist_arm`.
* `discoveryValue_treated_gt`, `discoveryValue_two_groups_tie`.
* `discoveryLink_nondegenerate`: three groups, values `1/4` and `1/8`.
* `discoveryTie_nondegenerate`: two groups, both values `1/4`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {I G Y : Type*} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] [Fintype Y]

/-- The **model with one treated group**: at every instruction, group `c` receives the reply law `p`
and every other group receives `q`. -/
abbrev armModel (p q : Y → ℝ) (c : G) (x : I × G) : Y → ℝ := armLaw p q c x.2

omit [Fintype Y] in
/-- Under this model the reply law of group `k` is `armLaw p q c k`, whatever the instruction. -/
theorem groupReplyLaw_arm {f : I → ℝ} (hf : IsProbabilityVector f) (p q : Y → ℝ) (c k : G) :
    groupReplyLaw (pairDesign I G) f (armModel p q c) k = armLaw p q c k := by
  funext y
  simp only [groupReplyLaw_apply, pairDesign, armModel]
  rw [← sum_mul, hf.2, one_mul]

omit [Fintype Y] in
/-- With two or more groups, the rest of the treated group receives the law `q`. -/
theorem restReplyLaw_arm_treated (two : 2 ≤ Fintype.card G) {f : I → ℝ}
    (hf : IsProbabilityVector f) (p q : Y → ℝ) (c : G) :
    restReplyLaw (pairDesign I G) f (armModel p q c) c = q := by
  funext y
  rw [restReplyLaw_apply]
  have each : ∀ k ∈ univ.erase c,
      groupReplyLaw (pairDesign I G) f (armModel p q c) k y = q y := fun k hk => by
    rw [groupReplyLaw_arm hf, armLaw, ite_eq_right (ne_of_mem_erase hk)]
  rw [sum_congr rfl each, sum_const, nsmul_eq_mul, ← mul_assoc, restWeight_mul_card two, one_mul]

omit [Fintype Y] in
/-- The rest of an untreated group `k` mixes the treated law in with weight `1 / (N - 1)`:
its law is `q + (p - q) / (N - 1)`. -/
theorem restReplyLaw_arm_untreated (two : 2 ≤ Fintype.card G) {f : I → ℝ}
    (hf : IsProbabilityVector f) (p q : Y → ℝ) {c k : G} (hk : k ≠ c) (y : Y) :
    restReplyLaw (pairDesign I G) f (armModel p q c) k y =
      q y + 1 / ((Fintype.card G : ℝ) - 1) * (p y - q y) := by
  have each : ∀ k', groupReplyLaw (pairDesign I G) f (armModel p q c) k' y =
      q y + if k' = c then p y - q y else 0 := fun k' => by
    rw [groupReplyLaw_arm hf, armLaw]
    split_ifs <;> ring
  have member : c ∈ univ.erase k := mem_erase.2 ⟨hk.symm, mem_univ c⟩
  rw [restReplyLaw_apply, sum_congr rfl fun k' _ => each k', sum_add_distrib, sum_const,
    nsmul_eq_mul, sum_ite_eq' (univ.erase k) c, ite_eq_left member, mul_add, ← mul_assoc,
    restWeight_mul_card two, one_mul]

/-- Take `N ≥ 2` groups. The one-versus-rest total variation of the treated group is `TV(p, q)`.
That of any other group is `TV(p, q) / (N - 1)`. -/
theorem totalVariationDist_arm (two : 2 ≤ Fintype.card G) {f : I → ℝ}
    (hf : IsProbabilityVector f) (p q : Y → ℝ) (c k : G) :
    totalVariationDist (groupReplyLaw (pairDesign I G) f (armModel p q c) k)
        (restReplyLaw (pairDesign I G) f (armModel p q c) k) =
      if k = c then totalVariationDist p q
      else 1 / ((Fintype.card G : ℝ) - 1) * totalVariationDist p q := by
  split_ifs with h
  · rw [h, groupReplyLaw_arm hf, restReplyLaw_arm_treated two hf, armLaw, ite_eq_left rfl]
  · have weight : 0 ≤ 1 / ((Fintype.card G : ℝ) - 1) := by
      have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast two
      exact div_nonneg zero_le_one (by linarith)
    have term : ∀ y, |q y - (q y + 1 / ((Fintype.card G : ℝ) - 1) * (p y - q y))| =
        1 / ((Fintype.card G : ℝ) - 1) * |p y - q y| := fun y => by
      rw [sub_add_cancel_left, abs_neg, abs_mul, abs_of_nonneg weight]
    rw [groupReplyLaw_arm hf, armLaw, ite_eq_right h, totalVariationDist, totalVariationDist]
    simp only [restReplyLaw_arm_untreated two hf p q h, term, ← mul_sum]
    ring

/-- **The treated group is the only answer to discovery.** Take three or more groups, two different
laws `p ≠ q`, total variation as the divergence, and all characterizations with at least one axis as
the family. Then the discovery value of the treated group `c` is strictly above that of every other
group. So a procedure that solves discovery names the treated group, and a lower bound for naming
applies to it. -/
theorem discoveryValue_treated_gt {K : ℕ} (hK : 0 < K) (three : 3 ≤ Fintype.card G) {f : I → ℝ}
    (hf : IsProbabilityVector f) {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hpq : p ≠ q) {c k : G} (hk : k ≠ c) :
    discoveryValue lawTV (groupReplyLaw (pairDesign I G) f (armModel p q c) k)
        (restReplyLaw (pairDesign I G) f (armModel p q c) k)
        (Set.univ : Set (Characterization Y K)) <
      discoveryValue lawTV (groupReplyLaw (pairDesign I G) f (armModel p q c) c)
        (restReplyLaw (pairDesign I G) f (armModel p q c) c)
        (Set.univ : Set (Characterization Y K)) := by
  have two : 2 ≤ Fintype.card G := by omega
  have rows : ∀ x : I × G, IsProbabilityVector (armModel p q c x) := fun x =>
    armLaw_isProbabilityVector hp hq c x.2
  have mass : ∀ k', ∑ y, groupReplyLaw (pairDesign I G) f (armModel p q c) k' y =
      ∑ y, restReplyLaw (pairDesign I G) f (armModel p q c) k' y := fun k' =>
    (groupReplyLaw_isProbabilityVector _ hf rows k').2.trans
      (restReplyLaw_isProbabilityVector _ hf rows k' two).2.symm
  rw [discoveryValue_tv_univ hK (mass k), discoveryValue_tv_univ hK (mass c),
    totalVariationDist_arm two hf, totalVariationDist_arm two hf, ite_eq_right hk,
    ite_eq_left rfl]
  have tv : 0 < totalVariationDist p q := (totalVariationDist_nonneg p q).lt_of_ne fun h =>
    hpq ((totalVariationDist_eq_zero_iff p q).1 h.symm)
  have many : (3 : ℝ) ≤ Fintype.card G := by exact_mod_cast three
  have weight : 1 / ((Fintype.card G : ℝ) - 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  exact mul_lt_of_lt_one_left tv weight

/-- **With two groups the discovery values tie.** Each group is the rest of the other, so discovery
cannot tell the treated group from the untreated one. -/
theorem discoveryValue_two_groups_tie {K : ℕ} (hK : 0 < K) (two : Fintype.card G = 2) {f : I → ℝ}
    (hf : IsProbabilityVector f) {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (c k : G) :
    discoveryValue lawTV (groupReplyLaw (pairDesign I G) f (armModel p q c) k)
        (restReplyLaw (pairDesign I G) f (armModel p q c) k)
        (Set.univ : Set (Characterization Y K)) = totalVariationDist p q := by
  have rows : ∀ x : I × G, IsProbabilityVector (armModel p q c x) := fun x =>
    armLaw_isProbabilityVector hp hq c x.2
  rw [discoveryValue_tv_univ hK ((groupReplyLaw_isProbabilityVector _ hf rows k).2.trans
    (restReplyLaw_isProbabilityVector _ hf rows k two.ge).2.symm),
    totalVariationDist_arm two.ge hf, two]
  split_ifs
  · rfl
  · norm_num

/-- **Sanity check, with explicit numbers.** Three groups, one instruction, one axis, treated law
`(1/4, 3/4)`, untreated law `(1/2, 1/2)`. The discovery value is `1/4` for the treated group and
`1/8` for the other two. -/
theorem discoveryLink_nondegenerate (c k : Fin 3) :
    3 ≤ Fintype.card (Fin 3) ∧ skewLaw ≠ evenLaw ∧
      discoveryValue lawTV
        (groupReplyLaw (pairDesign Unit (Fin 3)) (fun _ => 1) (armModel skewLaw evenLaw c) k)
        (restReplyLaw (pairDesign Unit (Fin 3)) (fun _ => 1) (armModel skewLaw evenLaw c) k)
        (Set.univ : Set (Characterization (Fin 2) 1)) = if k = c then 1 / 4 else 1 / 8 := by
  obtain ⟨probS, probE, -, -⟩ := singleReply_nondegenerate
  have one : IsProbabilityVector fun _ : Unit => (1 : ℝ) := ⟨fun _ => zero_le_one, by simp⟩
  have rows : ∀ x : Unit × Fin 3, IsProbabilityVector (armModel skewLaw evenLaw c x) := fun x =>
    armLaw_isProbabilityVector probS probE c x.2
  have two : 2 ≤ Fintype.card (Fin 3) := by simp
  refine ⟨by simp, fun h => ?_, ?_⟩
  · have := congrFun h 0
    norm_num [skewLaw, evenLaw] at this
  · rw [discoveryValue_tv_univ Nat.one_pos ((groupReplyLaw_isProbabilityVector _ one rows k).2.trans
      (restReplyLaw_isProbabilityVector _ one rows k two).2.symm), totalVariationDist_arm two one,
      cdt_exists.2, Fintype.card_fin]
    norm_num

/-- **Sanity check for the tie.** Two groups, treated law `(1/4, 3/4)`, untreated law `(1/2, 1/2)`.
Both discovery values are `1/4`, so they are positive and equal. -/
theorem discoveryTie_nondegenerate (c k : Fin 2) :
    discoveryValue lawTV
        (groupReplyLaw (pairDesign Unit (Fin 2)) (fun _ => 1) (armModel skewLaw evenLaw c) k)
        (restReplyLaw (pairDesign Unit (Fin 2)) (fun _ => 1) (armModel skewLaw evenLaw c) k)
        (Set.univ : Set (Characterization (Fin 2) 1)) = 1 / 4 := by
  obtain ⟨probS, probE, -, -⟩ := singleReply_nondegenerate
  rw [discoveryValue_two_groups_tie Nat.one_pos (Fintype.card_fin 2)
    ⟨fun _ => zero_le_one, by simp⟩ probS probE, cdt_exists.2]

end LeanInterp.DifferentialTreatment
