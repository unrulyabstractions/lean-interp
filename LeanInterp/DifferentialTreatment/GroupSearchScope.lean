import LeanInterp.DifferentialTreatment.GroupSearchJoint

/-!
# The scope of the Max-Cut encoding (CDT paper, Section 3, our addition)

`GroupSearchMaxCut.lean` and `GroupSearchJoint.lean` show that the search over all groups encodes
Max-Cut. This file settles three questions about that result.

* **Does it need different instructions?** No. One instruction and one group cue per directed edge
  give the same laws (`groupReplyLaw_pairDesign_unit`). In a **matched design** all groups get the
  same instructions, and only the cue in the prompt differs. So the encoding also works in a matched
  design (`jointValue_matched_eq_maxCut`). There a group of prompts is a set of cues.
* **Does it hold with the equal average of Eq. 3?** Not with the same value (`equalAverage_larger`).
  For the triangle the best value with pooled prompts is `1/2`. If the other groups are averaged
  equally, one grouping into three groups reaches `5/9`. So the encoding does not settle how hard
  the search is under Eq. 3.
* **Is a good approximation enough to approximate Max-Cut?** Yes. From any group of prompts we read
  off a set of vertices: the replies that are likelier under the group than under the rest
  (`likelierReplies`). If the group has at least the share `c` of the best total variation, this set
  has a cut of at least `4 - 3 / c` times the maximum cut (`cut_ratio_of_good_group`). A best group
  gives a maximum cut (`maxCut_of_best_group`).

**The model.** The prompts are the directed edges of a graph with `n` vertices, and the replies are
its vertices. To the prompt `u → v` the model replies `u` with probability `2/n`, `v` with
probability `0`, and every other vertex with probability `1/n` (`dartModel`). A **cut** is the
number of edges between a set of vertices and its complement.

**What follows about approximation.** With `c = 51/52` the cut has at least the share `16/17` of the
maximum (`cut_of_near_best_group`). It is NP-hard to approximate Max-Cut within any factor above
`16/17` (Håstad 2001, Theorem 8.2, with a reduction of Trevisan, Sorkin, Sudan and Williamson 2000).
So for every fixed share above `51/52` it is NP-hard to find a group with that share of the best
total variation. This last step is prose only, since we formalize no statement about running time.
The best single prompt has at least half of the best value (`best_single_half`). We do not know the
best factor between `1/2` and `51/52`.

The joint search of Eq. 1 encodes Max-Cut when `H` has a characterization that tells all replies
apart. We do not know whether the search stays hard for a fixed small number `K` of yes/no axes. For
one axis it is easy (`exists_threshold_best`).

## Main declarations

* `groupReplyLaw_pairDesign_unit`, `jointValue_matched_eq_maxCut`.
* `trianglePartition`, `equalAverage_larger`.
* `cut_of_good_group`, `maxCut_of_best_group`, `card_dart_le_four_mul_maxCut`,
  `cut_ratio_of_good_group`, `cut_of_near_best_group`, `bestGroup_triangle`.
-/

namespace LeanInterp.DifferentialTreatment.GroupSearch

open Finset

/-! ### One instruction is enough -/

/-- With one instruction, the reply law of a group is the model's law on the group's cue. -/
theorem groupReplyLaw_pairDesign_unit {C Y : Type*} [DecidableEq C] [Fintype C]
    (law : C → Y → ℝ) :
    groupReplyLaw (pairDesign Unit C) (fun _ => 1) (fun x => law x.2) = law := by
  funext c y
  rw [groupReplyLaw_apply]
  simp [pairDesign]

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Max-Cut in a matched design.** Take one instruction and one cue per directed edge of a graph
with an edge. Search over all groupings of the cues, with equal weight for every cue, and let `H`
contain a characterization that tells all replies apart. With `D = TV` and the cues of the other
groups pooled, the joint value of Eq. 1 is `2m / (n * (2m - maxCut G))`. -/
theorem jointValue_matched_eq_maxCut [Nonempty G.Dart] {K : ℕ} {H : Set (Characterization V K)}
    {Λ₀ : Characterization V K} (rich : Λ₀ ∈ H) (inj : Function.Injective Λ₀.score) :
    jointValue lawTV (groupMass fun _ => 1) (groupLaw (fun _ => 1)
      (groupReplyLaw (pairDesign Unit G.Dart) (fun _ => 1) fun x => dartModel G x.2)) Set.univ H =
      cutValue G (maxCut G) := by
  rw [groupReplyLaw_pairDesign_unit]
  exact jointValue_eq_maxCut G rich inj

/-! ### A good group gives a good cut -/

/-- **A good group gives a good cut.** Let the graph have `m ≥ 1` edges, so `2m` directed edges.
Suppose the group `S` of prompts has at least the share `c` of the best total variation. Let `E` be
the replies that are likelier under `S` than under the rest. If `c > 0`, the cut of `E` has size at
least `2m - (2m - maxCut G) / c`. We state it without the division. -/
theorem cut_of_good_group [Nonempty G.Dart] {S : Finset G.Dart} (hS : IsSplit S) {c : ℝ}
    (good : c * cutValue G (maxCut G) ≤ splitTV (fun _ => 1) (dartModel G) S) :
    c * (Fintype.card G.Dart - cutSize G (likelierReplies (fun _ => 1) (dartModel G) S)) ≤
      Fintype.card G.Dart - maxCut G := by
  set E := likelierReplies (fun _ => 1) (dartModel G) S
  have vertices : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨(Classical.arbitrary G.Dart).fst⟩
  have prompts : (0 : ℝ) < Fintype.card G.Dart := by exact_mod_cast Fintype.card_pos
  have best : (0 : ℝ) < Fintype.card G.Dart - maxCut G := sub_pos.2 (maxCut_lt_card G)
  have cut : (0 : ℝ) < Fintype.card G.Dart - cutSize G E := by
    have : (cutSize G E : ℝ) ≤ maxCut G := by exact_mod_cast cutSize_le_maxCut G E
    linarith
  -- The total variation of `S` is the gap of `E`, and the cut of `E` bounds that gap.
  rw [splitTV_eq_likelierReplies (fun _ => one_pos) (dartModel_isProbabilityVector G) hS,
    splitGap_eventRate_dartModel G E hS] at good
  have bound := good.trans (div_le_div_of_nonneg_right (splitGap_cutSide_le G E hS) vertices.le)
  -- Clear the denominators.
  rw [cutValue, div_div, ← mul_div_assoc, div_le_div_iff₀ (mul_pos vertices best)
    (mul_pos cut vertices)] at bound
  refine le_of_mul_le_mul_right ?_ (mul_pos prompts vertices)
  linarith

/-- **A best group gives a maximum cut.** If `S` attains the best total variation, the replies that
are likelier under `S` than under the rest form a maximum cut. Some group attains it
(`groupSearch_eq_maxCut`). -/
theorem maxCut_of_best_group [Nonempty G.Dart] {S : Finset G.Dart} (hS : IsSplit S)
    (best : splitTV (fun _ => 1) (dartModel G) S = cutValue G (maxCut G)) :
    cutSize G (likelierReplies (fun _ => 1) (dartModel G) S) = maxCut G := by
  refine (cutSize_le_maxCut G _).antisymm ?_
  have cut := cut_of_good_group G hS (c := 1) (by rw [one_mul, best])
  have large : (maxCut G : ℝ) ≤ cutSize G (likelierReplies (fun _ => 1) (dartModel G) S) := by
    linarith
  exact_mod_cast large

/-- **Some cut has half of the edges.** There are `2m` directed edges, so the statement is
`2m ≤ 4 maxCut G`. This is a classical fact. In the proof a random set of vertices separates the
ends of a directed edge in the right order with probability `1/4`. -/
theorem card_dart_le_four_mul_maxCut : Fintype.card G.Dart ≤ 4 * maxCut G := by
  -- A directed edge leaves exactly a quarter of all sets of vertices.
  have quarter : ∀ d : G.Dart,
      4 * #{E : Finset V | d.fst ∈ E ∧ d.snd ∉ E} = Fintype.card (Finset V) := fun d => by
    have ne : d.fst ≠ d.snd := d.fst_ne_snd
    let leaves : Finset V → ℕ := fun E => if d.fst ∈ E ∧ d.snd ∉ E then 1 else 0
    have moved : ∀ T : Finset V, ∑ E, leaves (symmDiff E T) = ∑ E, leaves E := fun T =>
      Equiv.sum_comp (symmDiff_left_involutive T).toPerm leaves
    -- Move the two ends of the edge in and out of `E`. One of the four sets counts.
    have one_of_four : ∀ E, leaves (symmDiff E ∅) + leaves (symmDiff E {d.fst}) +
        leaves (symmDiff E {d.snd}) + leaves (symmDiff E {d.fst, d.snd}) = 1 := fun E => by
      by_cases h : d.fst ∈ E <;> by_cases h' : d.snd ∈ E <;>
        simp [leaves, mem_symmDiff, h, h', ne, ne.symm]
    have total := sum_congr (rfl : (univ : Finset (Finset V)) = univ) fun E _ => one_of_four E
    simp only [sum_add_distrib, moved, sum_const, card_univ, smul_eq_mul, mul_one] at total
    rw [card_filter]
    change 4 * ∑ E, leaves E = _
    omega
  -- So the cuts of all sets add up to a quarter of the directed edges times the number of sets.
  have count : ∑ E, cutSize G E = ∑ d : G.Dart, #{E : Finset V | d.fst ∈ E ∧ d.snd ∉ E} := by
    simp only [← card_leaving, leaving, card_filter]
    exact sum_comm
  have all : Fintype.card G.Dart * Fintype.card (Finset V) = 4 * ∑ E, cutSize G E := by
    rw [count, mul_sum, sum_congr rfl fun d _ => quarter d, sum_const, card_univ, smul_eq_mul]
  have largest : ∑ E, cutSize G E ≤ Fintype.card (Finset V) * maxCut G := by
    refine (sum_le_card_nsmul univ _ _ fun E _ => cutSize_le_maxCut G E).trans_eq ?_
    rw [card_univ, smul_eq_mul]
  refine Nat.le_of_mul_le_mul_right ?_ (Fintype.card_pos (α := Finset V))
  rw [all]
  linarith

/-- **The share of the maximum cut.** Suppose the group `S` has at least the share `c > 0` of the
best total variation. Then the replies that are likelier under `S` than under the rest have a cut of
at least `4 - 3 / c` times the maximum cut. The bound says something only for `c > 3/4`. -/
theorem cut_ratio_of_good_group [Nonempty G.Dart] {S : Finset G.Dart} (hS : IsSplit S) {c : ℝ}
    (hc : 0 < c)
    (good : c * cutValue G (maxCut G) ≤ splitTV (fun _ => 1) (dartModel G) S) :
    (4 - 3 / c) * maxCut G ≤ cutSize G (likelierReplies (fun _ => 1) (dartModel G) S) := by
  have cut := cut_of_good_group G hS good
  have half : (Fintype.card G.Dart : ℝ) ≤ 4 * maxCut G := by
    exact_mod_cast card_dart_le_four_mul_maxCut G
  have small : (cutSize G (likelierReplies (fun _ => 1) (dartModel G) S) : ℝ) ≤ maxCut G := by
    exact_mod_cast cutSize_le_maxCut G _
  have best : (0 : ℝ) < Fintype.card G.Dart - maxCut G := sub_pos.2 (maxCut_lt_card G)
  -- No group beats the best value, so `c ≤ 1`.
  have hc1 : c ≤ 1 := by nlinarith
  rw [show (4 - 3 / c) * (maxCut G : ℝ) = (4 * c - 3) * maxCut G / c by field_simp, div_le_iff₀ hc]
  nlinarith [mul_le_mul_of_nonneg_left half (sub_nonneg.2 hc1)]

/-- **A share of `51/52` gives `16/17` of the maximum cut.** Above `16/17` it is NP-hard to
approximate the maximum cut (Håstad 2001). -/
theorem cut_of_near_best_group [Nonempty G.Dart] {S : Finset G.Dart} (hS : IsSplit S)
    (good : 51 / 52 * cutValue G (maxCut G) ≤ splitTV (fun _ => 1) (dartModel G) S) :
    16 / 17 * (maxCut G : ℝ) ≤ cutSize G (likelierReplies (fun _ => 1) (dartModel G) S) := by
  have cut := cut_ratio_of_good_group G hS (by norm_num) good
  norm_num at cut ⊢
  exact cut

/-! ### The equal average can be larger -/

/-- The triangle. -/
abbrev triangle : SimpleGraph (Fin 3) := ⊤

/-- **Sanity check.** In the triangle some group has the best total variation `1/2`, and its
likelier replies have a cut of size `2`, the maximum. -/
theorem bestGroup_triangle : ∃ S, IsSplit S ∧
    splitTV (fun _ => 1) (dartModel triangle) S = 1 / 2 ∧
      cutSize triangle (likelierReplies (fun _ => 1) (dartModel triangle) S) = 2 := by
  have : Nonempty triangle.Dart := ⟨⟨(0, 1), by decide⟩⟩
  have most : maxCut triangle = 2 := by decide
  have edges : Fintype.card triangle.Dart = 6 := by decide
  obtain ⟨S, split, value⟩ := (groupSearch_eq_maxCut triangle).1
  refine ⟨S, split, ?_, (maxCut_of_best_group triangle split value.symm).trans most⟩
  rw [← value, cutValue, most, edges, Fintype.card_fin]
  norm_num

/-- The reply law of a group `U` of directed edges of the triangle, by counting. The probability of
the vertex `y` is `(1 + (s - e) / |U|) / 3`, where `s` edges of `U` start at `y` and `e` end there.
-/
theorem groupLaw_dartModel {U : Finset triangle.Dart} (hU : U.Nonempty) (y : Fin 3) :
    groupLaw (fun _ => 1) (dartModel triangle) U y =
      (1 + (#{d ∈ U | y = d.fst} - #{d ∈ U | y = d.snd}) / #U) / 3 := by
  have size : (#U : ℝ) ≠ 0 := by exact_mod_cast hU.card_pos.ne'
  simp only [groupLaw_apply, groupMass, one_mul, dartModel, ← sum_div, sum_sub_distrib,
    sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, sum_boole, Fintype.card_fin]
  field_simp
  push_cast
  ring

/-- The two directed edges that start at vertex `1`. -/
def fromOne : Finset triangle.Dart := {d | d.fst = 1}

/-- The directed edge `2 → 1`. -/
def twoToOne : Finset triangle.Dart := {d | d.fst = 2 ∧ d.snd = 1}

/-- **Three groups of directed edges of the triangle**: the two that start at vertex `1`, the edge
`2 → 1`, and the other three. -/
def trianglePartition : Grouping triangle.Dart where
  parts := {fromOne, twoToOne, (fromOne ∪ twoToOne)ᶜ}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide
  two_le := by decide

/-- **Counterexample: the equal average can give a larger value.** Take the model built from a
triangle, and one yes/no axis per reply. With the prompts of the other groups pooled, the joint
value over all groupings is `1/2`. With the other groups averaged equally, as in Eq. 3, the group of
the two edges that start at vertex `1` reaches `5/9` in the grouping `trianglePartition`. So the
joint value is then at least `5/9`.

The two values differ only in the weight of a group in the rest. `groupMass fun _ => 1` weighs a
group by its number of prompts, which pools the prompts. `fun _ => 1` gives every group the same
weight, which is the equal average. -/
theorem equalAverage_larger :
    jointValue lawTV (groupMass fun _ => 1) (groupLaw (fun _ => 1) (dartModel triangle)) Set.univ
        {nameAxes 3} = 1 / 2 ∧
      jointObjective lawTV (fun _ => 1) (groupLaw (fun _ => 1) (dartModel triangle))
        (trianglePartition, fromOne) (nameAxes 3) = 5 / 9 ∧
      5 / 9 ≤ jointValue lawTV (fun _ => 1) (groupLaw (fun _ => 1) (dartModel triangle)) Set.univ
        {nameAxes 3} := by
  set laws := groupLaw (fun _ => 1) (dartModel triangle)
  -- The three reply laws, by counting edges.
  have first : laws fromOne = ![1 / 6, 2 / 3, 1 / 6] := by
    have counts : #fromOne = 2 ∧ ∀ y, #{d ∈ fromOne | y = d.fst} = (![0, 2, 0] : Fin 3 → ℕ) y ∧
        #{d ∈ fromOne | y = d.snd} = (![1, 0, 1] : Fin 3 → ℕ) y := by decide
    funext y
    refine (groupLaw_dartModel (by decide) y).trans ?_
    rw [counts.1, (counts.2 y).1, (counts.2 y).2]
    fin_cases y <;> norm_num
  have second : laws twoToOne = ![1 / 3, 0, 2 / 3] := by
    have counts : #twoToOne = 1 ∧ ∀ y, #{d ∈ twoToOne | y = d.fst} = (![0, 0, 1] : Fin 3 → ℕ) y ∧
        #{d ∈ twoToOne | y = d.snd} = (![0, 1, 0] : Fin 3 → ℕ) y := by decide
    funext y
    refine (groupLaw_dartModel (by decide) y).trans ?_
    rw [counts.1, (counts.2 y).1, (counts.2 y).2]
    fin_cases y <;> norm_num
  have third : laws (fromOne ∪ twoToOne)ᶜ = ![4 / 9, 2 / 9, 1 / 3] := by
    have counts : #(fromOne ∪ twoToOne)ᶜ = 3 ∧
        ∀ y, #{d ∈ (fromOne ∪ twoToOne)ᶜ | y = d.fst} = (![2, 0, 1] : Fin 3 → ℕ) y ∧
        #{d ∈ (fromOne ∪ twoToOne)ᶜ | y = d.snd} = (![1, 1, 1] : Fin 3 → ℕ) y := by decide
    funext y
    refine (groupLaw_dartModel (by decide) y).trans ?_
    rw [counts.1, (counts.2 y).1, (counts.2 y).2]
    fin_cases y <;> norm_num
  have member : fromOne ∈ trianglePartition.parts := mem_insert_self _ _
  have value : jointObjective lawTV (fun _ => 1) laws (trianglePartition, fromOne) (nameAxes 3) =
      5 / 9 := by
    rw [jointObjective, discoveryObjective, lawTV_eq_tv_of_injective (nameAxes_injective 3)]
    have others : trianglePartition.parts.erase fromOne = {twoToOne, (fromOne ∪ twoToOne)ᶜ} := by
      decide
    have apart : twoToOne ≠ (fromOne ∪ twoToOne)ᶜ := by decide
    have rest : restLaw (fun _ => 1) laws trianglePartition fromOne =
        ![7 / 18, 1 / 9, 1 / 2] := by
      funext y
      rw [restLaw_apply, others, sum_pair apart, sum_pair apart, second, third]
      fin_cases y <;> norm_num
    rw [first, rest, totalVariationDist, Fin.sum_univ_three]
    norm_num [abs_of_pos, abs_of_neg]
  -- The best value is at least the value at this one grouping and group.
  refine ⟨jointValue_triangle, value, ?_⟩
  refine value.symm.le.trans (le_csSup (bddAbove_jointValues_tv
    (isGroupModel_one (fun _ => one_pos) (dartModel_isProbabilityVector triangle)) _ _)
    ⟨(trianglePartition, fromOne), ⟨Set.mem_univ _, member⟩, nameAxes 3, rfl, rfl⟩)

end LeanInterp.DifferentialTreatment.GroupSearch
