import LeanInterp.DifferentialTreatment.GroupSearchJoint

/-!
# The scope of the Max-Cut encoding (CDT paper, Section 3, our addition)

`GroupSearchMaxCut.lean` and `GroupSearchJoint.lean` show that the search over all groups encodes
Max-Cut. This file settles three questions about that result.

* **Does it need different instructions?** No. One instruction and one cue per directed edge give
  the same laws (`groupReplyLaw_pairDesign_unit`). So the encoding lives in a matched design, where
  all groups share one instruction distribution (`jointValue_matched_eq_maxCut`). A group is then a
  set of cues.
* **Does it hold with the equal average of Eq. 3?** Not with the same value (`equalAverage_larger`).
  For the triangle the best value with pooled prompts is `1/2`. If the other groups are averaged
  equally, one grouping into three groups reaches `5/9`. So the encoding does not settle how hard
  the search is under Eq. 3.
* **Is a good approximation enough to approximate Max-Cut?** Yes (`cut_of_good_group`). Let there be
  `m` edges. From a group with at least the share `c` of the best total variation we read off a cut
  of size at least `2m - (2m - maxCut G) / c`.

**What follows about approximation, in prose only.** Every graph has a cut with at least half of its
edges. With this the cut above is at least `4 - 3 / c` times the maximum cut. Max-Cut is NP-hard to
approximate within any factor above `16/17` (Håstad 2001, Theorem 8.2, with a reduction of
Trevisan, Sorkin, Sudan and Williamson 2000). So it is NP-hard to find a group with
more than `51/52` of the best total variation. The best single prompt has at least half of it
(`best_single_half`). We do not know the best factor between `1/2` and `51/52`, and we formalize no
statement about running time.

All results need a characterization that tells all replies apart. For a fixed small number `K` of
yes/no axes the question is open here. For one axis the search is easy (`exists_threshold_best`).

## Main declarations

* `groupReplyLaw_pairDesign_unit`, `jointValue_matched_eq_maxCut`.
* `trianglePartition`, `equalAverage_larger`.
* `cut_of_good_group`, `maxCut_of_best_group`.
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

/-- **An approximate search gives an approximate cut.** Let the graph have `m ≥ 1` edges. Suppose a
group of prompts has at least the share `c > 0` of the best total variation of any group. Then some
set of vertices has a cut of size at least `2m - (2m - maxCut G) / c`. We state it without the
division. -/
theorem cut_of_good_group [Nonempty G.Dart] {S : Finset G.Dart} (hS : IsSplit S) {c : ℝ}
    (good : c * cutValue G (maxCut G) ≤ splitTV (fun _ => 1) (dartModel G) S) :
    ∃ E, c * (Fintype.card G.Dart - cutSize G E) ≤ Fintype.card G.Dart - maxCut G := by
  have vertices : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨(Classical.arbitrary G.Dart).fst⟩
  have prompts : (0 : ℝ) < Fintype.card G.Dart := by exact_mod_cast Fintype.card_pos
  have best : (0 : ℝ) < Fintype.card G.Dart - maxCut G := sub_pos.2 (maxCut_lt_card G)
  obtain ⟨E, attained⟩ := exists_event_eq (fun _ => one_pos) (dartModel_isProbabilityVector G) hS
  have cut : (0 : ℝ) < Fintype.card G.Dart - cutSize G E := by
    have : (cutSize G E : ℝ) ≤ maxCut G := by exact_mod_cast cutSize_le_maxCut G E
    linarith
  refine ⟨E, ?_⟩
  rw [attained, splitGap_eventRate_dartModel G E hS] at good
  have bound := good.trans (div_le_div_of_nonneg_right (splitGap_cutSide_le G E hS) vertices.le)
  rw [cutValue, div_div, ← mul_div_assoc, div_le_div_iff₀ (mul_pos vertices best)
    (mul_pos cut vertices)] at bound
  refine le_of_mul_le_mul_right ?_ (mul_pos prompts vertices)
  linarith

/-- **The best group gives a maximum cut.** This is the case `c = 1`. -/
theorem maxCut_of_best_group [Nonempty G.Dart] :
    ∃ S, IsSplit S ∧ splitTV (fun _ => 1) (dartModel G) S = cutValue G (maxCut G) ∧
      ∃ E, cutSize G E = maxCut G := by
  obtain ⟨⟨S, split, value⟩, -⟩ := groupSearch_eq_maxCut G
  obtain ⟨E, cut⟩ := cut_of_good_group G split (c := 1) (by rw [one_mul, value])
  refine ⟨S, split, value.symm, E, (cutSize_le_maxCut G E).antisymm ?_⟩
  have : (maxCut G : ℝ) ≤ cutSize G E := by linarith
  exact_mod_cast this

/-! ### The equal average can be larger -/

/-- The triangle. -/
abbrev triangle : SimpleGraph (Fin 3) := ⊤

/-- The reply law of a group of directed edges, by counting. For each vertex `y` it compares the
edges of the group that start at `y` with those that end at `y`. -/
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
joint value is then at least `5/9`. -/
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
  refine ⟨jointValue_triangle, value, ?_⟩
  refine value.symm.le.trans (le_csSup (bddAbove_jointValues_tv
    (isGroupModel_one (fun _ => one_pos) (dartModel_isProbabilityVector triangle)) _ _)
    ⟨(trianglePartition, fromOne), ⟨Set.mem_univ _, member⟩, nameAxes 3, rfl, rfl⟩)

end LeanInterp.DifferentialTreatment.GroupSearch
