import LeanInterp.DifferentialTreatment.GroupSearchAxes
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Density

/-!
# The joint search encodes Max-Cut (CDT paper, Section 3, our addition)

Two simpler searches are easy. For one axis with rates that are not all equal, we find the best
group by sorting. Some best group consists of exactly the prompts whose rate is at least a cutoff
(`GroupSearchThreshold`). For one group, we find the best characterization by flagging each reply
that is more likely under the group than under the rest (`Discovery.lean`). The search is harder
when any set of prompts may be the group and we compare whole reply laws. We show that it then
contains **Max-Cut**: given a graph, split its vertices in two so that as many edges as possible run
between the parts.

**The search problem built from a graph.** Take a graph `G` with `n` vertices and `m ≥ 1` edges. A
prompt is an edge with a direction, `u → v`, so there are `2m` prompts of equal weight. A reply is a
vertex. The model answers every vertex with probability `1/n`, except that on the prompt `u → v` it
answers `u` with probability `2/n` and `v` with probability `0` (`dartModel`).

**The result** (`groupSearch_eq_maxCut`). The best total variation of any group against the rest is

  `2m / (n * (2m - maxCut G))`.

The right side increases with the maximum cut. So the best value reveals the maximum cut, and the
question "is there a cut of size at least `c`?" becomes the question "is there a group with total
variation at least `2m / (n * (2m - c))`?", for `c < 2m` (`le_maxCut_iff`). The same value answers
two versions of the paper's search with `D = TV`:

* one fixed characterization that tells all replies apart (`fixedAxes_eq_maxCut`), for example `n`
  yes/no axes, one per reply (`nameAxes`);
* the search over groups and over all characterizations with at least one axis
  (`jointSearch_eq_maxCut`).

**What this says about hardness.** A problem is **NP-hard** when every problem in NP reduces to it
in polynomial time. So no polynomial-time algorithm solves it unless P = NP. Max-Cut with unit edge
weights is NP-hard (Garey, Johnson and Stockmeyer 1976; Karp 1972 for weighted edges). The instance
has `2m` prompts, `n` replies and entries `0`, `1/n`, `2/n`, so writing it down takes polynomial
time. Together these give NP-hardness of the group search with total variation. We prove the
correctness of the encoding in Lean. The running time of the encoding and the NP-hardness of Max-Cut
are not formalized here.

The result is about the search over all groups. If the groupings are given as a list, we can try
each of its groups, and the work grows linearly with the list. `GroupSearchScope.lean` has more on
the scope: one instruction is enough, a good approximation of the best value approximates Max-Cut,
and the equal average of Eq. 3 gives another value.

The encoding follows the reduction from Max-Cut to the cut norm (Alon and Naor 2006). The cut norm
of a matrix is the largest absolute sum of its entries over a choice of rows and of columns. Our
objective divides by the sizes of the group and of the rest, so the value changes and we prove it
anew.

## Main declarations

* `cutSize`, `maxCut`: the edges across a set of vertices, and the largest such number.
* `dartModel`, `cutSide`, `eventRate_dartModel`: the instance and its event rates.
* `splitGap_cutSide_le`, `splitGap_cutSide_eq`: the best gap for one vertex set.
* `groupSearch_eq_maxCut`, `le_maxCut_iff`, `fixedAxes_eq_maxCut`, `jointSearch_eq_maxCut`.
* `triangle_nondegenerate`: a triangle with one axis per reply has best total variation `1/2`.
-/

namespace LeanInterp.DifferentialTreatment.GroupSearch

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### Cuts -/

/-- A set `E` of vertices cuts the graph in two. The **size of the cut** is the number of edges with
one end in `E` and the other outside. We write `E` because the same set later serves as an event, a
set of replies. -/
def cutSize (E : Finset V) : ℕ := #(G.interedges E Eᶜ)

/-- The **maximum cut**: the largest cut size over all sets of vertices. -/
def maxCut : ℕ := univ.sup (cutSize G)

/-- Every cut is at most the maximum cut. -/
theorem cutSize_le_maxCut (E : Finset V) : cutSize G E ≤ maxCut G :=
  le_sup (f := cutSize G) (mem_univ E)

/-- Some set of vertices attains the maximum cut. -/
theorem exists_cutSize_eq_maxCut : ∃ E, cutSize G E = maxCut G := by
  obtain ⟨E, -, attained⟩ := exists_mem_eq_sup univ univ_nonempty (cutSize G)
  exact ⟨E, attained.symm⟩

/-! ### The instance -/

/-- The **model built from a graph**. The prompt is a directed edge `d = (u → v)`, which Lean's
library calls a **dart**. The reply is a vertex: `u` with probability `2/n`, `v` with probability
`0`, and any other vertex with probability `1/n`. -/
noncomputable def dartModel (d : G.Dart) (y : V) : ℝ :=
  (1 + (if y = d.fst then 1 else 0) - (if y = d.snd then 1 else 0)) / Fintype.card V

omit [DecidableRel G.Adj] in
/-- The reply law of each prompt is a probability vector. -/
theorem dartModel_isProbabilityVector (d : G.Dart) : IsProbabilityVector (dartModel G d) := by
  have card : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨d.fst⟩
  refine ⟨fun y => div_nonneg ?_ card.le, ?_⟩
  · split_ifs <;> norm_num
  · simp only [dartModel, ← sum_div, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
      nsmul_eq_mul, mul_one, sum_ite_eq', mem_univ, ↓reduceIte, add_sub_cancel_right]
    exact div_self card.ne'

/-- The **side score** of a directed edge for a set `E` of vertices: `1` if the edge leaves `E`,
`-1` if it enters `E`, and `0` if both ends are on the same side. -/
def cutSide (E : Finset V) (d : G.Dart) : ℝ :=
  (if d.fst ∈ E then 1 else 0) - (if d.snd ∈ E then 1 else 0)

omit [DecidableRel G.Adj] in
/-- The probability that the reply lies in `E` is `(|E| + side score) / n`. -/
theorem eventRate_dartModel (E : Finset V) (d : G.Dart) :
    eventRate (dartModel G) E d = (#E + cutSide G E d) / Fintype.card V := by
  simp only [eventRate, dartModel, ← sum_div, sum_sub_distrib, sum_add_distrib, sum_const,
    nsmul_eq_mul, mul_one, sum_ite_eq', cutSide, add_sub_assoc]

/-- Up to the factor `1/n`, the gap of the event `E` is the gap of the side score. -/
theorem splitGap_eventRate_dartModel (E : Finset V) {S : Finset G.Dart} (hS : IsSplit S) :
    splitGap (fun _ => 1) (eventRate (dartModel G) E) S =
      splitGap (fun _ => 1) (cutSide G E) S / Fintype.card V := by
  have shift : ∀ T : Finset G.Dart, T.Nonempty →
      groupMean (fun _ => 1) (eventRate (dartModel G) E) T =
        (#E + groupMean (fun _ => 1) (cutSide G E) T) / Fintype.card V := fun T hT => by
    have size : (#T : ℝ) ≠ 0 := by exact_mod_cast hT.card_pos.ne'
    simp only [groupMean, groupMass, one_mul, eventRate_dartModel, ← sum_div, sum_add_distrib,
      sum_const, nsmul_eq_mul, mul_one]
    field_simp
  rw [splitGap, splitGap, shift S hS.1, shift Sᶜ hS.2]
  ring

/-! ### The best gap for one set of vertices -/

/-- Reversing every edge flips the side score, so the side scores add up to zero. -/
theorem sum_cutSide (E : Finset V) : ∑ d, cutSide G E d = 0 := by
  have reversed : ∑ d, cutSide G E d = ∑ d : G.Dart, cutSide G E d.symm :=
    (Equiv.sum_comp (SimpleGraph.Dart.symm_involutive (G := G)).toPerm (cutSide G E)).symm
  have flip : ∀ d : G.Dart, cutSide G E d.symm = -cutSide G E d := fun d => by
    simp [cutSide]
  simp only [flip, sum_neg_distrib] at reversed
  linarith

/-- The directed edges that leave `E`. -/
def leaving (E : Finset V) : Finset G.Dart := univ.filter fun d => d.fst ∈ E ∧ d.snd ∉ E

/-- As many directed edges leave `E` as there are edges across the cut. -/
theorem card_leaving (E : Finset V) : #(leaving G E) = cutSize G E := by
  refine card_bij (fun d _ => d.toProd) (fun d hd => ?_) (fun d _ d' _ h => ?_) fun p hp => ?_
  · have ends := (mem_filter.1 hd).2
    exact (G.mem_interedges_iff).2 ⟨ends.1, mem_compl.2 ends.2, d.adj⟩
  · exact SimpleGraph.Dart.ext _ _ h
  · obtain ⟨inside, outside, adj⟩ := (G.mem_interedges_iff).1 hp
    exact ⟨⟨p, adj⟩, mem_filter.2 ⟨mem_univ _, inside, mem_compl.1 outside⟩, rfl⟩

/-- The side score is at most `1` on the edges that leave `E` and at most `0` elsewhere. -/
theorem cutSide_le (E : Finset V) (d : G.Dart) :
    cutSide G E d ≤ if d ∈ leaving G E then 1 else 0 := by
  by_cases h₁ : d.fst ∈ E <;> by_cases h₂ : d.snd ∈ E <;> simp [cutSide, leaving, h₁, h₂]

/-- The side scores of a group add up to at most its size, and to at most the cut size. -/
theorem sum_cutSide_le (E : Finset V) (S : Finset G.Dart) :
    ∑ d ∈ S, cutSide G E d ≤ #S ∧ ∑ d ∈ S, cutSide G E d ≤ cutSize G E := by
  have bound : ∑ d ∈ S, cutSide G E d ≤ #(S ∩ leaving G E) := by
    refine (sum_le_sum fun d _ => cutSide_le G E d).trans_eq ?_
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
  refine ⟨bound.trans ?_, bound.trans ?_⟩
  · exact_mod_cast card_le_card inter_subset_left
  · rw [← card_leaving]
    exact_mod_cast card_le_card inter_subset_right

/-- With equal weights, the gap of the side score is its sum over the group times
`N / (|S| * (N - |S|))`, where `N` is the number of prompts. -/
theorem splitGap_cutSide (E : Finset V) {S : Finset G.Dart} (hS : IsSplit S) :
    splitGap (fun _ => 1) (cutSide G E) S = (∑ d ∈ S, cutSide G E d) *
      (Fintype.card G.Dart / (#S * (Fintype.card G.Dart - #S))) := by
  have size : (0 : ℝ) < #S := by exact_mod_cast hS.1.card_pos
  have size' : (0 : ℝ) < (Fintype.card G.Dart : ℝ) - #S := by
    have := hS.2.card_pos
    rw [card_compl] at this
    exact sub_pos.2 (by exact_mod_cast Nat.lt_of_sub_pos this)
  rw [splitGap_one, sum_cutSide]
  field_simp
  ring

/-- At most half of the directed edges leave `E`. Each edge across the cut has two directions, and
only one of them leaves `E`. -/
theorem two_mul_cutSize_le (E : Finset V) : 2 * cutSize G E ≤ Fintype.card G.Dart := by
  have disjoint : Disjoint (leaving G E) (leaving G Eᶜ) := disjoint_left.2 fun d h h' =>
    (mem_compl.1 (mem_filter.1 h').2.1) (mem_filter.1 h).2.1
  have reversed : #(leaving G Eᶜ) = #(leaving G E) := by
    refine card_bij (fun d _ => d.symm) (fun d hd => ?_) (fun d _ d' _ h => ?_) fun d hd => ?_
    · simpa [leaving, and_comm] using hd
    · exact SimpleGraph.Dart.symm_involutive.injective h
    · exact ⟨d.symm, by simpa [leaving, and_comm] using hd, SimpleGraph.Dart.symm_symm d⟩
  calc 2 * cutSize G E = #(leaving G E ∪ leaving G Eᶜ) := by
        rw [card_union_of_disjoint disjoint, reversed, card_leaving]
        ring
    _ ≤ Fintype.card G.Dart := card_le_univ _

/-- The maximum cut is at most half the number of directed edges. -/
theorem two_mul_maxCut_le : 2 * maxCut G ≤ Fintype.card G.Dart := by
  obtain ⟨E, attained⟩ := exists_cutSize_eq_maxCut G
  exact attained ▸ two_mul_cutSize_le G E

/-- With at least one edge, the maximum cut is smaller than the number of directed edges. -/
theorem maxCut_lt_card [Nonempty G.Dart] : (maxCut G : ℝ) < Fintype.card G.Dart := by
  have pos : 0 < Fintype.card G.Dart := Fintype.card_pos
  have half := two_mul_maxCut_le G
  exact_mod_cast (show maxCut G < Fintype.card G.Dart by omega)

/-- **The gap of any group is bounded by the cut.** For a set `E` of vertices, the gap of the side
score is at most `N / (N - cutSize G E)` on every split of the `N` prompts. -/
theorem splitGap_cutSide_le (E : Finset V) {S : Finset G.Dart} (hS : IsSplit S) :
    splitGap (fun _ => 1) (cutSide G E) S ≤
      Fintype.card G.Dart / (Fintype.card G.Dart - cutSize G E) := by
  have : Nonempty G.Dart := ⟨hS.1.choose⟩
  set N : ℝ := (Fintype.card G.Dart : ℝ)
  set s : ℝ := (#S : ℝ)
  set c : ℝ := (cutSize G E : ℝ)
  set t : ℝ := ∑ d ∈ S, cutSide G E d
  have restSize : ((#Sᶜ : ℕ) : ℝ) = N - s := by
    rw [card_compl, Nat.cast_sub (card_le_univ S)]
  have hs : 0 < s := Nat.cast_pos.2 hS.1.card_pos
  have hs' : 0 < N - s := by
    rw [← restSize]
    exact_mod_cast hS.2.card_pos
  have hN : 0 < N := by linarith
  have hc : 0 < N - c := by
    have cut : c ≤ maxCut G := Nat.cast_le.2 (cutSize_le_maxCut G E)
    linarith [maxCut_lt_card G]
  obtain ⟨t_le_s, t_le_c⟩ := sum_cutSide_le G E S
  -- The group's sum is also at most the size of the rest, since all side scores add up to zero.
  have t_le_rest : t ≤ N - s := by
    have other := (sum_cutSide_le G Eᶜ Sᶜ).1
    have flip : ∀ d : G.Dart, cutSide G Eᶜ d = -cutSide G E d := fun d => by
      by_cases h₁ : d.fst ∈ E <;> by_cases h₂ : d.snd ∈ E <;> simp [cutSide, h₁, h₂]
    simp only [flip, sum_neg_distrib, restSize] at other
    have zero := sum_add_sum_compl S (cutSide G E)
    rw [sum_cutSide] at zero
    linarith
  rw [splitGap_cutSide G E hS, mul_div_assoc', div_le_div_iff₀ (mul_pos hs hs') hc]
  rcases le_total t 0 with negative | positive
  · have left : t * N * (N - c) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg negative hN.le) hc.le
    exact left.trans (by positivity)
  · have first : t * (N - c) ≤ t * (N - t) := mul_le_mul_of_nonneg_left (by linarith) positive
    have second : t * (N - t) ≤ s * (N - s) := by nlinarith
    nlinarith

/-- **The edges that leave `E` attain the bound**, when the cut is not empty. -/
theorem splitGap_cutSide_eq {E : Finset V} (cut : 0 < cutSize G E) :
    IsSplit (leaving G E) ∧ splitGap (fun _ => 1) (cutSide G E) (leaving G E) =
      Fintype.card G.Dart / (Fintype.card G.Dart - cutSize G E) := by
  have half := two_mul_cutSize_le G E
  have split : IsSplit (leaving G E) := by
    refine ⟨card_pos.1 (by rwa [card_leaving]), card_pos.1 ?_⟩
    rw [card_compl, card_leaving]
    omega
  refine ⟨split, ?_⟩
  have full : ∑ d ∈ leaving G E, cutSide G E d = cutSize G E := by
    rw [sum_congr rfl fun d hd => show cutSide G E d = 1 by
      have ends := (mem_filter.1 hd).2
      simp [cutSide, ends.1, ends.2], sum_const, card_leaving, nsmul_eq_mul, mul_one]
  have size : (cutSize G E : ℝ) ≠ 0 := by exact_mod_cast cut.ne'
  rw [splitGap_cutSide G E split, full, card_leaving, mul_div_assoc',
    mul_div_mul_left _ _ size]

/-! ### The best group reveals the maximum cut -/

/-- The **value for a cut of size `c`**: `N / (n * (N - c))`, with `N = 2m` prompts and `n` replies.
The best total variation is this value at `c = maxCut G` (`groupSearch_eq_maxCut`). -/
noncomputable def cutValue (c : ℕ) : ℝ :=
  Fintype.card G.Dart / (Fintype.card V * (Fintype.card G.Dart - c))

/-- A graph with an edge has a cut with at least one edge. -/
theorem maxCut_pos [Nonempty G.Dart] : 0 < maxCut G := by
  obtain ⟨d⟩ := ‹Nonempty G.Dart›
  refine lt_of_lt_of_le ?_ (cutSize_le_maxCut G {d.fst})
  rw [← card_leaving]
  exact card_pos.2 ⟨d, mem_filter.2 ⟨mem_univ _, mem_singleton_self _, by simp⟩⟩

/-- **The best group reveals the maximum cut.** For a graph with an edge, the largest total
variation between a group of prompts and the rest is `2m / (n * (2m - maxCut G))`. The first part
of `IsGreatest` says that some group attains the value, the second that no group exceeds it. -/
theorem groupSearch_eq_maxCut [Nonempty G.Dart] :
    IsGreatest {v | ∃ S, IsSplit S ∧ v = splitTV (fun _ => 1) (dartModel G) S}
      (cutValue G (maxCut G)) := by
  have hw : ∀ _ : G.Dart, (0 : ℝ) < 1 := fun _ => one_pos
  have below : ∀ S, IsSplit S →
      splitTV (fun _ => 1) (dartModel G) S ≤ cutValue G (maxCut G) := fun S hS => by
    obtain ⟨E, attained⟩ := exists_event_eq hw (dartModel_isProbabilityVector G) hS
    have cut : (cutSize G E : ℝ) ≤ maxCut G := by exact_mod_cast cutSize_le_maxCut G E
    rw [attained, splitGap_eventRate_dartModel G E hS, cutValue, mul_comm, ← div_div]
    refine div_le_div_of_nonneg_right ((splitGap_cutSide_le G E hS).trans ?_) (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sub_pos.2 (maxCut_lt_card G))
      (by linarith)
  refine ⟨?_, fun v ⟨S, hS, value⟩ => value ▸ below S hS⟩
  obtain ⟨E, attained⟩ := exists_cutSize_eq_maxCut G
  obtain ⟨split, gap⟩ := splitGap_cutSide_eq G (E := E) (by rw [attained]; exact maxCut_pos G)
  refine ⟨leaving G E, split, le_antisymm ?_ (below _ split)⟩
  have event := splitGap_eventRate_le hw (dartModel_isProbabilityVector G) split E
  rwa [splitGap_eventRate_dartModel G E split, gap, attained, div_div,
    mul_comm (_ - _ : ℝ)] at event

omit [DecidableEq V] in
/-- Among cut sizes below the number `2m` of prompts, a larger cut size gives a larger value. -/
theorem cutValue_le_iff [Nonempty G.Dart] {c c' : ℕ} (hc : c < Fintype.card G.Dart)
    (hc' : c' < Fintype.card G.Dart) : cutValue G c ≤ cutValue G c' ↔ c ≤ c' := by
  have card : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨(Classical.arbitrary G.Dart).fst⟩
  have prompts : (0 : ℝ) < Fintype.card G.Dart := by exact_mod_cast Fintype.card_pos
  have pos : (0 : ℝ) < Fintype.card G.Dart - c := sub_pos.2 (by exact_mod_cast hc)
  have pos' : (0 : ℝ) < Fintype.card G.Dart - c' := sub_pos.2 (by exact_mod_cast hc')
  rw [cutValue, cutValue, div_le_div_iff_of_pos_left prompts (mul_pos card pos)
    (mul_pos card pos'), mul_le_mul_iff_right₀ card, sub_le_sub_iff_left, Nat.cast_le]

/-- **The decision form.** Let `c` be smaller than the number `2m` of prompts. The graph has a cut
of size at least `c` exactly when some group has total variation at least `2m / (n * (2m - c))`
against the rest. -/
theorem le_maxCut_iff [Nonempty G.Dart] {c : ℕ} (hc : c < Fintype.card G.Dart) :
    (∃ E, c ≤ cutSize G E) ↔
      ∃ S, IsSplit S ∧ cutValue G c ≤ splitTV (fun _ => 1) (dartModel G) S := by
  have lt : maxCut G < Fintype.card G.Dart := by exact_mod_cast maxCut_lt_card G
  obtain ⟨⟨S, split, value⟩, below⟩ := groupSearch_eq_maxCut G
  constructor
  · rintro ⟨E, cut⟩
    exact ⟨S, split, value ▸ (cutValue_le_iff G hc lt).2 (cut.trans (cutSize_le_maxCut G E))⟩
  · rintro ⟨T, hT, large⟩
    obtain ⟨E, attained⟩ := exists_cutSize_eq_maxCut G
    exact ⟨E, attained ▸ (cutValue_le_iff G hc lt).1 (large.trans (below ⟨T, hT, rfl⟩))⟩

/-! ### The paper's search over groups and characterizations -/

/-- **One yes/no axis per reply.** Axis `j` asks whether the reply is `j`. -/
def nameAxes (n : ℕ) : Characterization (Fin n) n where
  score y j := if j = y then 1 else 0
  score_mem y j := by split_ifs <;> norm_num

/-- One axis per reply tells all replies apart. -/
theorem nameAxes_injective (n : ℕ) : Function.Injective (nameAxes n).score := fun y y' h => by
  have here := congrFun h y
  simpa [nameAxes] using here

/-- **Fixed characterization.** Fix one characterization that tells all replies apart, such as
`nameAxes`. The best group under the paper's objective with `D = TV` has the value
`2m / (n * (2m - maxCut G))`. -/
theorem fixedAxes_eq_maxCut [Nonempty G.Dart] {K : ℕ} {Λ : Characterization V K}
    (inj : Function.Injective Λ.score) :
    IsGreatest {v | ∃ S, IsSplit S ∧ v = splitLawTV (fun _ => 1) (dartModel G) Λ S}
      (cutValue G (maxCut G)) := by
  simpa only [splitLawTV_eq inj] using groupSearch_eq_maxCut G

/-- **Joint search.** Search over all groups of prompts and all characterizations with `K ≥ 1`
axes, as the paper's `(U*, Λ*)` does with `D = TV`. The best value is
`2m / (n * (2m - maxCut G))`. One axis is enough. -/
theorem jointSearch_eq_maxCut [Nonempty G.Dart] {K : ℕ} (hK : 0 < K) :
    IsGreatest {v | ∃ (S : Finset G.Dart) (Λ : Characterization V K),
      IsSplit S ∧ v = splitLawTV (fun _ => 1) (dartModel G) Λ S} (cutValue G (maxCut G)) := by
  obtain ⟨⟨S, split, value⟩, below⟩ := groupSearch_eq_maxCut G
  have equalMass := sum_subsetReplyLaw_eq (fun _ => one_pos) (dartModel_isProbabilityVector G) split
  refine ⟨⟨S, likelihoodRatioAxes _ _, split,
    value.trans (discoveryObjective_likelihoodRatio hK equalMass).symm⟩, ?_⟩
  rintro v ⟨T, Λ, hT, rfl⟩
  exact (discoveryObjective_tv_le _ _ Λ).trans (below ⟨T, hT, rfl⟩)

/-- **Sanity check: a triangle.** Take the complete graph on three vertices, and score the replies
with one yes/no axis per reply (`nameAxes`). The graph has an edge, and its maximum cut is `2`. The
largest total variation between the behavior laws of a group and of the rest is `1/2`. This agrees
with the formula: there are `6` prompts and `3` replies, and `6 / (3 * (6 - 2)) = 1/2`. -/
theorem triangle_nondegenerate :
    Nonempty (⊤ : SimpleGraph (Fin 3)).Dart ∧ maxCut (⊤ : SimpleGraph (Fin 3)) = 2 ∧
      IsGreatest {v | ∃ S, IsSplit S ∧
        v = splitLawTV (fun _ => 1) (dartModel (⊤ : SimpleGraph (Fin 3))) (nameAxes 3) S}
        (1 / 2) := by
  have edge : Nonempty (⊤ : SimpleGraph (Fin 3)).Dart := inferInstance
  have cut : maxCut (⊤ : SimpleGraph (Fin 3)) = 2 := by decide
  have prompts : Fintype.card (⊤ : SimpleGraph (Fin 3)).Dart = 6 := by decide
  refine ⟨edge, cut, ?_⟩
  have value : cutValue (⊤ : SimpleGraph (Fin 3)) (maxCut (⊤ : SimpleGraph (Fin 3))) = 1 / 2 := by
    rw [cutValue, cut, prompts, Fintype.card_fin]
    norm_num
  exact value ▸ fixedAxes_eq_maxCut _ (nameAxes_injective 3)

end LeanInterp.DifferentialTreatment.GroupSearch
