import LeanInterp.DifferentialTreatmentTest.WrongGroupBound

/-!
# The most differently treated group: the current naming rule (Section 4.2)

A rejection of the registered test does not say which group caused it. The current draft picks a
group in two steps. Let `t_{c,j}` be the standardized excess of group `c` on behavior `j`
(`Registered.lean`). A behavior is one yes/no question, and this folder calls it an **axis**.

1. **Most differentiating behaviors.** Each shuffle of the labels gives one largest `|t|` over all
   pairs. The p-value of the pair `(c, j)` is the share of shuffles whose largest `|t|` reaches
   `|t_{c,j}|`, with one added to both counts. This is the maxT adjusted p-value `adjMcP` of
   `MaxT.lean`. Behavior `j` is **most differentiating** for `c` when this p-value is at most
   `0.05`, so a group can have several. We keep the level as a variable `a`.
2. **Naming.** The **statistic of a group** is its largest `|t|` over all behaviors. A group is
   named when three conditions hold. No group has a larger statistic. The group counts three or more
   most differentiating behaviors. Every other group counts fewer than it does.

`Naming.lean` holds the rule of an earlier version of the draft. Both rules ask for a strict
plurality of behaviors. The earlier rule takes the group at the maximum as an input. It asks for two
behaviors in audits with up to 20 axes, and for three otherwise.

`IdentifiedRule.lean` states the current rule on any set of rejecting pairs. This file applies it to
the runs of the audit. `WrongGroup.lean` writes the same rule for one candidate group, as `Names`
(`names_iff_identifyMc`, `names_iff_identifyExact`), and `WrongGroupBound.lean` studies the chance
that it names a wrong group.

What we prove, for every data set, every level and every draw of shuffles unless we say otherwise:

* **The rule names at most one group**, and that group has the largest statistic
  (`IsIdentified.unique`, `groupStat_eq_statS_of_identifyMc`).
* **With fewer than three behaviors nobody is named** (`identifyGroup_eq_none_of_card_lt_three`).
* **When the audit has exactly two groups, nobody is named** (`identifyMc_eq_none_of_two_groups`).
  Both groups have the same `|t|` on every behavior.
* **A constant, noise-free shift of one group is never named** (`constantShift_identifies_no_one`).
* **The largest statistic and the most behaviors can belong to different groups.** Then nobody is
  named (`identifyGroup_eq_none_of_dominant_without_plurality`). `IdentifiedGroupExamples.lean`
  gives data where this happens.
* **A named group implies a detection** (`detection_of_identifyMc`): the main test rejects at the
  same level.
* **Naming inherits the error control of the test.** The **complete null** says that relabelling the
  groups within each instruction does not change the law of the excesses. Under it, the chance of
  naming anyone is at most `a` (`registered_identifyExact_le`, `registered_identifyMc_le`). The same
  bound holds when real effects touch at most two behaviors
  (`registered_identifyMc_le_of_axisNulls`), because a name needs three. A rule that accepts `k`
  rejecting axes tolerates fewer than `k` of them (`registered_axisCount_mc_le`).
* **Comparison with the earlier rule.** If the current rule names `c`, the earlier rule, given `c`
  as the group at the maximum, names it too (`nameGroup_of_identifyGroup`). With 21 behaviors or
  more, the current rule names `c` exactly when `c` has the largest statistic and the earlier rule,
  given `c`, names it (`identifyGroup_eq_some_iff_nameGroup`).

## Conventions we chose

* Several groups can share the largest statistic, for example at `∞`. The draft does not treat this
  case. We name the group among them that meets the other two conditions. At most one can.

## Main declarations

* `mostDifferentiating`, `identifyExact`, `identifyMc`, `mcIdentifyProb`.
* `registered_identifyMc_le`, `registered_identifyMc_le_of_axisNulls`, `registered_axisCount_mc_le`.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

/-! ### The rule on audit data -/

section Run

variable {G I J : Type*} [Fintype I] [Fintype J] [Fintype G]
variable [DecidableEq G] [DecidableEq I] [DecidableEq J]

/-- The **most differentiating behaviors of group `c`** at level `a`: the axes `j` whose `|t|` has
p-value at most `a` against the shuffled maxima, given the drawn relabellings `g`. The draft takes
`a = 0.05`. -/
noncomputable def mostDifferentiating (e : ExcessGrid G I J) {R : ℕ} (g : Fin R → Relabel G I)
    (a : ℝ) (c : G) : Finset J :=
  axesOf (rejectSetMc e g a) c

omit [DecidableEq I] in
/-- An axis is most differentiating for `c` exactly when its adjusted p-value is at most `a`. -/
theorem mem_mostDifferentiating (e : ExcessGrid G I J) {R : ℕ} (g : Fin R → Relabel G I) (a : ℝ)
    (c : G) (j : J) : j ∈ mostDifferentiating e g a c ↔ adjMcP pairT (c, j) e g ≤ a := by
  simp [mostDifferentiating, mem_axesOf, rejectSetMc]

/-- The **named group of a run, exact version**: the current rule with p-values that use every
relabelling. -/
noncomputable def identifyExact (e : ExcessGrid G I J) (a : ℝ) : Option G :=
  identifyGroup (groupStat e) (rejectSetExact e a)

/-- The **named group of a run** (Section 4.2): the current rule with the draft's Monte Carlo
p-values, given the drawn relabellings `g`. -/
noncomputable def identifyMc (e : ExcessGrid G I J) {R : ℕ} (g : Fin R → Relabel G I) (a : ℝ) :
    Option G :=
  identifyGroup (groupStat e) (rejectSetMc e g a)

omit [DecidableEq I] in
/-- **The rule spelled out.** The run names `c` exactly when three conditions hold. No group has a
larger statistic. Group `c` counts three or more most differentiating behaviors. Every other group
counts fewer than `c`. -/
theorem identifyMc_eq_some_iff (e : ExcessGrid G I J) {R : ℕ} (g : Fin R → Relabel G I) (a : ℝ)
    (c : G) : identifyMc e g a = some c ↔ (∀ c', groupStat e c' ≤ groupStat e c) ∧
      3 ≤ #(mostDifferentiating e g a c) ∧
      ∀ c', c' ≠ c → #(mostDifferentiating e g a c') < #(mostDifferentiating e g a c) := by
  rw [identifyMc, identifyGroup_eq_some_iff]
  exact ⟨fun h => ⟨h.largest, h.three_le, h.plurality⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- **The two forms of the current rule agree, exact version.** -/
theorem names_iff_identifyExact (e : ExcessGrid G I J) (a : ℝ) (c : G) :
    Names (rejectSetExact e a) e c ↔ identifyExact e a = some c := by
  rw [Names, identifyExact, identifyGroup_eq_some_iff]

omit [DecidableEq I] in
/-- **The two forms of the current rule agree.** `WrongGroup.lean` names `c` on a run exactly when
`identifyMc` returns `c`. -/
theorem names_iff_identifyMc (e : ExcessGrid G I J) {R : ℕ} (g : Fin R → Relabel G I) (a : ℝ)
    (c : G) : Names (rejectSetMc e g a) e c ↔ identifyMc e g a = some c := by
  rw [Names, identifyMc, identifyGroup_eq_some_iff]

/-- **The named group is the group at the maximum** (exact version): its statistic is `S`. -/
theorem groupStat_eq_statS_of_identifyExact (e : ExcessGrid G I J) {a : ℝ} {c : G}
    (h : identifyExact e a = some c) : groupStat e c = statS e :=
  groupStat_eq_statS e (identifyGroup_eq_some_iff.1 h).largest

omit [DecidableEq I] in
/-- **The named group is the group at the maximum**: its statistic is the registered `S`. -/
theorem groupStat_eq_statS_of_identifyMc (e : ExcessGrid G I J) {R : ℕ}
    (g : Fin R → Relabel G I) {a : ℝ} {c : G} (h : identifyMc e g a = some c) :
    groupStat e c = statS e :=
  groupStat_eq_statS e (identifyGroup_eq_some_iff.1 h).largest

/-! ### Nobody is named with two groups or after a constant shift -/

/-- **When the audit has exactly two groups, nobody is named (exact version).** -/
theorem identifyExact_eq_none_of_two_groups (hN : Fintype.card G = 2) (x : RateGrid G I J)
    (a : ℝ) : identifyExact (excess x) a = none :=
  identifyGroup_eq_none_of_symmetric (by omega) _ _
    (symmetric_rejectSetExact _ a fun c c' j => pairT_mirror hN x c c' j)

omit [DecidableEq I] in
/-- **When the audit has exactly two groups, nobody is named.** The two gaps are negatives of each
other, so both groups have the same `|t|` on every axis. Neither has more rejecting axes than the
other, for every data set, every draw and every level. -/
theorem identifyMc_eq_none_of_two_groups (hN : Fintype.card G = 2) (x : RateGrid G I J) {R : ℕ}
    (g : Fin R → Relabel G I) (a : ℝ) : identifyMc (excess x) g a = none :=
  identifyGroup_eq_none_of_symmetric (by omega) _ _
    (symmetric_rejectSetMc _ g a fun c c' j => pairT_mirror hN x c c' j)

omit [DecidableEq I] in
/-- **A constant shift of one group is never named.** Suppose only group `A`'s target rates differ
from the base rates, by the same amount `δ j` at every instruction. With at least two groups the
current rule names no one, for every level and every draw. Every group has `|t| = ∞` on the shifted
axes, so all groups tie. -/
theorem constantShift_identifies_no_one [Nonempty I] (hN : 2 ≤ Fintype.card G) (A : G)
    (δ : J → ℝ) (x : RateGrid G I J)
    (hx : ∀ c i j, (x c i j).1 = (x c i j).2 + if c = A then δ j else 0) {R : ℕ}
    (g : Fin R → Relabel G I) (a : ℝ) : identifyMc (excess x) g a = none :=
  identifyGroup_eq_none_of_symmetric hN _ _ (symmetric_rejectSetMc _ g a fun c c' j => by
    rw [pairT_constantShift hN A δ x hx, pairT_constantShift hN A δ x hx])

/-! ### Naming inherits the error control of the test -/

/-- **A name implies a detection (exact version).** If the run names a group at level `a`, the
p-value of the registered statistic is at most `a`. -/
theorem detection_of_identifyExact (e : ExcessGrid G I J) {a : ℝ} {c : G}
    (h : identifyExact e a = some c) : exactPValue (Relabel G I) statS e ≤ a := by
  have hcard := (identifyGroup_eq_some_iff.1 h).three_le
  obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < #(axesOf (rejectSetExact e a) c))
  have hrej := (mem_filter.1 ((mem_axesOf _ _ _).1 hj)).2
  exact (exactPValue_maxOver_le_adj pairT (mem_univ (c, j)) e).trans hrej

omit [DecidableEq I] in
/-- **A name implies a detection.** If the run names a group at level `a`, the main test's Monte
Carlo p-value is at most `a` for the same shuffles. -/
theorem detection_of_identifyMc (e : ExcessGrid G I J) {R : ℕ} (g : Fin R → Relabel G I) {a : ℝ}
    {c : G} (h : identifyMc e g a = some c) : mcPValue statS e g ≤ a := by
  have hcard := (identifyGroup_eq_some_iff.1 h).three_le
  obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < #(axesOf (rejectSetMc e g a) c))
  have hrej := (mem_filter.1 ((mem_axesOf _ _ _).1 hj)).2
  exact (mcPValue_maxOver_le_adj pairT (mem_univ (c, j)) e g).trans hrej

/-- The **chance that a run names some group** at level `a`, over `R` relabellings drawn
independently and uniformly. -/
noncomputable def mcIdentifyProb (e : ExcessGrid G I J) (R : ℕ) (a : ℝ) : ℝ :=
  (∑ g : Fin R → Relabel G I, if (identifyMc e g a).isSome then (1 : ℝ) else 0) /
    Fintype.card (Relabel G I) ^ R

/-- On fixed data, the chance of naming someone is at most the chance that the main test rejects. -/
theorem mcIdentifyProb_le_mcRejectProb (e : ExcessGrid G I J) (R : ℕ) (a : ℝ) :
    mcIdentifyProb e R a ≤ mcRejectProb (Relabel G I) statS e R a := by
  unfold mcIdentifyProb mcRejectProb
  gcongr with g
  split_ifs with hname hrej
  · exact le_rfl
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hname
    exact absurd (detection_of_identifyMc e g hc) hrej
  · exact zero_le_one
  · exact le_rfl

/-- **Weak error control for naming, exact version.** Under the complete null, the chance that the
run names anyone at level `a` is at most `a`. -/
theorem registered_identifyExact_le {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (data : Ω → RateGrid G I J)
    (hnull : LawInvariant (Relabel G I) P fun ω => excess (data ω)) {a : ℝ} (ha : 0 ≤ a) :
    P.probOf (fun ω => (identifyExact (excess (data ω)) a).isSome) ≤ a := by
  refine (P.probOf_mono fun ω hname => ?_).trans (registered_exact_valid P data hnull ha)
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hname
  exact detection_of_identifyExact _ hc

/-- **Weak error control for naming.** Under the complete null, the chance that the run names anyone
at level `a` is at most `a`. The chance is over the data and the `R` shuffles. A name implies a
detection, so naming inherits the validity of the main test. -/
theorem registered_identifyMc_le {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (data : Ω → RateGrid G I J)
    (hnull : LawInvariant (Relabel G I) P fun ω => excess (data ω)) (R : ℕ) {a : ℝ}
    (ha : 0 ≤ a) : P.expect (fun ω => mcIdentifyProb (excess (data ω)) R a) ≤ a :=
  (P.expect_mono fun _ => mcIdentifyProb_le_mcRejectProb _ R a).trans
    (registered_mc_valid P data hnull R ha)

/-- Let `J0` be a set of axes that leaves out at most two. A named group rejects on at least three
axes, so it rejects on some axis of `J0`. On fixed data, the chance of a name is therefore at most
the chance of a rejection on `J0`. -/
theorem mcIdentifyProb_le_mcFamilyRejectProb (e : ExcessGrid G I J) (J0 : Finset J)
    (hJ0 : #J0ᶜ ≤ 2) (R : ℕ) (a : ℝ) :
    mcIdentifyProb e R a ≤
      mcFamilyRejectProb (Relabel G I) pairT (axisPairs G J0) e R a := by
  unfold mcIdentifyProb mcFamilyRejectProb
  gcongr with g
  split_ifs with hname hrej
  · exact le_rfl
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hname
    have hthree := (identifyGroup_eq_some_iff.1 hc).three_le
    obtain ⟨h, hh, hmem⟩ := exists_axisPairs_mem_of_card (J0 := J0)
      (by omega : #J0ᶜ < #(axesOf (rejectSetMc e g a) c))
    exact absurd ⟨h, hh, (mem_filter.1 hmem).2⟩ hrej
  · exact zero_le_one
  · exact le_rfl

/-- **Error control for naming when at most two behaviors carry an effect.** Let the excesses on the
axes `J0`, for all groups together, have a law that relabelling does not change. Let at most two
axes lie outside `J0`; they may carry any effect. Then the chance that the run names anyone at level
`a` is still at most `a`. A name needs three rejecting axes, so one of them lies in `J0`.

The number two belongs to the threshold three. The earlier rule `nameGroup` accepts two rejecting
axes in small audits. For it, at most **one** axis may lie outside `J0`
(`registered_axisCount_mc_le` with `k = 2`). -/
theorem registered_identifyMc_le_of_axisNulls {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (data : Ω → RateGrid G I J) (J0 : Finset J) (hJ0 : #J0ᶜ ≤ 2)
    (hnull : LawInvariant (Relabel G I) P fun ω => axisSlice J0 (excess (data ω))) (R : ℕ)
    {a : ℝ} (ha : 0 ≤ a) : P.expect (fun ω => mcIdentifyProb (excess (data ω)) R a) ≤ a :=
  (P.expect_mono fun _ => mcIdentifyProb_le_mcFamilyRejectProb _ J0 hJ0 R a).trans
    (registered_strongFWER_axisNulls P data J0 hnull R ha)

open Classical in
/-- **The same for any threshold `k`.** Let fewer than `k` axes lie outside `J0`, and let
relabelling keep the law of the excesses on `J0`. Then the chance that some group rejects on `k`
axes or more is at most `a`. So a rule that asks for `k` rejecting axes names anyone with chance at
most `a`. -/
theorem registered_axisCount_mc_le {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (data : Ω → RateGrid G I J) (J0 : Finset J) {k : ℕ} (hJ0 : #J0ᶜ < k)
    (hnull : LawInvariant (Relabel G I) P fun ω => axisSlice J0 (excess (data ω))) (R : ℕ)
    {a : ℝ} (ha : 0 ≤ a) :
    P.expect (fun ω =>
      mcEventProb (fun S => ∃ c, k ≤ #(axesOf S c)) (excess (data ω)) R a) ≤ a := by
  refine (P.expect_mono fun ω => ?_).trans (registered_strongFWER_axisNulls P data J0 hnull R ha)
  unfold mcEventProb mcFamilyRejectProb
  gcongr with g
  split_ifs with count rejects
  · exact le_rfl
  · obtain ⟨c, hc⟩ := count
    obtain ⟨h, hh, hmem⟩ := exists_axisPairs_mem_of_card (J0 := J0) (hJ0.trans_le hc)
    exact absurd ⟨h, hh, (mem_filter.1 hmem).2⟩ rejects
  · exact zero_le_one
  · exact le_rfl

end Run

end LeanInterp.DifferentialTreatmentTest
