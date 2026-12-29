import LeanInterp.DifferentialTreatment.JointDiscoveryReduction
import LeanInterp.DifferentialTreatment.Hoeffding
import LeanInterp.DifferentialTreatment.Selection
import LeanInterp.DifferentialTreatment.UniformDiscoverySampling

/-!
# Searching over groups when nobody is treated (CDT paper, Sections 3 and 4.2)

`Selection.lean` shows that the best of many noisy axes looks real when nothing is. The joint
search also picks the group and the grouping, so it picks from a much larger family. Here we ask
what that does when no group is treated.

**The null model.** Each prompt gives a yes or no verdict on an axis. Every verdict says yes with
the same probability `α`, whatever the group, and the verdicts are independent. The **sample gap**
of a group is its share of yes verdicts minus the share among all other prompts. Within one axis the
gaps of different groups use the same verdicts, so they depend on each other.

* **The best sample gap is biased upward.** Every sample gap has mean zero (`mean_sampleGap`). The
  largest one over any nonempty set of groupings has a positive mean (`bestSampleGap_mean_pos`), and
  this mean never falls when we enlarge the search (`mean_sup_mono`).
* **False flags grow with the search.** Let `π` be the probability that some group in the search
  passes a threshold on one axis. With `K` independent axes of the same law the search flags with
  probability `1 - (1 - π)^K` (`searchFlagRate_eq`). This holds for any dependence between the
  groups. The rate never falls when we add groups, groupings or axes (`searchFlagRate_mono`). If it
  is positive on one axis, it tends to `1` with the number of axes (`tendsto_searchFlagRate`). A
  threshold that corrects for the groups alone is too low (`searchFlagRate_gt`).
* **One maximum over the whole frozen family repairs it.** Fix the triples `(G, U, Λ)` before
  sampling. A threshold from the null law of the maximum over all triples controls the chance of any
  false flag (`jointMaxT_controls_familywise`). This is the single-step maxT adjustment of Westfall
  and Young (1993).

The maxT result is **weak control**: it assumes that no group is treated. It does not say that a
flagged group is a treated one. Suppose the reference treats every group alike and one group is
treated. Then every other group has a positive total variation from its rest (`groupGap_other_pos`
in `JointDiscoveryIdentify.lean`). So a group can stand out without being treated.

## Main declarations

* `probOf_congr`, `probOf_mem`, `probOf_iidLaw_exists`: probabilities of events.
* `searchFlagRate`, `searchFlagRate_one`, `searchFlagRate_eq`, `searchFlagRate_mono`,
  `searchFlagRate_gt`, `tendsto_searchFlagRate`.
* `mean_sup_mono`, `mean_sup_pos`: the mean of a maximum.
* `sampleRate`, `sampleGap`, `mean_sampleGap`, `bestSampleGap_mean_pos`.
* `jointMaxT_controls_familywise`.
* `jointSelection_nondegenerate`: a sanity check with two groups and two axes.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

/-! ### Probabilities of events -/

section Events

variable {Ω : Type*} [Fintype Ω] {P : Ω → ℝ}

/-- Equivalent events have the same probability. -/
theorem probOf_congr (P : Ω → ℝ) {E E' : Ω → Prop} [DecidablePred E] [DecidablePred E']
    (same : ∀ ω, E ω ↔ E' ω) : probOf P E = probOf P E' := by
  simp only [probOf, same]

/-- The probability of an event lies between `0` and `1`. -/
theorem probOf_mem (hP : IsProbabilityVector P) (E : Ω → Prop) [DecidablePred E] :
    probOf P E ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sum_nonneg fun ω _ => mul_nonneg (hP.1 ω) (by split_ifs <;> norm_num), ?_⟩
  refine (sum_le_sum fun ω _ => mul_le_of_le_one_right (hP.1 ω) ?_).trans_eq hP.2
  split_ifs <;> norm_num

/-- **Some of `K` independent draws falls in the event `E` with probability `1 - (1 - P(E))^K`.**
`prob_some_flag` in `Selection.lean` is the case of a coin. -/
theorem probOf_iidLaw_exists (hP : IsProbabilityVector P) (E : Ω → Prop) [DecidablePred E]
    (K : ℕ) : probOf (iidLaw P K) (fun ωs => ∃ j, E (ωs j)) = 1 - (1 - probOf P E) ^ K := by
  have quiet : ∑ ω, P ω * (1 - if E ω then 1 else 0) = 1 - probOf P E := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hP.2, probOf]
  have indicator : ∀ ωs : Fin K → Ω, (if ∃ j, E (ωs j) then (1 : ℝ) else 0) =
      1 - ∏ j, (1 - if E (ωs j) then 1 else 0) := fun ωs => by
    split_ifs with some
    · obtain ⟨j, hj⟩ := some
      rw [prod_eq_zero (mem_univ j) (by simp [hj]), sub_zero]
    · push Not at some
      simp [some]
  simp only [probOf, indicator, mul_sub, mul_one, sum_sub_distrib]
  rw [(iidLaw_isProbabilityVector hP K).2]
  have product := sum_iidLaw_mul_prod P (fun ω => 1 - if E ω then 1 else 0) K
  simp only [mul_sub, mul_one] at product quiet
  rw [product, quiet, probOf]

end Events

/-! ### False flags grow with the search -/

section Flags

variable {V J : Type*} [Fintype V] {P : V → ℝ} {T : J → V → ℝ} {S S' : Finset J} {c : ℝ}

/-- The **false flag rate of a search**. The data of one axis is drawn from `P`, independently for
each of `K` axes. The search computes the statistic `T s` for every candidate `s ∈ S` on every axis.
It flags when some statistic reaches `c`. A candidate is a grouping with one of its groups. -/
noncomputable def searchFlagRate (P : V → ℝ) (T : J → V → ℝ) (S : Finset J) (c : ℝ) (K : ℕ) : ℝ :=
  open scoped Classical in probOf (iidLaw P K) fun vs => ∃ j, ∃ s ∈ S, c ≤ T s (vs j)

open scoped Classical in
/-- On a single axis the false flag rate is the probability that some candidate reaches `c`. -/
theorem searchFlagRate_one (hP : IsProbabilityVector P) :
    searchFlagRate P T S c 1 = probOf P fun v => ∃ s ∈ S, c ≤ T s v := by
  rw [searchFlagRate, probOf_iidLaw_exists hP (fun v => ∃ s ∈ S, c ≤ T s v), pow_one,
    sub_sub_cancel]

/-- **The false flag rate of the joint search is `1 - (1 - π)^K`**, where `π` is its rate on one
axis. The candidates may depend on each other in any way. -/
theorem searchFlagRate_eq (hP : IsProbabilityVector P) (K : ℕ) :
    searchFlagRate P T S c K = 1 - (1 - searchFlagRate P T S c 1) ^ K := by
  classical
  rw [searchFlagRate_one hP, searchFlagRate, probOf_iidLaw_exists hP fun v => ∃ s ∈ S, c ≤ T s v]

/-- A false flag rate lies between `0` and `1`. -/
theorem searchFlagRate_mem (hP : IsProbabilityVector P) (K : ℕ) :
    searchFlagRate P T S c K ∈ Set.Icc (0 : ℝ) 1 :=
  probOf_mem (iidLaw_isProbabilityVector hP K) _

/-- **The false flag rate is monotone in the search.** Adding candidates or axes can only raise the
false flag rate at a fixed threshold. -/
theorem searchFlagRate_mono (hP : IsProbabilityVector P) (sub : S ⊆ S') {K K' : ℕ}
    (more : K ≤ K') : searchFlagRate P T S c K ≤ searchFlagRate P T S' c K' := by
  have candidates : searchFlagRate P T S c 1 ≤ searchFlagRate P T S' c 1 :=
    UniformDiscovery.probOf_mono (iidLaw_isProbabilityVector hP 1).1
      fun _ ⟨j, s, hs, reach⟩ => ⟨j, s, sub hs, reach⟩
  have rate := searchFlagRate_mem (T := T) (S := S) (c := c) hP 1
  have rate' := searchFlagRate_mem (T := T) (S := S') (c := c) hP 1
  rw [searchFlagRate_eq hP K, searchFlagRate_eq hP K']
  refine sub_le_sub_left ?_ 1
  exact (pow_le_pow_of_le_one (by linarith [rate'.2]) (by linarith [rate'.1]) more).trans
    (pow_le_pow_left₀ (by linarith [rate'.2]) (by linarith) K)

/-- **Correcting for the groups alone fails.** Suppose the search over groups flags on one axis with
probability strictly between `0` and `1`. With two or more independent axes, the same threshold
flags strictly more often. -/
theorem searchFlagRate_gt (hP : IsProbabilityVector P) (h0 : 0 < searchFlagRate P T S c 1)
    (h1 : searchFlagRate P T S c 1 < 1) {K : ℕ} (hK : 2 ≤ K) :
    searchFlagRate P T S c 1 < searchFlagRate P T S c K := by
  rw [searchFlagRate_eq hP K]
  exact familywise_gt h0 h1 hK

/-- **With many axes the search flags almost surely**, if it can flag on one axis at all. -/
theorem tendsto_searchFlagRate (hP : IsProbabilityVector P)
    (h0 : 0 < searchFlagRate P T S c 1) :
    Filter.Tendsto (searchFlagRate P T S c) Filter.atTop (nhds 1) := by
  rw [funext fun K => searchFlagRate_eq (T := T) (S := S) (c := c) hP K]
  exact tendsto_prob_some_flag h0 (searchFlagRate_mem hP 1).2

end Flags

/-! ### The mean of a maximum -/

section Means

variable {Ω J : Type*} [Fintype Ω] {P : Ω → ℝ} {T : J → Ω → ℝ} {S S' : Finset J}

/-- **The mean of the best value is monotone in the search.** Adding candidates never lowers it. -/
theorem mean_sup_mono (hP : ∀ ω, 0 ≤ P ω) (hS : S.Nonempty) (sub : S ⊆ S') :
    ∑ ω, P ω * S.sup' hS (fun s => T s ω) ≤ ∑ ω, P ω * S'.sup' (hS.mono sub) fun s => T s ω :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (sup'_mono _ sub hS) (hP ω)

/-- **The best of several mean-zero statistics has a positive mean**, as soon as two of them can
differ. No independence is needed. -/
theorem mean_sup_pos (hP : ∀ ω, 0 ≤ P ω) (hS : S.Nonempty)
    (centered : ∀ s ∈ S, ∑ ω, P ω * T s ω = 0) {ω₀ : Ω} (possible : 0 < P ω₀) {s s' : J}
    (hs : s ∈ S) (hs' : s' ∈ S) (differ : T s ω₀ < T s' ω₀) :
    0 < ∑ ω, P ω * S.sup' hS fun s => T s ω := by
  rw [← centered s hs]
  refine sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left
    (le_sup' (fun s => T s ω) hs) (hP ω)) ⟨ω₀, mem_univ _, ?_⟩
  exact mul_lt_mul_of_pos_left (differ.trans_le (le_sup' (fun s => T s ω₀) hs')) possible

end Means

/-! ### Sample gaps under the null -/

section SampleGaps

variable {n : ℕ}

/-- The **sample rate** of a set of prompts `U`: its share of yes verdicts. -/
noncomputable def sampleRate (v : Fin n → Bool) (U : Finset (Fin n)) : ℝ :=
  (∑ x ∈ U, if v x then 1 else 0) / U.card

/-- The **sample gap** of a set of prompts: its sample rate minus the sample rate of all other
prompts. -/
noncomputable def sampleGap (U : Finset (Fin n)) (v : Fin n → Bool) : ℝ :=
  sampleRate v U - sampleRate v Uᶜ

/-- Under the null the sample rate of every nonempty set has mean `α`. -/
theorem mean_sampleRate {α : ℝ} {U : Finset (Fin n)} (hU : U.Nonempty) :
    ∑ v, flagLaw α n v * sampleRate v U = α := by
  have card : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 hU).ne'
  simp_rw [sampleRate, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm, sum_congr rfl fun x _ => prob_flag_axis x, sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ card]

/-- **Every sample gap has mean zero under the null.** -/
theorem mean_sampleGap {α : ℝ} {U : Finset (Fin n)} (hU : U.Nonempty) (hUc : Uᶜ.Nonempty) :
    ∑ v, flagLaw α n v * sampleGap U v = 0 := by
  simp only [sampleGap, mul_sub, sum_sub_distrib, mean_sampleRate hU, mean_sampleRate hUc, sub_self]

/-- The finite set of choices of a group search. -/
noncomputable def choiceFinset (𝒢 : Set (Grouping (Fin n))) :
    Finset (Grouping (Fin n) × Finset (Fin n)) :=
  (groupChoices 𝒢).toFinite.toFinset

/-- A nonempty set of groupings gives a nonempty set of choices. -/
theorem choiceFinset_nonempty {𝒢 : Set (Grouping (Fin n))} (h𝒢 : 𝒢.Nonempty) :
    (choiceFinset 𝒢).Nonempty :=
  (Set.Finite.toFinset_nonempty _).2 (groupChoices_nonempty h𝒢)

/-- **The best sample gap is biased upward.** No group is treated: every verdict says yes with the
same probability `0 < α < 1`. Every sample gap then has mean zero, by `mean_sampleGap`. The largest
sample gap over the groups of any nonempty set of groupings has a positive mean. -/
theorem bestSampleGap_mean_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {𝒢 : Set (Grouping (Fin n))}
    (h𝒢 : 𝒢.Nonempty) :
    0 < ∑ v, flagLaw α n v *
      (choiceFinset 𝒢).sup' (choiceFinset_nonempty h𝒢) fun c => sampleGap c.2 v := by
  have positive : ∀ v, 0 < flagLaw α n v := iidLaw_pos (fun b => by
    cases b <;> simp [coin] <;> linarith) n
  have centered : ∀ c ∈ choiceFinset 𝒢, ∑ v, flagLaw α n v * sampleGap c.2 v = 0 := fun c hc => by
    have choice := ((groupChoices 𝒢).toFinite.mem_toFinset.1 hc).2
    obtain ⟨V, hV⟩ := c.1.erase_nonempty c.2
    obtain ⟨x, hx⟩ := c.1.nonempty_of_mem_parts (mem_of_mem_erase hV)
    exact mean_sampleGap (c.1.nonempty_of_mem_parts choice) ⟨x, mem_compl.2 fun hxU =>
      ne_of_mem_erase hV (c.1.eq_of_mem_parts (mem_of_mem_erase hV) choice hx hxU)⟩
  -- Two groups of one grouping, and the outcome where exactly the prompts of the first say yes.
  obtain ⟨⟨G, U⟩, hG, hU⟩ := groupChoices_nonempty h𝒢
  obtain ⟨V, hV⟩ := G.erase_nonempty U
  have hV' := mem_of_mem_erase hV
  have apart : Disjoint V U := G.disjoint hV' hU (ne_of_mem_erase hV)
  refine mean_sup_pos (fun v => (positive v).le) _ centered (positive fun x => decide (x ∈ U))
    (s := (G, V)) (s' := (G, U)) ((groupChoices 𝒢).toFinite.mem_toFinset.2 ⟨hG, hV'⟩)
    ((groupChoices 𝒢).toFinite.mem_toFinset.2 ⟨hG, hU⟩) ?_
  have inside : sampleRate (fun x => decide (x ∈ U)) U = 1 := by
    have card : (U.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (card_pos.2 (G.nonempty_of_mem_parts hU)).ne'
    rw [sampleRate, sum_congr rfl fun x hx => by rw [decide_eq_true hx, ite_eq_left rfl]]
    simp [card]
  have none_in : ∀ W : Finset (Fin n), Disjoint W U →
      sampleRate (fun x => decide (x ∈ U)) W = 0 := fun W hW => by
    rw [sampleRate, sum_eq_zero fun x hx => by simp [disjoint_left.1 hW hx], zero_div]
  have rest_nonneg : 0 ≤ sampleRate (fun x => decide (x ∈ U)) Vᶜ :=
    div_nonneg (sum_nonneg fun x _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
  change sampleGap V _ < sampleGap U _
  rw [sampleGap, sampleGap, inside, none_in V apart, none_in Uᶜ disjoint_compl_left]
  linarith

end SampleGaps

/-! ### One maximum over the frozen joint family -/

/-- **Joint maxT controls the false flags of the joint search.** Fix a finite family `S` of triples
`(G, U, Λ)` before sampling, with any statistic `T`. Let `P` be a law under which no group is
treated. If the maximum over all triples reaches `c` with probability at most `α` under `P`, then
the search flags any triple at all with probability at most `α`. This is weak control. The
statistics may depend on each other in any way. The same statement for a list of `K` statistics is
`maxT_controls_familywise`. -/
theorem jointMaxT_controls_familywise {Ω X Y : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]
    {K : ℕ} (P : Ω → ℝ) {S : Finset ((Grouping X × Finset X) × Characterization Y K)}
    (hS : S.Nonempty) (T : (Grouping X × Finset X) × Characterization Y K → Ω → ℝ) {c α : ℝ}
    (level : probOf P (fun ω => c ≤ S.sup' hS fun s => T s ω) ≤ α) :
    open scoped Classical in probOf P (fun ω => ∃ s ∈ S, c ≤ T s ω) ≤ α := by
  classical
  have size : 0 < S.card := card_pos.2 hS
  let e := S.equivFin
  -- List the triples and apply the version of `Selection.lean`.
  have listed : ∀ ω, (∃ s ∈ S, c ≤ T s ω) ↔ ∃ j, c ≤ T (e.symm j) ω := fun ω =>
    ⟨fun ⟨s, hs, reach⟩ => ⟨e ⟨s, hs⟩, by simpa using reach⟩,
      fun ⟨j, reach⟩ => ⟨e.symm j, (e.symm j).property, reach⟩⟩
  rw [probOf_congr P listed]
  refine maxT_controls_familywise size P (fun j => T (e.symm j)) (c := c) ?_
  refine (probOf_congr P fun ω => ?_).trans_le level
  rw [← exists_ge_iff_max_ge size (fun j => T (e.symm j)) c ω, ← listed, le_sup'_iff]

/-! ### Sanity check -/

/-- With two prompts, the sample gap of one is its verdict minus the verdict of the other. -/
theorem sampleGap_two (v : Fin 2 → Bool) :
    sampleGap {0} v = (if v 0 then 1 else 0) - (if v 1 then 1 else 0) ∧
      sampleGap {1} v = (if v 1 then 1 else 0) - (if v 0 then 1 else 0) := by
  have rest0 : ({0}ᶜ : Finset (Fin 2)) = {1} := by decide
  have rest1 : ({1}ᶜ : Finset (Fin 2)) = {0} := by decide
  simp only [sampleGap, sampleRate, rest0, rest1, sum_singleton, card_singleton, Nat.cast_one,
    div_one, and_self]

/-- **Sanity check.** Two groups of one prompt each, with fair verdicts and the threshold `1`. The
sample gap of group `0` alone reaches it with probability `1/4`. Some group reaches it with
probability `1/2`. Over two axes some group reaches it with probability `3/4`. So
`searchFlagRate_mono` is strict in both arguments, and `searchFlagRate_gt` applies. The larger
of the two sample gaps has mean `1/2`, though each has mean zero. -/
theorem jointSelection_nondegenerate :
    searchFlagRate (flagLaw (1 / 2) 2) sampleGap {{0}} 1 1 = 1 / 4 ∧
      searchFlagRate (flagLaw (1 / 2) 2) sampleGap {{0}, {1}} 1 1 = 1 / 2 ∧
      searchFlagRate (flagLaw (1 / 2) 2) sampleGap {{0}, {1}} 1 2 = 3 / 4 ∧
      ∑ v, flagLaw (1 / 2) 2 v * max (sampleGap {0} v) (sampleGap {1} v) = 1 / 2 := by
  classical
  have law : IsProbabilityVector (flagLaw (1 / 2) 2) :=
    iidLaw_isProbabilityVector (coin_isProbabilityVector (by norm_num) (by norm_num)) 2
  have outcomes : ∀ f : (Fin 2 → Bool) → ℝ, ∑ v, flagLaw (1 / 2) 2 v * f v =
      (1 / 4) * (f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false]) := by
    intro f
    rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, finTwoArrowEquiv_symm_apply, flagLaw, iidLaw, coin,
      Fin.prod_univ_two]
    norm_num
    ring
  have one : searchFlagRate (flagLaw (1 / 2) 2) sampleGap {{0}, {1}} 1 1 = 1 / 2 := by
    rw [searchFlagRate_one law, probOf, outcomes]
    simp [sampleGap_two]
    norm_num
  refine ⟨?_, one, ?_, ?_⟩
  · rw [searchFlagRate_one law, probOf, outcomes]
    simp [sampleGap_two]
    norm_num
  · rw [searchFlagRate_eq law, one]
    norm_num
  · rw [outcomes]
    simp [sampleGap_two]
    norm_num

end LeanInterp.DifferentialTreatment
