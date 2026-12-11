import LeanInterp.LearningInTheLimit.Criteria

/-!
# The robustness reversal: co-singleton classes and small holes

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Section 7 (Theorems 7.2 and 7.3, Example 7.4,
Corollary 7.5(b), Example 7.6).

**Plain intuition.** On clean data a contrastive presentation tells the learner less than a text,
because the direction of each pair is hidden. Under corruption the order can flip. Take the
**co-singleton class**: the hypothesis `h s` is "everything except the one point `s`". One wrong
example in a text can pose as the hole, so a text cannot identify `s`. In a contrastive
presentation every honest pair must contain the hole `s`, so a pair that misses `s` is visibly
corrupt. A learner that counts, for each point, the pairs that miss it succeeds under any finite
number of corrupt pairs, and it does not need to know the number.

## Main declarations

* `coSingleton s`, `coSingletonClass X`: the hypothesis `X \ {s}` and the class of all of them.
* `crosses_coSingleton_iff`: a pair is valid for `X \ {s}` exactly when it contains `s`.
* `not_txtIdentifiable_of_small_holes`, `coSingleton_not_txtIdentifiable_one`: Theorem 7.2 and
  Corollary 7.5(b).
* `absenceCount`, `algorithm1`: Algorithm 1, the absence count.
* `coSingleton_finCtrIdentifiable`: Theorem 7.3.
-/

namespace LeanInterp.LearningInTheLimit

variable {X : Type*}

/-! ### Co-singleton hypotheses -/

/-- The **co-singleton hypothesis** `h s` (Definition 7.1): every point is positive except the
single hole `s`. -/
def coSingleton (s : X) : Set X := {s}ᶜ

/-- The **co-singleton class** `ℋco` (Definition 7.1): all co-singleton hypotheses. -/
def coSingletonClass (X : Type*) : Set (Set X) := Set.range coSingleton

/-- A pair is valid for the co-singleton `h s` exactly when it contains the hole `s` and has two
distinct points. This is why a pair missing `s` is visibly corrupt. -/
theorem crosses_coSingleton_iff {s : X} {p : Sym2 X} :
    Crosses (coSingleton s) p ↔ s ∈ p ∧ ¬ p.IsDiag := by
  induction p using Sym2.ind with
  | _ a b =>
    simp only [crosses_mk, coSingleton, Set.mem_compl_iff, Set.mem_singleton_iff, Sym2.mem_iff,
      Sym2.mk_isDiag_iff]
    by_cases ha : a = s <;> by_cases hb : b = s <;> subst_vars <;> simp_all <;> tauto

/-! ### Text fragility -/

/-- Over a countably infinite domain, if two distinct members of `C` have at most `r` points
outside them, then `C` is not identifiable from `r`-corrupted texts. The enumeration of the
domain, listing each point once, is an `r`-corrupted text for both. -/
theorem not_txtIdentifiable_of_small_holes [Infinite X] [Countable X] {C : Set (Set X)} {r : ℕ}
    {S T : Set X} (hS : S ∈ C) (hT : T ∈ C) (hne : S ≠ T) (hSr : Sᶜ.encard ≤ r)
    (hTr : Tᶜ.encard ≤ r) : ¬ TxtIdentifiable r C := by
  obtain ⟨d⟩ := nonempty_denumerable X
  let e : ℕ → X := fun t => (Denumerable.eqv X).symm t
  have hfull : ∀ U : Set X, Uᶜ.encard ≤ r → IsCorruptedText r U e := by
    intro U hU
    refine ⟨?_, fun x _ => ⟨Denumerable.eqv X x, by simp [e]⟩⟩
    have : {t | e t ∉ U} = (Denumerable.eqv X) '' Uᶜ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_compl_iff, e]
      constructor
      · intro h
        exact ⟨_, h, by simp⟩
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
    rw [this, (Denumerable.eqv X).injective.encard_image]
    exact hU
  exact not_identifiable_of_shared hS hT hne e (hfull S hSr) (hfull T hTr)

/-- **Theorem 7.2 (text fragility).** The co-singleton class is not identifiable from texts with
one wrong example, over any countably infinite domain. -/
theorem coSingleton_not_txtIdentifiable_one [Infinite X] [Countable X] :
    ¬ TxtIdentifiable 1 (coSingletonClass X) := by
  obtain ⟨s, t, hst⟩ := exists_pair_ne X
  refine not_txtIdentifiable_of_small_holes (r := 1) (S := coSingleton s) (T := coSingleton t)
    ⟨s, rfl⟩ ⟨t, rfl⟩ ?_ ?_ ?_
  · intro h
    have := congrArg (fun U => s ∈ U) h
    simp [coSingleton, hst] at this
  · simp [coSingleton]
  · simp [coSingleton]

/-! ### Algorithm 1: the absence count -/

section Algorithm

variable [DecidableEq X]

/-- The **absence count** `aₙ(x)` of a point `x` after the pairs `l`: how many pairs of `l` do not
contain `x` (Algorithm 1, step 1). -/
def absenceCount (x : X) (l : List (Sym2 X)) : ℕ :=
  l.countP fun p => decide (x ∉ p)

/-- The points that appear in some pair of `l`: the paper's `Seen` set. -/
def listPoints (l : List (Sym2 X)) : Set X := {x | ∃ p ∈ l, x ∈ p}

/-- `s` is a point of least absence count among the points seen in `l`. -/
def IsLeastAbsent (l : List (Sym2 X)) (s : X) : Prop :=
  s ∈ listPoints l ∧ ∀ y ∈ listPoints l, absenceCount s l ≤ absenceCount y l

open Classical in
/-- **Algorithm 1** (absence count for the co-singleton class): return `h s*` where `s*` is a seen
point of smallest absence count. Ties are broken by an arbitrary fixed choice, which suffices for
the proof of Theorem 7.3. The paper breaks ties by an enumeration of the domain, which makes the
rule computable. -/
noncomputable def algorithm1 (l : List (Sym2 X)) : Set X :=
  if h : ∃ s, IsLeastAbsent l s then coSingleton h.choose else ∅

/-- The absence count of the prefix of length `n` counts the indices below `n` whose pair misses
`x`. -/
theorem absenceCount_streamPrefix (x : X) (P : ℕ → Sym2 X) (n : ℕ) :
    absenceCount x (streamPrefix P n) = ((Finset.range n).filter fun t => x ∉ P t).card := by
  induction n with
  | zero => simp [absenceCount, streamPrefix]
  | succ n ih =>
    have h : streamPrefix P (n + 1) = streamPrefix P n ++ [P n] := by
      rw [streamPrefix, List.ofFn_succ']
      simp [streamPrefix]
    rw [h, absenceCount, List.countP_append, ← absenceCount, ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases hx : x ∈ P n <;> simp [hx]

omit [DecidableEq X] in
/-- The points listed in the prefix of length `n` are the points seen in the first `n` pairs. -/
theorem mem_listPoints_streamPrefix (x : X) (P : ℕ → Sym2 X) (n : ℕ) :
    x ∈ listPoints (streamPrefix P n) ↔ x ∈ seenPoints P n := by
  simp only [listPoints, seenPoints, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, hx⟩
    obtain ⟨t, ht, rfl⟩ := (mem_seenAt_iff P n p).1 hp
    exact ⟨t, ht, hx⟩
  · rintro ⟨t, ht, hx⟩
    exact ⟨P t, (mem_seenAt_iff P n _).2 ⟨t, ht, rfl⟩, hx⟩

omit [DecidableEq X] in
/-- The points of one pair form a finite set. -/
theorem finite_mem_sym2 (p : Sym2 X) : {x | x ∈ p}.Finite := by
  induction p using Sym2.ind with
  | _ a b =>
    refine (Set.toFinite {a, b}).subset fun x hx => ?_
    simpa [Sym2.mem_iff] using hx

/-- The target's own absence count never exceeds the number of corrupt pairs, because a pair that
misses the hole `s` is not valid for `h s`. -/
theorem absenceCount_target_le {s : X} {k : ℕ} {P : ℕ → Sym2 X}
    (hP : IsCtrPresentation k (coSingleton s) P) (n : ℕ) :
    absenceCount s (streamPrefix P n) ≤ k := by
  rw [absenceCount_streamPrefix]
  have hsub : (↑((Finset.range n).filter fun t => s ∉ P t) : Set ℕ) ⊆
      corruptTimes (coSingleton s) P := fun t ht h =>
    (Finset.mem_filter.1 ht).2 (crosses_coSingleton_iff.1 h).1
  have := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard] at this
  exact_mod_cast this.trans hP.corrupt_le

variable [Infinite X]

omit [DecidableEq X] in
/-- On a corrupted presentation of `h s`, infinitely many points `u` have an honest pair
`{s, u}`, and each such pair misses every other point. This is the structure that makes the absence
count of every wrong point grow without bound. -/
theorem exists_honest_pairs {s : X} {k : ℕ} {P : ℕ → Sym2 X}
    (hP : IsCtrPresentation k (coSingleton s) P) :
    ∃ (U : Set X) (τ : X → ℕ), U.Infinite ∧ s ∉ U ∧ ∀ u ∈ U, P (τ u) = s(s, u) := by
  have hcor : (corruptTimes (coSingleton s) P).Finite :=
    Set.finite_of_encard_le_coe hP.corrupt_le
  set B : Set X := {x | ∃ t ∈ corruptTimes (coSingleton s) P, x ∈ P t} with hBdef
  have hB : B.Finite := by
    have : B = ⋃ t ∈ corruptTimes (coSingleton s) P, {x | x ∈ P t} := by
      ext x; simp [B]
    rw [this]
    exact hcor.biUnion fun t _ => finite_mem_sym2 _
  have hU : (insert s B)ᶜ.Infinite := (hB.insert s).infinite_compl
  have hhon : ∀ u ∈ (insert s B)ᶜ, ∃ t, P t = s(s, u) := by
    intro u hu
    have hus : u ≠ s := fun h => hu (Or.inl h)
    obtain ⟨t, ht⟩ := hP.covers u (by simpa [coSingleton] using hus)
    have hnc : t ∉ corruptTimes (coSingleton s) P := fun h => hu (Or.inr ⟨t, h, ht⟩)
    have hs := (crosses_coSingleton_iff.1 (not_not.1 hnc)).1
    exact ⟨t, (Sym2.mem_and_mem_iff hus.symm).1 ⟨hs, ht⟩⟩
  choose! τ hτ using hhon
  exact ⟨_, τ, hU, fun h => h (Or.inl rfl), hτ⟩

/-- Every point other than the hole has an absence count that grows without bound. -/
theorem absenceCount_unbounded {s : X} {k : ℕ} {P : ℕ → Sym2 X}
    (hP : IsCtrPresentation k (coSingleton s) P) {y : X} (hy : y ≠ s) (M : ℕ) :
    ∃ N, ∀ n ≥ N, M ≤ absenceCount y (streamPrefix P n) := by
  obtain ⟨U, τ, hU, hsU, hτ⟩ := exists_honest_pairs hP
  obtain ⟨V, hVsub, hVcard⟩ := (hU.sdiff (Set.finite_singleton y)).exists_subset_card_eq M
  refine ⟨V.sup τ + 1, fun n hn => ?_⟩
  rw [absenceCount_streamPrefix, ← hVcard]
  have hinj : Set.InjOn τ V := by
    intro u hu u' hu' h
    have h1 := hτ u (hVsub hu).1
    have h2 := hτ u' (hVsub hu').1
    rw [h, h2] at h1
    exact (Sym2.congr_right.1 h1).symm
  calc V.card = (V.image τ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card fun t ht => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht
      have hle : τ u ≤ V.sup τ := Finset.le_sup (f := τ) hu
      have hyu : y ≠ u := fun h => (hVsub hu).2 (by simp [h])
      simp only [Finset.mem_filter, Finset.mem_range, hτ u (hVsub hu).1, Sym2.mem_iff]
      exact ⟨by omega, by tauto⟩

/-- Eventually every point other than the hole has absence count above `k`. -/
theorem eventually_absenceCount_gt {s : X} {k : ℕ} {P : ℕ → Sym2 X}
    (hP : IsCtrPresentation k (coSingleton s) P) :
    ∀ᶠ n in Filter.atTop, ∀ y, y ≠ s → k + 1 ≤ absenceCount y (streamPrefix P n) := by
  set Y0 : Set X := ⋃ t ∈ Set.Iio (k + 1), {x | x ∈ P t} with hY0
  have hfin : Y0.Finite := (Set.finite_Iio (k + 1)).biUnion fun t _ => finite_mem_sym2 _
  have hY : ∀ᶠ n in Filter.atTop, ∀ y ∈ Y0, y ≠ s → k + 1 ≤ absenceCount y (streamPrefix P n) := by
    rw [Filter.eventually_all_finite hfin]
    intro y _
    by_cases hy : y = s
    · exact Filter.Eventually.of_forall fun n h => absurd hy h
    · obtain ⟨N, hN⟩ := absenceCount_unbounded hP hy (k + 1)
      exact Filter.eventually_atTop.2 ⟨N, fun n hn _ => hN n hn⟩
  filter_upwards [hY, Filter.eventually_ge_atTop (k + 1)] with n hn hnk y hy
  by_cases hyY : y ∈ Y0
  · exact hn y hyY hy
  · rw [absenceCount_streamPrefix]
    have : Finset.range (k + 1) ⊆ (Finset.range n).filter fun t => y ∉ P t := by
      intro t ht
      simp only [Finset.mem_range] at ht
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, fun hyt => hyY ?_⟩
      simp only [hY0, Set.mem_iUnion, Set.mem_Iio, Set.mem_ofPred_eq]
      exact ⟨t, ht, hyt⟩
    simpa using Finset.card_le_card this

/-- **Theorem 7.3, core step.** On every `k`-corrupted contrastive presentation of `h s`,
Algorithm 1 outputs `h s` from some round on. -/
theorem algorithm1_eventually {s : X} {k : ℕ} {P : ℕ → Sym2 X}
    (hP : IsCtrPresentation k (coSingleton s) P) :
    ∃ N, ∀ n ≥ N, algorithm1 (streamPrefix P n) = coSingleton s := by
  obtain ⟨U, τ, hU, hsU, hτ⟩ := exists_honest_pairs hP
  obtain ⟨u, hu⟩ := hU.nonempty
  have hbig := eventually_absenceCount_gt hP
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hbig.and (Filter.eventually_ge_atTop (τ u + 1)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hbn, hnu⟩ := hN n hn
  have hsn : s ∈ listPoints (streamPrefix P n) := by
    rw [mem_listPoints_streamPrefix]
    exact ⟨τ u, by omega, by rw [hτ u hu]; simp⟩
  have hleast : IsLeastAbsent (streamPrefix P n) s := by
    refine ⟨hsn, fun y _ => ?_⟩
    by_cases hy : y = s
    · exact hy ▸ le_rfl
    · exact (absenceCount_target_le hP n).trans (Nat.le_of_succ_le (hbn y hy))
  have huniq : ∀ s', IsLeastAbsent (streamPrefix P n) s' → s' = s := by
    intro s' hs'
    by_contra hne
    have h1 := hs'.2 s hsn
    have h2 := absenceCount_target_le hP n
    have h3 := hbn s' hne
    omega
  have hex : ∃ s', IsLeastAbsent (streamPrefix P n) s' := ⟨s, hleast⟩
  have hc := huniq _ hex.choose_spec
  simp only [algorithm1, hex, ↓reduceDIte, hc]

omit [DecidableEq X] in
/-- **Theorem 7.3 (contrastive robustness).** The co-singleton class lies in `Fin`-`CtrId`: one
identifier, Algorithm 1, identifies every `h s` from every `k`-corrupted contrastive presentation,
for every `k`, without knowing `k`. -/
theorem coSingleton_finCtrIdentifiable : FinCtrIdentifiable (coSingletonClass X) := by
  classical
  refine ⟨algorithm1, ?_⟩
  rintro _ ⟨s, rfl⟩ P ⟨k, hP⟩
  exact algorithm1_eventually hP

end Algorithm

/-- Identification that works for every finite budget works for each fixed budget `k`
(`Fin`-`CtrId ⊆ k`-`CtrId`, Section 3). -/
theorem FinCtrIdentifiable.ctrIdentifiable {C : Set (Set X)} (h : FinCtrIdentifiable C) (k : ℕ) :
    CtrIdentifiable k C := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun S hS P hP => hI S hS P ⟨k, hP⟩⟩

section Trace

/-- The six pairs of Example 7.4 on the domain `ℕ`: target `h 3`, and the third pair `{0, 4}`
is the corrupt one. -/
def tracePairs : List (Sym2 ℕ) :=
  [s(3, 0), s(3, 1), s(0, 4), s(3, 2), s(3, 4), s(3, 5)]

/-- **Example 7.4.** After the six pairs the absence counts of the points `0, …, 5` are
`4, 5, 5, 1, 4, 5`. -/
theorem trace_absenceCounts :
    [0, 1, 2, 3, 4, 5].map (fun x => absenceCount x tracePairs) = [4, 5, 5, 1, 4, 5] := by
  decide

/-- **Example 7.4, output.** The seen point `3` has the least absence count, and it is the only
such point, so Algorithm 1 returns `h 3`. -/
theorem trace_algorithm1 : algorithm1 tracePairs = coSingleton 3 := by
  have hpts : ∀ y ∈ listPoints tracePairs, y ≤ 5 := by
    rintro y ⟨p, hp, hy⟩
    simp only [tracePairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Sym2.mem_iff] at hy <;> omega
  have hleast : IsLeastAbsent tracePairs 3 := by
    refine ⟨⟨s(3, 0), by simp [tracePairs], Sym2.mem_mk_left _ _⟩, fun y hy => ?_⟩
    have := hpts y hy
    interval_cases y <;> decide
  have hex : ∃ s, IsLeastAbsent tracePairs s := ⟨3, hleast⟩
  have huniq : ∀ s', IsLeastAbsent tracePairs s' → s' = 3 := by
    intro s' hs'
    have := hpts s' hs'.1
    have h3 := hs'.2 3 hleast.1
    interval_cases s' <;> first | rfl | (exfalso; revert h3; decide)
  have hc := huniq _ hex.choose_spec
  simp only [algorithm1, hex, ↓reduceDIte, hc]

end Trace

/-- Sanity check for Theorem 7.3: on `ℕ` the co-singleton class has two distinct members, so the
theorem is not vacuous. -/
theorem coSingleton_ne : coSingleton (0 : ℕ) ≠ coSingleton 1 := by
  intro h
  have := congrArg (fun U => (0 : ℕ) ∈ U) h
  simp [coSingleton] at this

end LeanInterp.LearningInTheLimit
