import LeanInterp.LearningInTheLimit.Generation

/-!
# Coverable cores, finite witnesses, and generation on finite classes

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Lemma 6.15, Definition 6.21, Theorems 6.16 and
6.22.

**Plain intuition.** Among finitely many hypotheses that are all still consistent with the pairs
seen, some have every positive covered by a pair that crosses all of them. These form the
**coverable core**. The core can share a presentation, so it is confusable (Lemma 6.15). A
**witness assignment** gives each hypothesis a finite set of positives. The **active family** after
some pairs holds the consistent hypotheses whose witnesses have appeared. The assignment is
**compatible** if the active family always has a common positive not yet seen. A compatible
assignment gives a generator (Theorem 6.22(a)). On finite classes a compatible assignment exists
exactly when every confusable family has an infinite common support (Theorem 6.22(b)), and that
condition characterizes generation (Theorem 6.16).

## Main declarations

* `coverableCore K`: the coverable core `D(K)`.
* `coverableCore_eq_empty_or_confusable`: Lemma 6.15.
* `CompatibleWitness C T`: Definition 6.21.
* `ctrGeneratable_of_compatible`: Theorem 6.22(a).
* `exists_compatible_iff`: Theorem 6.22(b).
* `ctrGeneratable_iff_confusable_infinite`: Theorem 6.16.
-/

namespace LeanInterp.LearningInTheLimit

variable {X : Type*}

/-- The **coverable core** `D(K)` of a family `K`: the members all of whose positives have a
partner that crosses every cut of `K` (Section 6.2). -/
def coverableCore (K : Set (Set X)) : Set (Set X) :=
  {g | g ∈ K ∧ g ⊆ pointsOf (Gamma K)}

/-- The points of pairs grow with the set of pairs. -/
theorem pointsOf_mono {E E' : Set (Sym2 X)} (h : E ⊆ E') : pointsOf E ⊆ pointsOf E' :=
  fun _ ⟨p, hp, hx⟩ => ⟨p, h hp, hx⟩

/-- The common crossings of a larger family are common crossings of a subfamily. -/
theorem Gamma_anti {K K' : Set (Set X)} (h : K ⊆ K') : Gamma K' ⊆ Gamma K :=
  fun _ hp g hg => hp g (h hg)

/-- **Lemma 6.15 (coverable core).** For a finite family of nonempty hypotheses over a countable
domain, the coverable core is empty or confusable. -/
theorem coverableCore_eq_empty_or_confusable [Countable X] {K : Set (Set X)} (hK : K.Finite)
    (hne : ∀ g ∈ K, g.Nonempty) : coverableCore K = ∅ ∨ Confusable (coverableCore K) := by
  by_cases hD : (coverableCore K).Nonempty
  · right
    have hDK : coverableCore K ⊆ K := fun g hg => hg.1
    refine ⟨hK.subset hDK, hD, ?_⟩
    obtain ⟨g, hg⟩ := hD
    have hU : (⋃₀ coverableCore K).Nonempty :=
      (hne g hg.1).mono (Set.subset_sUnion_of_mem hg)
    have hsub : ⋃₀ coverableCore K ⊆ pointsOf (Gamma (coverableCore K)) := by
      rintro x ⟨h, hh, hx⟩
      exact pointsOf_mono (Gamma_anti hDK) (hh.2 hx)
    obtain ⟨P, hP, hc⟩ := (exists_covering_stream_iff (Set.to_countable _) hU).2 hsub
    exact ⟨P, hP, hc⟩
  · left
    exact Set.not_nonempty_iff_eq_empty.1 hD

/-! ### Definition 6.21 and Theorem 6.22(a) -/

/-- The **active family** after the pairs `E` (Definition 6.21): the members of `C` that every
pair of `E` crosses and whose witnesses `T h` all appear in `E`. -/
def activeFamily (C : Set (Set X)) (T : Set X → Set X) (E : Set (Sym2 X)) : Set (Set X) :=
  {h | h ∈ C ∧ (∀ p ∈ E, Crosses h p) ∧ T h ⊆ pointsOf E}

/-- A **compatible witness assignment** (Definition 6.21): each member `h` of `C` gets a finite
set `T h ⊆ h` of witnesses, and for every finite set `E` of pairs with a nonempty active family,
the common support of the active family is not contained in the points of `E`. -/
structure CompatibleWitness (C : Set (Set X)) (T : Set X → Set X) : Prop where
  /-- Each witness set is finite. -/
  finite : ∀ h ∈ C, (T h).Finite
  /-- Witnesses are positives. -/
  subset : ∀ h ∈ C, T h ⊆ h
  /-- The active family always has a common positive not yet seen. -/
  compat : ∀ E : Set (Sym2 X), E.Finite → (activeFamily C T E).Nonempty →
    ¬ ⋂₀ activeFamily C T E ⊆ pointsOf E

open Classical in
/-- The generator of Theorem 6.22(a): output a common positive of the active family that has not
been seen, if there is one. -/
noncomputable def witnessGenerator [Nonempty X] (C : Set (Set X)) (T : Set X → Set X) :
    CtrGenerator X :=
  fun l =>
    if h : ∃ x, x ∈ ⋂₀ activeFamily C T (listPairs l) \ listPoints l then Classical.choose h
    else Classical.arbitrary X

/-- **Theorem 6.22(a).** A class with a compatible witness assignment is contrastively
generatable. -/
theorem ctrGeneratable_of_compatible [Nonempty X] {C : Set (Set X)} {T : Set X → Set X}
    (hT : CompatibleWitness C T) : CtrGeneratable C := by
  refine ⟨witnessGenerator C T, fun S hS P hP => ?_⟩
  have hcross := (isCtrPresentation_zero_iff.1 hP).1
  have hcov := (isCtrPresentation_zero_iff.1 hP).2
  obtain ⟨M, hM⟩ := exists_seen_of_covers (hT.finite S hS) fun x hx => hcov x (hT.subset S hS hx)
  refine ⟨M, fun n hn => ?_⟩
  have hact : S ∈ activeFamily C T (listPairs (streamPrefix P n)) := by
    refine ⟨hS, fun p hp => ?_, ?_⟩
    · obtain ⟨t, -, rfl⟩ := (mem_listPairs_streamPrefix P n p).1 hp
      exact hcross t
    · intro x hx
      have := hM n hn hx
      rw [seenPoints_eq_listPoints] at this
      exact this
  have hnc := hT.compat _ (listPairs_finite _) ⟨S, hact⟩
  have hex : ∃ x, x ∈ ⋂₀ activeFamily C T (listPairs (streamPrefix P n)) \
      listPoints (streamPrefix P n) := by
    by_contra hno
    exact hnc fun x hx => by_contra fun hx' => hno ⟨x, hx, hx'⟩
  have hch := Classical.choose_spec hex
  have hgen : witnessGenerator C T (streamPrefix P n) = Classical.choose hex := by
    simp only [witnessGenerator, hex, ↓reduceDIte]
  rw [hgen]
  refine ⟨hch.1 S hact, ?_⟩
  rw [seenPoints_eq_listPoints]
  exact hch.2

/-! ### Theorem 6.22(b) and Theorem 6.16 -/

open Classical in
/-- A chosen positive of `h` outside the points of `Γ(K)`, when there is one. -/
noncomputable def witnessPoint [Nonempty X] (h : Set X) (K : Set (Set X)) : X :=
  if hh : ¬ h ⊆ pointsOf (Gamma K) then Classical.choose (Set.not_subset.1 hh)
  else Classical.arbitrary X

/-- **Theorem 6.22(b), hard direction.** On a finite class of nonempty hypotheses over a countable
domain, if every confusable family has an infinite common support, a compatible witness
assignment exists. The witnesses of `h` are one uncoverable positive for each subfamily `K`
containing `h` where one exists. -/
theorem exists_compatible_of_confusable_infinite [Countable X] [Nonempty X] {C : Set (Set X)}
    (hC : C.Finite) (hne : ∀ g ∈ C, g.Nonempty)
    (h : ∀ K ⊆ C, Confusable K → (⋂₀ K).Infinite) : ∃ T, CompatibleWitness C T := by
  classical
  let T : Set X → Set X := fun g =>
    (fun K => witnessPoint g K) '' {K | K ⊆ C ∧ g ∈ K ∧ ¬ g ⊆ pointsOf (Gamma K)}
  refine ⟨T, ⟨fun g _ => ?_, fun g _ => ?_, fun E hE hact => ?_⟩⟩
  · exact (hC.finite_subsets.subset (t := {K | K ⊆ C ∧ g ∈ K ∧ ¬ g ⊆ pointsOf (Gamma K)})
    fun K hK => hK.1).image _
  · intro x hx
    simp only [T] at hx
    obtain ⟨K, hKmem, rfl⟩ := hx
    have hK : ¬ g ⊆ pointsOf (Gamma K) := hKmem.2.2
    simp only [witnessPoint, hK, not_false_eq_true, dite_true]
    exact (Classical.choose_spec (Set.not_subset.1 hK)).1
  · obtain ⟨K, hKdef⟩ : ∃ K : Set (Set X), K = versionSpace C E := ⟨_, rfl⟩
    have hmemK : ∀ g, g ∈ K ↔ g ∈ C ∧ ∀ p ∈ E, Crosses g p := fun g => by rw [hKdef]; rfl
    have hKC : K ⊆ C := fun g hg => ((hmemK g).1 hg).1
    have hKfin : K.Finite := hC.subset hKC
    have hcore : activeFamily C T E ⊆ coverableCore K := by
      intro g hg
      have hgK : g ∈ K := (hmemK g).2 ⟨hg.1, hg.2.1⟩
      refine ⟨hgK, ?_⟩
      by_contra hnot
      have hmem : witnessPoint g K ∈ T g := ⟨K, ⟨hKC, hgK, hnot⟩, rfl⟩
      obtain ⟨p, hpE, hxp⟩ := hg.2.2 hmem
      have hpG : p ∈ Gamma K := fun g' hg' => ((hmemK g').1 hg').2 p hpE
      have hspec : witnessPoint g K ∉ pointsOf (Gamma K) := by
        simp only [witnessPoint, hnot, not_false_eq_true, dite_true]
        exact (Classical.choose_spec (Set.not_subset.1 hnot)).2
      exact hspec ⟨p, hpG, hxp⟩
    have hDne : (coverableCore K).Nonempty := hact.mono hcore
    have hconf : Confusable (coverableCore K) := by
      rcases coverableCore_eq_empty_or_confusable hKfin
        (fun g hg => hne g (hKC hg)) with h0 | h0
      · exact absurd h0 hDne.ne_empty
      · exact h0
    have hinf := h (coverableCore K) (fun g hg => hKC hg.1) hconf
    have hsub : ⋂₀ coverableCore K ⊆ ⋂₀ activeFamily C T E := Set.sInter_subset_sInter hcore
    intro hin
    have hEfin : (pointsOf E).Finite := by
      have : pointsOf E = ⋃ p ∈ E, {x | x ∈ p} := by
        ext x; simp [pointsOf]
      rw [this]
      exact hE.biUnion fun p _ => by
        induction p using Sym2.ind with
        | _ a b => exact (Set.toFinite {a, b}).subset fun x hx => by simpa using hx
    exact hinf ((hEfin.subset (hsub.trans hin)))

/-- **Theorem 6.22(b).** A finite class of nonempty hypotheses over a countable domain has a
compatible witness assignment if and only if every confusable family has an infinite common
support. -/
theorem exists_compatible_iff [Countable X] [Nonempty X] {C : Set (Set X)} (hC : C.Finite)
    (hne : ∀ g ∈ C, g.Nonempty) :
    (∃ T, CompatibleWitness C T) ↔ ∀ K ⊆ C, Confusable K → (⋂₀ K).Infinite := by
  refine ⟨fun ⟨T, hT⟩ _ hK hconf =>
    not_ctrGeneratable_of_confusable (ctrGeneratable_of_compatible hT) hK hconf,
    exists_compatible_of_confusable_infinite hC hne⟩

/-- **Theorem 6.16 (ordinary generation on finite classes).** A finite class of nonempty
hypotheses over a countable domain is contrastively generatable if and only if every confusable
family of its members has an infinite common support. -/
theorem ctrGeneratable_iff_confusable_infinite [Countable X] [Nonempty X] {C : Set (Set X)}
    (hC : C.Finite) (hne : ∀ g ∈ C, g.Nonempty) :
    CtrGeneratable C ↔ ∀ K ⊆ C, Confusable K → (⋂₀ K).Infinite :=
  ⟨fun h _ hK hconf => not_ctrGeneratable_of_confusable h hK hconf,
    fun h => let ⟨_, hT⟩ := exists_compatible_of_confusable_infinite hC hne h
      ctrGeneratable_of_compatible hT⟩

end LeanInterp.LearningInTheLimit
