import LeanInterp.LearningInTheLimit.Criteria

/-!
# Gold's theorem and Angluin's tell-tale theorem

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Theorems 3.5 and 3.6 (Gold 1967; Angluin 1980).

**Plain intuition.** If the learner sees every point together with its label (an
**informant**), it can always rule out a wrong hypothesis, so every countable class is
identifiable (Gold). If it sees only positive examples (a **text**), it cannot rule out a
hypothesis that is too large. Angluin's **tell-tale** condition says when this is not a problem:
every hypothesis `g` has a finite set `T` of its positives such that no hypothesis in the class
contains `T` and is strictly smaller than `g`. Once the learner has seen `T`, a smaller rival is
no longer possible.

## Main declarations

* `IsInformant S e`, `gold_informant`: Gold's theorem for countable classes.
* `TellTale C`: the tell-tale condition.
* `txtIdentifiable_zero_of_tellTale`: tell-tale sets give an identifier (countable classes).
* `tellTale_of_txtIdentifiable_zero`: an identifier gives tell-tale sets, by a locking sequence.
* `txtIdentifiable_zero_iff_tellTale`: Angluin's characterization (Theorem 3.6).
* `TxtIdentifiable.mono_budget`: a larger corruption budget is harder.
-/

namespace LeanInterp.LearningInTheLimit

variable {X : Type*}

/-! ### Finite sets are seen in finite time -/

/-- A finite set of points that all occur in the stream `e` has all appeared after some round. -/
theorem exists_seenAt_of_finite {e : ℕ → X} {T : Set X} (hT : T.Finite)
    (h : ∀ x ∈ T, ∃ n, x ∈ seenAt e n) : ∃ n, ∀ m ≥ n, T ⊆ seenAt e m := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨0, fun _ _ => Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨n₁, h₁⟩ := h a (Set.mem_insert _ _)
    obtain ⟨n₂, h₂⟩ := ih fun x hx => h x (Set.mem_insert_of_mem _ hx)
    refine ⟨max n₁ n₂, fun m hm => Set.insert_subset ?_ (h₂ m (le_trans (le_max_right _ _) hm))⟩
    exact seenAt_mono e (le_trans (le_max_left _ _) hm) h₁

/-! ### Gold's theorem -/

/-- `e` is an **informant** for `S` (Definition 3.3): a stream of labelled points whose labels
are correct and in which every point of the domain occurs. -/
def IsInformant (S : Set X) (e : ℕ → X × Bool) : Prop :=
  (∀ t, (e t).2 = true ↔ (e t).1 ∈ S) ∧ ∀ x, ∃ t, (e t).1 = x

/-- Whether the labelled data in `l` agree with the hypothesis `H`. -/
def ConsistentWith (H : Set X) (l : List (X × Bool)) : Prop :=
  ∀ p ∈ l, (p.2 = true ↔ p.1 ∈ H)

/-- **Gold's theorem (Theorem 3.5).** Every countable class is identifiable from informants. The
identifier outputs the first hypothesis of an enumeration that agrees with all labels seen. -/
theorem gold_informant {C : Set (Set X)} (hC : C.Countable) :
    IdentifiableIn (O := X × Bool) IsInformant C := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, by simp⟩
  obtain ⟨f, hf⟩ := hC.exists_eq_range hne
  let I : Identifier (X × Bool) X := fun l =>
    if h : ∃ i, ConsistentWith (f i) l then f (Nat.find h) else f 0
  refine ⟨I, fun S hS e he => ?_⟩
  rw [hf] at hS
  obtain ⟨j₀, rfl⟩ := hS
  have hex : ∃ j, f j = f j₀ := ⟨j₀, rfl⟩
  set j := Nat.find hex with hj
  have hjS : f j = f j₀ := Nat.find_spec hex
  have hcons : ∀ n, ConsistentWith (f j) (streamPrefix e n) := by
    intro n p hp
    obtain ⟨i, -, rfl⟩ := (mem_seenAt_iff e n p).1 hp
    rw [hjS]
    exact he.1 i
  have hbad : ∀ i < j, ∃ N, ∀ n ≥ N, ¬ ConsistentWith (f i) (streamPrefix e n) := by
    intro i hi
    have hne : f i ≠ f j₀ := fun h => Nat.find_min hex hi h
    obtain ⟨x, hx⟩ : ∃ x, ¬ (x ∈ f i ↔ x ∈ f j₀) := by
      by_contra hcon
      push Not at hcon
      exact hne (Set.ext hcon)
    obtain ⟨t, ht⟩ := he.2 x
    refine ⟨t + 1, fun n hn hc => ?_⟩
    have hmem : e t ∈ streamPrefix e n := (mem_seenAt_iff e n _).2 ⟨t, by omega, rfl⟩
    have h1 := hc _ hmem
    have h2 := he.1 t
    rw [ht] at h1 h2
    exact hx (h1.symm.trans h2)
  have hall : ∀ᶠ n in Filter.atTop,
      ∀ i ∈ Finset.range j, ¬ ConsistentWith (f i) (streamPrefix e n) := by
    rw [Filter.eventually_all_finset]
    intro i hi
    obtain ⟨N, hN⟩ := hbad i (Finset.mem_range.1 hi)
    exact Filter.eventually_atTop.2 ⟨N, hN⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hall
  refine ⟨N, fun n hn => ?_⟩
  have hex' : ∃ i, ConsistentWith (f i) (streamPrefix e n) := ⟨j, hcons n⟩
  have hfind : Nat.find hex' = j := by
    apply le_antisymm (Nat.find_min' hex' (hcons n))
    by_contra hlt
    push Not at hlt
    exact hN n hn _ (Finset.mem_range.2 hlt) (Nat.find_spec hex')
  simp only [I, dite_eq_left hex', hfind, hjS]

/-! ### Tell-tale sets give an identifier -/

/-- **Angluin's tell-tale condition** (Theorem 3.6): every member `g` of the class has a finite
set `T` of its positives such that no member `f` of the class satisfies `T ⊆ f ⊊ g`. -/
def TellTale (C : Set (Set X)) : Prop :=
  ∀ g ∈ C, ∃ T : Set X, T.Finite ∧ T ⊆ g ∧ ∀ f ∈ C, T ⊆ f → ¬ f ⊂ g

/-- **Angluin, sufficiency.** A countable class with tell-tale sets is identifiable from texts.
The identifier outputs the first hypothesis `f i` of an enumeration whose tell-tale has been seen
and which contains everything seen. -/
theorem txtIdentifiable_zero_of_tellTale {C : Set (Set X)} (hC : C.Countable)
    (htt : TellTale C) : TxtIdentifiable 0 C := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, by simp⟩
  obtain ⟨f, hf⟩ := hC.exists_eq_range hne
  have hfC : ∀ i, f i ∈ C := fun i => hf ▸ Set.mem_range_self i
  choose T hTfin hTsub hTtt using fun i => htt (f i) (hfC i)
  let elig : ℕ → List X → Prop := fun i l => T i ⊆ {x | x ∈ l} ∧ {x | x ∈ l} ⊆ f i
  let I : Identifier X X := fun l => if h : ∃ i, elig i l then f (Nat.find h) else f 0
  refine ⟨I, fun S hS e he => ?_⟩
  rw [isCorruptedText_zero_iff] at he
  rw [hf] at hS
  obtain ⟨j₀, rfl⟩ := hS
  have hex : ∃ j, f j = f j₀ := ⟨j₀, rfl⟩
  set j := Nat.find hex
  have hjS : f j = f j₀ := Nat.find_spec hex
  have hjelig : ∀ᶠ n in Filter.atTop, elig j (streamPrefix e n) := by
    have hTj : ∀ x ∈ T j, ∃ n, x ∈ seenAt e n := fun x hx =>
      exists_mem_seenAt he (hjS ▸ hTsub j hx)
    obtain ⟨N, hN⟩ := exists_seenAt_of_finite (hTfin j) hTj
    refine Filter.eventually_atTop.2 ⟨N, fun n hn => ⟨hN n hn, ?_⟩⟩
    exact hjS ▸ seenAt_subset he n
  have hbad : ∀ i < j, ∀ᶠ n in Filter.atTop, ¬ elig i (streamPrefix e n) := by
    intro i hi
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    have hfreq : ∀ N, ∃ n ≥ N, elig i (streamPrefix e n) := by
      intro N
      by_contra hno
      push Not at hno
      exact hcon (Filter.eventually_atTop.2 ⟨N, fun n hn h => h (hno n hn)⟩)
    have hsub : f j₀ ⊆ f i := by
      intro x hx
      obtain ⟨n₁, hn₁⟩ := exists_mem_seenAt he hx
      obtain ⟨n, hn, h2⟩ := hfreq n₁
      exact h2.2 (seenAt_mono e hn hn₁)
    obtain ⟨n₀, -, h0⟩ := hfreq 0
    have hT : T i ⊆ f j₀ := fun x hx => seenAt_subset he n₀ (h0.1 hx)
    have hnss : ¬ f j₀ ⊂ f i := hTtt i (f j₀) (hfC _) hT
    have heq : f i = f j₀ := by
      by_contra hne'
      exact hnss (lt_of_le_of_ne hsub (Ne.symm hne'))
    exact Nat.find_min hex hi heq
  have hall : ∀ᶠ n in Filter.atTop, ∀ i ∈ Finset.range j, ¬ elig i (streamPrefix e n) := by
    rw [Filter.eventually_all_finset]
    exact fun i hi => hbad i (Finset.mem_range.1 hi)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hjelig.and hall)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hjn, halln⟩ := hN n hn
  have hex' : ∃ i, elig i (streamPrefix e n) := ⟨j, hjn⟩
  have hfind : Nat.find hex' = j := by
    apply le_antisymm (Nat.find_min' hex' hjn)
    by_contra hlt
    push Not at hlt
    exact halln _ (Finset.mem_range.2 hlt) (Nat.find_spec hex')
  simp only [I, dite_eq_left hex', hfind, hjS]

/-! ### Identifiers give tell-tale sets -/

/-- The stream that first lists `σ` and then continues with `en`. -/
def appendStream (σ : List X) (en : ℕ → X) : ℕ → X := fun t =>
  if t < σ.length then σ.getD t (en 0) else en (t - σ.length)

/-- The prefix of `appendStream σ en` of length `|σ| + m` is `σ` followed by the prefix of `en`
of length `m`. -/
theorem streamPrefix_appendStream (σ : List X) (en : ℕ → X) (m : ℕ) :
    streamPrefix (appendStream σ en) (σ.length + m) = σ ++ streamPrefix en m := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [streamPrefix, List.getElem_ofFn, List.getElem_append, appendStream] at *
    by_cases hi : i < σ.length
    · simp [hi]
    · simp [hi]

/-- If `σ` lies in `g` and `en` presents `g`, then `appendStream σ en` presents `g`. -/
theorem isPresentation_appendStream {g : Set X} {σ : List X} {en : ℕ → X}
    (hσ : ∀ x ∈ σ, x ∈ g) (hen : IsPresentation g en) :
    IsPresentation g (appendStream σ en) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    unfold appendStream
    split_ifs with h
    · rw [List.getD_eq_getElem _ _ h]
      exact hσ _ (List.getElem_mem h)
    · exact hen ▸ Set.mem_range_self _
  · intro x hx
    obtain ⟨m, rfl⟩ := hen ▸ hx
    refine ⟨σ.length + m, ?_⟩
    simp [appendStream]

/-- The sequence of lists `σ₀, F σ₀ 0, F (F σ₀ 0) 1, …` used to build a text in the locking
sequence argument. -/
def iterSeq (σ₀ : List X) (F : List X → ℕ → List X) : ℕ → List X
  | 0 => σ₀
  | k + 1 => F (iterSeq σ₀ F k) k

/-- Reading a prefix of a list's own element at the same position gives the same value. -/
theorem getD_eq_of_isPrefix {a b : List X} (h : a <+: b) (d : X) {i : ℕ} (hi : i < a.length) :
    a.getD i d = b.getD i d := by
  rw [List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ (lt_of_lt_of_le hi h.length_le)]
  exact h.getElem hi

/-- **Locking sequence lemma** (Blum and Blum; Angluin). If an identifier identifies the countable
nonempty language `g` from texts, there is a list `σ` of elements of `g` such that the identifier
outputs `g` after `σ` followed by any further list of elements of `g`. -/
theorem exists_lockingSequence {I : Identifier X X} {g : Set X} (hc : g.Countable)
    (hg : g.Nonempty)
    (hid : ∀ e, IsPresentation g e → ∃ N, ∀ n ≥ N, I (streamPrefix e n) = g) :
    ∃ σ : List X, (∀ x ∈ σ, x ∈ g) ∧ ∀ τ : List X, (∀ x ∈ τ, x ∈ g) → I (σ ++ τ) = g := by
  by_contra hno
  push Not at hno
  obtain ⟨e₀, he₀⟩ := hc.exists_eq_range hg
  have he₀' : IsPresentation g e₀ := he₀.symm
  have step : ∀ (σ : List X) (k : ℕ), ∃ σ' τ : List X,
      ((∀ x ∈ σ, x ∈ g) ∧ I σ = g) →
        (∀ x ∈ τ, x ∈ g) ∧ I (σ ++ τ) ≠ g ∧ (σ ++ τ) <+: σ' ∧ (∀ x ∈ σ', x ∈ g) ∧ I σ' = g ∧
          k + 1 ≤ σ'.length ∧ ∀ i ≤ k, e₀ i ∈ σ' := by
    intro σ k
    by_cases hσ : (∀ x ∈ σ, x ∈ g) ∧ I σ = g
    · obtain ⟨τ, hτ, hIτ⟩ := hno σ hσ.1
      have hστ : ∀ x ∈ σ ++ τ, x ∈ g := fun x hx => by
        rcases List.mem_append.1 hx with h | h
        exacts [hσ.1 x h, hτ x h]
      obtain ⟨N, hN⟩ := hid _ (isPresentation_appendStream hστ he₀')
      set m := max N (k + 1)
      have hpre := streamPrefix_appendStream (σ ++ τ) e₀ m
      refine ⟨streamPrefix (appendStream (σ ++ τ) e₀) ((σ ++ τ).length + m), τ,
        fun _ => ⟨hτ, hIτ, ?_, ?_, ?_, ?_, ?_⟩⟩
      · rw [hpre]; exact List.prefix_append _ _
      · intro x hx
        exact seenAt_subset (isPresentation_appendStream hστ he₀') _ hx
      · exact hN _ (le_trans (le_max_left _ _) (Nat.le_add_left _ _))
      · simp only [length_streamPrefix]
        have : k + 1 ≤ m := le_max_right _ _
        omega
      · intro i hi
        rw [hpre]
        refine List.mem_append_right _ ((mem_seenAt_iff e₀ m _).2 ⟨i, ?_, rfl⟩)
        have : k + 1 ≤ m := le_max_right _ _
        omega
    · exact ⟨[], [], fun h => absurd h hσ⟩
  choose F τ hF using step
  obtain ⟨N₀, hN₀⟩ := hid e₀ he₀'
  let L : ℕ → List X := iterSeq (streamPrefix e₀ N₀) F
  have hL0 : L 0 = streamPrefix e₀ N₀ := rfl
  have hLs : ∀ k, L (k + 1) = F (L k) k := fun k => rfl
  have hinv : ∀ k, (∀ x ∈ L k, x ∈ g) ∧ I (L k) = g := by
    intro k
    induction k with
    | zero =>
      exact ⟨fun x hx => seenAt_subset he₀' N₀ hx, hN₀ N₀ le_rfl⟩
    | succ k ih =>
      have := hF (L k) k ih
      rw [hLs]
      exact ⟨this.2.2.2.1, this.2.2.2.2.1⟩
  have hprefix : ∀ k, (L k ++ τ (L k) k) <+: L (k + 1) := fun k => by
    rw [hLs]; exact (hF (L k) k (hinv k)).2.2.1
  have hchain : ∀ a b, a ≤ b → L a <+: L b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ b _ ih => exact ih.trans ((List.prefix_append _ _).trans (hprefix b))
  have hlen : ∀ k, k ≤ (L k).length := by
    intro k
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      rw [hLs]
      exact (hF (L k) k (hinv k)).2.2.2.2.2.1
  have hcov : ∀ k, ∀ i ≤ k, e₀ i ∈ L (k + 1) := fun k i hi => by
    rw [hLs]
    exact (hF (L k) k (hinv k)).2.2.2.2.2.2 i hi
  obtain ⟨d, hd⟩ := hg
  let e : ℕ → X := fun t => (L (t + 1)).getD t d
  have hlt : ∀ t, t < (L (t + 1)).length := fun t => hlen (t + 1)
  have hcoh : ∀ k (p : List X), p <+: L k → streamPrefix e p.length = p := by
    intro k p hp
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [length_streamPrefix] at h1
      have hik : i < (L k).length := lt_of_lt_of_le h2 hp.length_le
      have e1 : e i = (L k).getD i d := by
        simp only [e]
        have hmax := hchain (i + 1) (max (i + 1) k) (le_max_left _ _)
        have hmax' := hchain k (max (i + 1) k) (le_max_right _ _)
        rw [getD_eq_of_isPrefix hmax d (hlt i), getD_eq_of_isPrefix hmax' d hik]
      simp only [streamPrefix, List.getElem_ofFn]
      rw [e1, List.getD_eq_getElem _ _ hik]
      exact (hp.getElem h2).symm
  have hpres : IsPresentation g e := by
    apply Set.Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      simp only [e]
      rw [List.getD_eq_getElem _ _ (hlt t)]
      exact (hinv (t + 1)).1 _ (List.getElem_mem _)
    · intro x hx
      obtain ⟨j, rfl⟩ := he₀ ▸ hx
      have h1 := hcoh (j + 1) (L (j + 1)) (List.prefix_refl _)
      have : e₀ j ∈ streamPrefix e (L (j + 1)).length := by rw [h1]; exact hcov j j le_rfl
      obtain ⟨i, -, hi⟩ := (mem_seenAt_iff e _ _).1 this
      exact ⟨i, hi⟩
  obtain ⟨N, hN⟩ := hid e hpres
  have hp := hcoh (N + 1) _ (hprefix N)
  have hge : N ≤ (L N ++ τ (L N) N).length := by
    have := hlen N
    simp only [List.length_append]
    omega
  have h1 := hN _ hge
  rw [hp] at h1
  exact (hF (L N) N (hinv N)).2.1 h1

/-- **Angluin, necessity.** If a class over a countable domain is identifiable from texts, every
member has a tell-tale set. For a nonempty member `g` take a locking sequence `σ` and a point `d`
of `g`, and let `T` consist of `σ` and `d`. If some `f` with `T ⊆ f ⊊ g` existed, the text that
lists `σ` and then `f` would be a text for `f`, but the identifier still outputs `g` on it. -/
theorem tellTale_of_txtIdentifiable_zero [Countable X] {C : Set (Set X)}
    (h : TxtIdentifiable 0 C) : TellTale C := by
  obtain ⟨I, hI⟩ := h
  intro g hg
  rcases g.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, Set.finite_empty, Set.Subset.rfl, fun f _ _ hf => hf.2 (Set.empty_subset f) |>.elim⟩
  have hid : ∀ e, IsPresentation g e → ∃ N, ∀ n ≥ N, I (streamPrefix e n) = g :=
    fun e he => hI g hg e (isCorruptedText_zero_iff.2 he)
  obtain ⟨σ, hσ, hlock⟩ := exists_lockingSequence (Set.to_countable g) hne hid
  obtain ⟨d, hd⟩ := hne
  refine ⟨{x | x ∈ σ} ∪ {d}, (List.finite_toSet σ).union (Set.finite_singleton d), ?_, ?_⟩
  · rintro x (hx | rfl)
    exacts [hσ x hx, hd]
  · intro f hf hTf hfg
    have hdf : d ∈ f := hTf (Or.inr rfl)
    obtain ⟨en, hen⟩ := (Set.to_countable f).exists_eq_range ⟨d, hdf⟩
    have hσf : ∀ x ∈ σ, x ∈ f := fun x hx => hTf (Or.inl hx)
    have hw : IsPresentation f (appendStream σ en) := isPresentation_appendStream hσf hen.symm
    obtain ⟨N, hN⟩ := hI f hf _ (isCorruptedText_zero_iff.2 hw)
    have h1 := hN (σ.length + N) (Nat.le_add_left _ _)
    rw [streamPrefix_appendStream] at h1
    have h2 := hlock (streamPrefix en N) fun x hx =>
      hfg.le (seenAt_subset hen.symm N hx)
    exact hfg.ne (h1.symm.trans h2)

/-- **Angluin's tell-tale theorem (Theorem 3.6).** A countable class over a countable domain is
identifiable from texts exactly when every member has a tell-tale set. -/
theorem txtIdentifiable_zero_iff_tellTale [Countable X] {C : Set (Set X)} (hC : C.Countable) :
    TxtIdentifiable 0 C ↔ TellTale C :=
  ⟨tellTale_of_txtIdentifiable_zero, txtIdentifiable_zero_of_tellTale hC⟩

/-- A larger corruption budget is harder: identifying from `k + 1`-corrupted texts gives
identification from `k`-corrupted texts, because a `k`-corrupted text is `k + 1`-corrupted. -/
theorem TxtIdentifiable.mono_budget {C : Set (Set X)} {k : ℕ} (h : TxtIdentifiable (k + 1) C) :
    TxtIdentifiable k C := by
  obtain ⟨I, hI⟩ := h
  refine ⟨I, fun S hS e he => hI S hS e ⟨?_, he.covers⟩⟩
  exact he.wrong_le.trans (by exact_mod_cast Nat.le_succ k)

/-- Sanity check: the class of the evens and the odds is identifiable from texts. Each member
is its own tell-tale set `{0}` or `{1}`, since the two languages are disjoint. -/
theorem tellTale_evens_odds :
    TellTale ({{n : ℕ | Even n}, {n : ℕ | Odd n}} : Set (Set ℕ)) := by
  intro g hg
  rcases hg with rfl | rfl
  · refine ⟨{0}, Set.finite_singleton 0, by simp, ?_⟩
    rintro f (rfl | rfl) hT hlt
    · exact hlt.ne rfl
    · exact absurd (hT rfl) (by simp)
  · refine ⟨{1}, Set.finite_singleton 1, by simp, ?_⟩
    rintro f (rfl | rfl) hT hlt
    · exact absurd (hT rfl) (by simp)
    · exact hlt.ne rfl

/-- A larger corruption budget is harder for texts: `l`-corrupted identification gives
`k`-corrupted identification when `k ≤ l`. -/
theorem TxtIdentifiable.anti {C : Set (Set X)} {k l : ℕ} (hkl : k ≤ l)
    (h : TxtIdentifiable l C) : TxtIdentifiable k C := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ l _ ih => exact ih h.mono_budget

/-- A larger corruption budget is harder for contrastive presentations: `l`-corrupted
identification gives `k`-corrupted identification when `k ≤ l`. -/
theorem CtrIdentifiable.anti {C : Set (Set X)} {k l : ℕ} (hkl : k ≤ l)
    (h : CtrIdentifiable l C) : CtrIdentifiable k C := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun S hS P hP => hI S hS P (hP.mono hkl)⟩

end LeanInterp.LearningInTheLimit
