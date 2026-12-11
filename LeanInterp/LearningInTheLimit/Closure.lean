import LeanInterp.LearningInTheLimit.Criteria

/-!
# Edge-induced closure and the contrastive closure dimension

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Section 6.1 (Definitions 6.1 to 6.3, Theorem 6.4,
Remark 6.5).

**Plain intuition.** After seeing some pairs `E`, the learner keeps the hypotheses that every pair
of `E` crosses. This is the **version space**. The **closure** is what all of them agree on: the
intersection of their supports. Every point of the closure is a certified positive of the target.
A finite set `E` of pairs is **hollow** if the closure holds nothing new, that is, it lies inside
the points already shown. The **contrastive closure dimension** is the size of the largest hollow
set. It measures how long an adversary can keep the learner without a certified new positive.
We then prove that the class is **uniformly generatable**, with one bound on the number of
distinct pairs that works for every target, exactly when this dimension is finite.

## Main declarations

* `versionSpace C E`, `edgeClosure C E`: Definition 6.1.
* `CtrGenerator.UniformWith G C d`: Definition 6.2 (uniform generation with `d` distinct pairs).
* `Hollow C E`, `closureDim C`: Definition 6.3.
* `closureDim_lt_top_iff`, `closureGenerator_uniformWith`, `uniformWith_iff`: Theorem 6.4.
* `closureDim_disjointPair` (in `Examples.lean`): Remark 6.5, the disjoint pair has infinite
  dimension.
-/

namespace LeanInterp.LearningInTheLimit

variable {X : Type*}

/-- The set of distinct pairs that occur in a finite list. -/
def listPairs (l : List (Sym2 X)) : Set (Sym2 X) := {p | p ∈ l}

/-- The points that occur in some pair of a finite list. -/
def listPoints (l : List (Sym2 X)) : Set X := {x | ∃ p ∈ l, x ∈ p}

/-- The seen points of a stream are the points of its prefix. -/
theorem seenPoints_eq_listPoints (P : ℕ → Sym2 X) (n : ℕ) :
    seenPoints P n = listPoints (streamPrefix P n) := by
  ext x
  simp only [seenPoints, listPoints, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, hx⟩
    exact ⟨P t, (mem_seenAt_iff P n _).2 ⟨t, ht, rfl⟩, hx⟩
  · rintro ⟨p, hp, hx⟩
    obtain ⟨t, ht, rfl⟩ := (mem_seenAt_iff P n p).1 hp
    exact ⟨t, ht, hx⟩

/-- The distinct pairs of a prefix are the pairs `P t` with `t < n`. -/
theorem mem_listPairs_streamPrefix (P : ℕ → Sym2 X) (n : ℕ) (p : Sym2 X) :
    p ∈ listPairs (streamPrefix P n) ↔ ∃ t < n, P t = p :=
  mem_seenAt_iff P n p

/-- The set of distinct pairs of a finite list is finite. -/
theorem listPairs_finite (l : List (Sym2 X)) : (listPairs l).Finite :=
  l.finite_toSet

/-- The points of a finite list of pairs form a finite set. -/
theorem listPoints_finite (l : List (Sym2 X)) : (listPoints l).Finite := by
  have : listPoints l = ⋃ p ∈ listPairs l, {x | x ∈ p} := by
    ext x
    simp [listPoints, listPairs]
  rw [this]
  exact (listPairs_finite l).biUnion fun p _ => by
    induction p using Sym2.ind with
    | _ a b => exact (Set.toFinite {a, b}).subset fun x hx => by simpa using hx

/-! ### Definition 6.1: version space and closure -/

/-- The **version space** of the pairs `E`: the members of `C` that every pair of `E` crosses
(Definition 6.1, `ℋ_Δ(E)`). -/
def versionSpace (C : Set (Set X)) (E : Set (Sym2 X)) : Set (Set X) :=
  {g | g ∈ C ∧ ∀ p ∈ E, Crosses g p}

open Classical in
/-- The **contrastive closure** `⟨E⟩_Δ`: the intersection of the supports in the version space
(Definition 6.1). We use `∅` where the paper writes `⊥`, for an empty version space. -/
noncomputable def edgeClosure (C : Set (Set X)) (E : Set (Sym2 X)) : Set X :=
  if (versionSpace C E).Nonempty then ⋂₀ versionSpace C E else ∅

/-- The version space shrinks when more pairs are seen. -/
theorem versionSpace_anti (C : Set (Set X)) {E E' : Set (Sym2 X)} (h : E ⊆ E') :
    versionSpace C E' ⊆ versionSpace C E :=
  fun _ hg => ⟨hg.1, fun p hp => hg.2 p (h hp)⟩

/-- If the version space is nonempty, the closure is the intersection of its supports. -/
theorem edgeClosure_eq {C : Set (Set X)} {E : Set (Sym2 X)} (h : (versionSpace C E).Nonempty) :
    edgeClosure C E = ⋂₀ versionSpace C E := by
  simp [edgeClosure, h]

/-- A point of the closure lies in every consistent hypothesis, in particular in the target. -/
theorem edgeClosure_subset {C : Set (Set X)} {E : Set (Sym2 X)} {S : Set X}
    (hS : S ∈ versionSpace C E) : edgeClosure C E ⊆ S := by
  rw [edgeClosure_eq ⟨S, hS⟩]
  exact Set.sInter_subset_of_mem hS

/-- The closure grows when more pairs are seen, as long as the version space stays nonempty. -/
theorem edgeClosure_mono {C : Set (Set X)} {E E' : Set (Sym2 X)} (h : E ⊆ E')
    (hne : (versionSpace C E').Nonempty) : edgeClosure C E ⊆ edgeClosure C E' := by
  rw [edgeClosure_eq hne, edgeClosure_eq (hne.mono (versionSpace_anti C h))]
  exact Set.sInter_subset_sInter (versionSpace_anti C h)

/-! ### Definition 6.2: uniform generation -/

/-- `G` is a **uniform contrastive generator with sample complexity `d`** (Definition 6.2): for
every target `S ∈ C`, every stream of pairs that all cross `S`, and every round `n` at which at
least `d` distinct pairs have appeared, the output is a positive of `S` not yet seen. -/
def CtrGenerator.UniformWith (G : CtrGenerator X) (C : Set (Set X)) (d : ℕ) : Prop :=
  ∀ S ∈ C, ∀ P : ℕ → Sym2 X, (∀ t, Crosses S (P t)) → ∀ n : ℕ,
    (d : ℕ∞) ≤ (listPairs (streamPrefix P n)).encard →
      G (streamPrefix P n) ∈ S \ seenPoints P n

/-- A class is **uniformly contrastively generatable** if some generator and some `d` satisfy
`UniformWith`. -/
def UniformlyCtrGeneratable (C : Set (Set X)) : Prop :=
  ∃ (G : CtrGenerator X) (d : ℕ), G.UniformWith C d

/-! ### Definition 6.3: hollow sets and the dimension -/

/-- A finite set `E` of pairs is **hollow** for `C` (Definition 6.3) if the version space is
nonempty and the closure lies inside the points already shown by `E`. -/
def Hollow (C : Set (Set X)) (E : Finset (Sym2 X)) : Prop :=
  (versionSpace C (E : Set (Sym2 X))).Nonempty ∧
    edgeClosure C (E : Set (Sym2 X)) ⊆ pointsOf (E : Set (Sym2 X))

/-- The **contrastive closure dimension** `C_Δ(ℋ)` (Definition 6.3): the supremum of the sizes of
hollow sets, and `0` if there is none. -/
noncomputable def closureDim (C : Set (Set X)) : ℕ∞ :=
  ⨆ E : {E : Finset (Sym2 X) // Hollow C E}, (E.val.card : ℕ∞)

/-- A hollow set is no larger than the dimension. -/
theorem card_le_closureDim {C : Set (Set X)} {E : Finset (Sym2 X)} (h : Hollow C E) :
    (E.card : ℕ∞) ≤ closureDim C :=
  le_iSup (fun E : {E : Finset (Sym2 X) // Hollow C E} => (E.val.card : ℕ∞)) ⟨E, h⟩

/-- The dimension is at most `d` exactly when every hollow set has at most `d` pairs. -/
theorem closureDim_le_iff {C : Set (Set X)} {d : ℕ} :
    closureDim C ≤ d ↔ ∀ E : Finset (Sym2 X), Hollow C E → E.card ≤ d := by
  unfold closureDim
  rw [iSup_le_iff]
  constructor
  · intro h E hE
    exact_mod_cast h ⟨E, hE⟩
  · intro h E
    exact_mod_cast h E.val E.property

/-! ### Theorem 6.4 -/

open Classical in
/-- The generator of the sufficiency proof of Theorem 6.4: output a point of the closure of the
distinct pairs seen that has not been seen, if there is one. -/
noncomputable def closureGenerator [Nonempty X] (C : Set (Set X)) : CtrGenerator X :=
  fun l =>
    if h : ∃ x, x ∈ edgeClosure C (listPairs l) \ listPoints l then Classical.choose h
    else Classical.arbitrary X

/-- **Theorem 6.4, sufficiency.** If every hollow set has at most `d` pairs, the closure generator
is a uniform contrastive generator with sample complexity `d + 1`. -/
theorem closureGenerator_uniformWith [Nonempty X] {C : Set (Set X)} {d : ℕ}
    (hd : closureDim C ≤ d) : (closureGenerator C).UniformWith C (d + 1) := by
  classical
  intro S hS P hP n hn
  set l := streamPrefix P n with hl
  have hSV : S ∈ versionSpace C (listPairs l) := by
    refine ⟨hS, fun p hp => ?_⟩
    obtain ⟨t, -, rfl⟩ := (mem_listPairs_streamPrefix P n p).1 hp
    exact hP t
  have hnot : ¬ Hollow C l.toFinset := by
    intro hh
    have hcard : (l.toFinset.card : ℕ∞) = (listPairs l).encard := by
      have : ((l.toFinset : Finset (Sym2 X)) : Set (Sym2 X)) = listPairs l := by
        ext p; simp [listPairs]
      rw [← this, Set.encard_coe_eq_coe_finsetCard]
    have h1 := closureDim_le_iff.1 hd _ hh
    have : ((d + 1 : ℕ) : ℕ∞) ≤ (l.toFinset.card : ℕ∞) := hcard ▸ hn
    have : d + 1 ≤ l.toFinset.card := by exact_mod_cast this
    omega
  have hex : ∃ x, x ∈ edgeClosure C (listPairs l) \ listPoints l := by
    by_contra hne
    apply hnot
    have hco : ((l.toFinset : Finset (Sym2 X)) : Set (Sym2 X)) = listPairs l := by
      ext p; simp [listPairs]
    rw [Hollow, hco]
    refine ⟨⟨S, hSV⟩, fun x hx => ?_⟩
    by_contra hx'
    exact hne ⟨x, hx, fun hm => hx' hm⟩
  have hch := Classical.choose_spec hex
  have hgen : closureGenerator C l = Classical.choose hex := by
    simp only [closureGenerator, hex, ↓reduceDIte]
  rw [hgen]
  refine ⟨edgeClosure_subset hSV hch.1, ?_⟩
  rw [seenPoints_eq_listPoints]
  exact hch.2

/-- **Theorem 6.4, necessity.** If `G` is uniform with sample complexity `d'`, every nonempty
hollow set has fewer than `d'` pairs. -/
theorem card_lt_of_uniformWith {C : Set (Set X)} {G : CtrGenerator X} {d' : ℕ}
    (hG : G.UniformWith C d') {E : Finset (Sym2 X)} (hE : Hollow C E) (hne : E.Nonempty) :
    E.card < d' := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hVS, hcl⟩ := hE
  obtain ⟨p0, hp0⟩ := hne
  let l : List (Sym2 X) := E.toList
  let x : X := G l
  have hlE : ∀ p ∈ l, p ∈ E := fun p hp => Finset.mem_toList.1 hp
  -- the target `g`, chosen according to where the output `x` falls
  obtain ⟨g, hg, hxg⟩ : ∃ g ∈ versionSpace C (E : Set (Sym2 X)),
      x ∈ pointsOf (E : Set (Sym2 X)) ∨ x ∉ g := by
    by_cases hx : x ∈ pointsOf (E : Set (Sym2 X))
    · obtain ⟨g, hg⟩ := hVS
      exact ⟨g, hg, Or.inl hx⟩
    · have hxc : x ∉ edgeClosure C (E : Set (Sym2 X)) := fun h => hx (hcl h)
      rw [edgeClosure_eq hVS] at hxc
      simp only [Set.mem_sInter, not_forall] at hxc
      obtain ⟨g, hg, hxg⟩ := hxc
      exact ⟨g, hg, Or.inr hxg⟩
  let P : ℕ → Sym2 X := fun t => l.getD t p0
  have hPE : ∀ t, P t ∈ E := by
    intro t
    by_cases ht : t < l.length
    · simp only [P, List.getD_eq_getElem _ _ ht]
      exact hlE _ (List.getElem_mem ht)
    · simp only [P, List.getD_eq_default _ _ (not_lt.1 ht)]
      exact hp0
  have hPre : streamPrefix P l.length = l := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [streamPrefix, P]
  have hcross : ∀ t, Crosses g (P t) := fun t => hg.2 _ (hPE t)
  have hpairs : listPairs (streamPrefix P l.length) = (E : Set (Sym2 X)) := by
    rw [hPre]; ext p
    simp only [listPairs, Set.mem_ofPred_eq, Finset.mem_coe, l]
    exact Finset.mem_toList
  have hcard : (d' : ℕ∞) ≤ (listPairs (streamPrefix P l.length)).encard := by
    rw [hpairs, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hlt
  have key := hG g hg.1 P hcross l.length hcard
  rw [hPre] at key
  rw [seenPoints_eq_listPoints, hPre] at key
  have hpts : listPoints l = pointsOf (E : Set (Sym2 X)) := by
    ext y
    simp only [listPoints, pointsOf, Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨p, hp, hy⟩; exact ⟨p, hlE p hp, hy⟩
    · rintro ⟨p, hp, hy⟩; exact ⟨p, Finset.mem_toList.2 hp, hy⟩
  rw [hpts] at key
  rcases hxg with h | h
  · exact key.2 h
  · exact h key.1

/-- **Theorem 6.4 (uniform contrastive generation).** A class is uniformly contrastively
generatable if and only if its contrastive closure dimension is finite. -/
theorem closureDim_lt_top_iff [Nonempty X] {C : Set (Set X)} :
    closureDim C < ⊤ ↔ UniformlyCtrGeneratable C := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 h.ne
    exact ⟨closureGenerator C, d + 1, closureGenerator_uniformWith (d := d) hd.ge⟩
  · rintro ⟨G, d, hG⟩
    refine lt_of_le_of_lt ((closureDim_le_iff (d := d)).2 fun E hE => ?_) (ENat.natCast_lt_top d)
    rcases E.eq_empty_or_nonempty with rfl | hne
    · simp
    · exact (card_lt_of_uniformWith hG hE hne).le

/-- **Theorem 6.4, optimal sample complexity.** If `1 ≤ C_Δ(ℋ) = d < ∞`, a generator with sample
complexity `d'` exists exactly when `d + 1 ≤ d'`. If `C_Δ(ℋ) = 0`, sample complexity `1`
suffices (`closureGenerator_uniformWith` with `d = 0`). -/
theorem uniformWith_iff [Nonempty X] {C : Set (Set X)} {d : ℕ} (hd : closureDim C = d)
    (hd1 : 1 ≤ d) (d' : ℕ) : (∃ G : CtrGenerator X, G.UniformWith C d') ↔ d + 1 ≤ d' := by
  constructor
  · rintro ⟨G, hG⟩
    have hle := closureDim_le_iff.1 hd.le
    -- some hollow set has exactly `d` pairs, attained since the supremum is a finite maximum
    have hmax : ∃ E : Finset (Sym2 X), Hollow C E ∧ E.card = d := by
      by_contra hno
      push Not at hno
      have : closureDim C ≤ (d - 1 : ℕ) := by
        rw [closureDim_le_iff]
        intro E hE
        have := hle E hE
        have := hno E hE
        omega
      rw [hd] at this
      have : d ≤ d - 1 := by exact_mod_cast this
      omega
    obtain ⟨E, hE, hcard⟩ := hmax
    have hne : E.Nonempty := Finset.card_pos.1 (by omega)
    have := card_lt_of_uniformWith hG hE hne
    omega
  · intro h
    obtain ⟨G, hG⟩ : ∃ G : CtrGenerator X, G.UniformWith C (d + 1) :=
      ⟨_, closureGenerator_uniformWith hd.le⟩
    refine ⟨G, fun S hS P hP n hn => hG S hS P hP n ?_⟩
    exact le_trans (by exact_mod_cast h) hn

end LeanInterp.LearningInTheLimit
