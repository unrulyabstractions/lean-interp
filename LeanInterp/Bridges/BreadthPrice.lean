import LeanInterp.Bridges.BreadthPriceCap
import LeanInterp.Bridges.ConsistencyHomogenization

/-!
# Does avoiding hallucination ever cost breadth?

Papers: Panigrahi, Wei and Zhang, *Hallucination Rates in Language Generation*, Definition 2.3;
Kleinberg and Mullainathan, *Language Generation in the Limit*; Kleinberg and Wei, *Density
Measures for Language Generation* (arXiv 2504.14370), Theorems 2.5 and 2.6; Kalavasis, Mehrotra
and Velegkas, *Characterizations of Language Generation With Breadth* (arXiv 2412.18530).

**The question.** `ConsistencyCostsBreadth` asks for a collection of languages with three
properties. (i) Some generator has **finite error** (is **consistent**) on every target: on every
enumeration, all its outputs from some step on lie in the target. (ii) Some generator, which may
hallucinate, generates every target with **breadth** `α > 0`: its output set has upper density at
least `α` in the target on every enumeration (Definition 2.3). (iii) No single generator does
both. Such a collection is a **witness at level `α`** (`IsBreadthPriceWitness`; the lower-density
version is `IsLowerBreadthPriceWitness`). We study the order `rank = id` on `ℕ`: strings are
naturals, ordered as usual.

**Results.**

* **Every witness has level at most `1/2`** (`witness_le_half`,
  `lowerWitness_le_half`). No generator has breadth above `1/2`
  (`BreadthPriceCap.lean`), and a collection without infinite members is never a witness.
* **A consistent generator with lower density `1/2` rules out every witness**
  (`not_witness_of_half`). Clause (iii) fails at every level up to `1/2`, and clause (ii) fails
  above it.
* **The candidate is not a witness.** The candidate collection is `ℕ` together with every set
  `A ∪ F`, for `A` the powers of two and `F` finite. The **mirror generator** answers each example
  with the least uncovered string of the example's own class, `A` or its complement
  (`mirror`). It has finite error and lower density `1/2` on every target, for every set `A`
  (`mirror_finiteError`, `mirror_lowerDensity`). So no collection of this shape is a witness, for
  upper or lower density, at any level (`finitePerturbations_not_witness`,
  `candidate_not_witness`). The mirror names one string per example. It needs no bursts of
  several unseen strings after each new example outside `A`.
* **No collection identifiable in the limit is a witness** (`identifiable_not_witness`). Once
  the guess is right, the greedy generator answers inside the target
  (`identifier_finiteError`, `identifier_lowerDensity`).
* **The literature settles most countable cases.** Kleinberg and Wei give, for every countable
  collection of infinite languages and each `c < 1/2`, a generator with finite error and upper
  density at least `c` (Theorem 2.5), and one with finite error and lower density at least
  `1/8` (Theorem 2.6). We state both as `KleinbergWeiUpper` and `KleinbergWeiLower`, unproved
  here. Under the first, a countable upper-density witness has level at least `1/2`
  (`countable_not_witness_of_kleinbergWei`), so exactly `1/2` by `witness_le_half`. Under the
  second, a countable lower-density witness needs a level above `1/8`
  (`countable_not_lowerWitness_of_kleinbergWei`).

**What stays open.** `ConsistencyCostsBreadth` and `ConsistencyCostsLowerBreadth` remain open.
A witness must be non-identifiable and must have level at most `1/2`. A countable one must, by
Kleinberg and Wei, sit at level exactly `1/2` for upper density and in `(1/8, 1/2]` for lower
density. Both gaps reduce to open questions on consistent generation alone: whether upper density
`1/2` itself is reachable, and what the best lower-density constant is. The theorems of
Kleinberg and Wei say nothing about uncountable collections. For those only the level bound and
the identifiability result above apply.

## Main declarations

* `witness_le_half`, `lowerWitness_le_half`: the level bound.
* `not_witness_of_half`: the general refutation.
* `finitePerturbations`, `mirrorRule`, `mirror`: the candidate family and its generator.
* `finitePerturbations_not_witness`, `candidate_not_witness`: the candidate fails.
* `IdentifiableInTheLimit`, `identifier`, `identifiable_not_witness`: identifiable collections.
* `KleinbergWeiUpper`, `KleinbergWeiLower`: the cited theorems, stated.
* `sanity_identifiable_univ_evens`, `sanity_candidate`: the hypotheses hold in non-degenerate cases.
-/

namespace LeanInterp.Bridges.BreadthPrice

open Filter Finset LeanInterp.HallucinationRates LeanInterp.Bridges.ConsistencyHomogenization

/-! ### The level of a witness -/

/-- A language with an enumeration is infinite. -/
theorem infinite_of_isEnumeration {K : Set ℕ} {e : ℕ → ℕ} (he : IsEnumeration K e) :
    K.Infinite :=
  he.range_eq ▸ Set.infinite_range_of_injective he.injective

/-- On a collection with no infinite member, every generator has every breadth, since no target
has an enumeration. -/
theorem lowerDensityAtLeast_of_finite {C : Set (Set ℕ)} (hC : ∀ K ∈ C, K.Finite)
    (G : Generator ℕ) (α : ℝ) : G.LowerDensityAtLeast C id α :=
  fun K hK _ he => absurd (hC K hK) (infinite_of_isEnumeration he)

/-- **Every breadth-price witness has level at most `1/2`.** If the collection has an infinite
member, no generator reaches upper density above `1/2`. If it has none, clause (iii) fails. -/
theorem witness_le_half {C : Set (Set ℕ)} {α : ℝ}
    (h : IsBreadthPriceWitness C id α) : α ≤ 1 / 2 := by
  by_cases hinf : ∃ K ∈ C, K.Infinite
  · obtain ⟨K, hKC, hK⟩ := hinf
    obtain ⟨G, hG⟩ := h.2.1
    exact le_half_of_upperDensityAtLeast G hKC hK hG
  · push Not at hinf
    obtain ⟨G, hG⟩ := h.1
    exact absurd (lowerDensityAtLeast_of_finite hinf G α).upper (h.2.2 G hG)

/-- **Every lower-density witness has level at most `1/2`.** -/
theorem lowerWitness_le_half {C : Set (Set ℕ)} {α : ℝ}
    (h : IsLowerBreadthPriceWitness C id α) : α ≤ 1 / 2 := by
  by_cases hinf : ∃ K ∈ C, K.Infinite
  · obtain ⟨K, hKC, hK⟩ := hinf
    obtain ⟨G, hG⟩ := h.2.1
    exact le_half_of_lowerDensityAtLeast G hKC hK hG
  · push Not at hinf
    obtain ⟨G, hG⟩ := h.1
    exact absurd (lowerDensityAtLeast_of_finite hinf G α) (h.2.2 G hG)

/-- A lower-density level can always be lowered. -/
theorem lowerDensityAtLeast_mono {G : Generator ℕ} {C : Set (Set ℕ)} {α β : ℝ}
    (h : G.LowerDensityAtLeast C id β) (hαβ : α ≤ β) : G.LowerDensityAtLeast C id α :=
  fun K hK e he => hαβ.trans (h K hK e he)

/-- **The general refutation.** If one generator has finite error and lower density `1/2` on a
collection, the collection is no witness, for upper or lower density, at any level. Up to `1/2`
that generator breaks clause (iii). Above `1/2` clause (ii) fails. -/
theorem not_witness_of_half {C : Set (Set ℕ)} {G : Generator ℕ} (hfin : ∀ K ∈ C, G.FiniteError K)
    (hden : G.LowerDensityAtLeast C id (1 / 2)) (α : ℝ) :
    ¬ IsBreadthPriceWitness C id α ∧ ¬ IsLowerBreadthPriceWitness C id α := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact h.2.2 G hfin (lowerDensityAtLeast_mono hden (witness_le_half h)).upper
  · exact h.2.2 G hfin (lowerDensityAtLeast_mono hden (lowerWitness_le_half h))

/-! ### The candidate family: `ℕ` and finite perturbations of a set -/

/-- **The candidate family** for a set `A`: the whole of `ℕ`, together with every set `A ∪ F` for
a finite `F`. For `A` the powers of two this is the candidate named in
`ConsistencyCostsBreadth`. -/
def finitePerturbations (A : Set ℕ) : Set (Set ℕ) :=
  insert Set.univ {K | ∃ F : Set ℕ, F.Finite ∧ K = A ∪ F}

open Classical in
/-- **The mirror rule.** After the example `x`, choose from `x`'s own class: `A` if `x ∈ A`, the
complement of `A` otherwise. Before any example, choose from `A`. -/
noncomputable def mirrorRule (A : Set ℕ) (l : List ℕ) : Set ℕ :=
  match l.getLast? with
  | some x => if x ∈ A then A else Aᶜ
  | none => A

/-- **The mirror generator.** It answers each example with the least uncovered string of the
example's class. On a target `A ∪ F` it errs only right after an example of `F` outside `A`. -/
noncomputable def mirror (A : Set ℕ) : Generator ℕ := greedy (mirrorRule A)

/-- The last example of the history at step `t + 1` is `e t`. -/
theorem getLast?_prefixList (e : ℕ → ℕ) (t : ℕ) : (prefixList e (t + 1)).getLast? = some (e t) := by
  simp [prefixList, List.range_succ]

open Classical in
/-- At step `t + 1` the mirror rule chooses the class of `e t`. -/
theorem mirrorRule_prefixList (A : Set ℕ) (e : ℕ → ℕ) (t : ℕ) :
    mirrorRule A (prefixList e (t + 1)) = if e t ∈ A then A else Aᶜ := by
  rw [mirrorRule, getLast?_prefixList]

/-- If a greedy rule chooses an infinite subset `S` of the target at step `t`, the step is
correct. -/
theorem greedy_correct_of_subset {R : List ℕ → Set ℕ} {K S : Set ℕ} {e : ℕ → ℕ} {t : ℕ}
    (hS : S.Infinite) (hSK : S ⊆ K) (hR : R (prefixList e t) = S) :
    Correct K e (greedy R) t := by
  rw [correct_iff_mem, greedy_outputAt, hR]
  set E := (Ico 1 t).image fun s => (greedy R).outputAt e s
  obtain ⟨x, hxS, hx⟩ := hS.exists_notMem_finset ((prefixList e t).toFinset ∪ E)
  have hxl : x ∉ prefixList e t := fun h => hx (mem_union_left _ (List.mem_toFinset.2 h))
  have hxE : x ∉ E := fun h => hx (mem_union_right _ h)
  exact hSK (pick_spec hxS hxl hxE).1

/-- On the target `A ∪ F` only finitely many examples lie outside `A`. -/
theorem eventually_mem_of_finite {A F : Set ℕ} (hF : F.Finite) {e : ℕ → ℕ}
    (he : IsEnumeration (A ∪ F) e) : ∃ N, ∀ t ≥ N, e t ∈ A := by
  have hfin : {t | e t ∉ A}.Finite := by
    refine (hF.preimage he.injective.injOn).subset fun t ht => ?_
    have hmem : e t ∈ A ∪ F := he.range_eq ▸ ⟨t, rfl⟩
    exact hmem.resolve_left ht
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨B + 1, fun t ht => ?_⟩
  by_contra hnot
  have := hB hnot
  omega

open Classical in
/-- **The mirror generator has finite error on the candidate family.** On `ℕ` every string is
correct. On `A ∪ F` the examples eventually stay in `A`, and then the mirror names strings of
`A`. -/
theorem mirror_finiteError (A : Set ℕ) : ∀ K ∈ finitePerturbations A, (mirror A).FiniteError K := by
  intro K hK e he
  rcases hK with rfl | ⟨F, hF, rfl⟩
  · exact ⟨0, fun t _ => (correct_iff_mem _ _ _ _).2 (Set.mem_univ _)⟩
  · have hA : A.Infinite := by
      have := infinite_of_isEnumeration he
      rcases Set.infinite_union.1 this with h | h
      · exact h
      · exact absurd hF h
    obtain ⟨N, hN⟩ := eventually_mem_of_finite hF he
    refine ⟨N + 1, fun t ht => ?_⟩
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    refine greedy_correct_of_subset hA Set.subset_union_left ?_
    rw [mirrorRule_prefixList]
    exact ite_eq_left_iff.2 fun h => absurd (hN t' (by omega)) h

open Classical in
/-- **The mirror's count on one class.** Let `Q` be the strings of a class `S ⊆ K` among the first
`n` strings of the target. If the mirror chooses `S` right after every example of `S`, then
`|Q| ≤ 2 |Q ∩ O| + 1`. -/
theorem mirror_count {A K S : Set ℕ} (hK : K.Infinite) {e : ℕ → ℕ} (he : IsEnumeration K e)
    (hSK : S ⊆ K) (hS : ∀ t, e t ∈ S → mirrorRule A (prefixList e (t + 1)) = S) {n : ℕ}
    {Q : Finset ℕ} (hQ : ∀ x, x ∈ Q ↔ x ∈ firstStrings K n ∧ x ∈ S) :
    Q.card ≤ 2 * (Q.filter (· ∈ outputSet (mirror A) e)).card + 1 := by
  have hQeq : Q = (firstStrings K n).filter (· ∈ S) := by
    ext x
    rw [hQ, mem_filter]
  have hpieceS : IsInitialPiece Q S := hQeq ▸ isInitialPiece_firstStrings hK hSK n
  have h := card_le_of_responds (mirror A) he Q
    (fun x hx => firstStrings_subset hK n ((hQ x).1 hx).1) 0 fun t _ het hunc => by
      have hpiece : IsInitialPiece Q (mirrorRule A (prefixList e (t + 1))) := by
        rw [hS t ((hQ _).1 het).2]
        exact hpieceS
      exact greedy_responds _ e _ t hpiece hunc
  simpa using h

open Classical in
/-- Splitting the output count by a class and its complement. -/
theorem card_filter_split (P : Finset ℕ) (O A : Set ℕ) :
    ((P.filter (· ∈ A)).filter (· ∈ O)).card +
      ((P.filter fun x => ¬ x ∈ A).filter (· ∈ O)).card = (P.filter (· ∈ O)).card := by
  rw [filter_comm, filter_comm (p := fun x => ¬ x ∈ A)]
  exact card_filter_add_card_filter_not (s := P.filter (· ∈ O)) (fun x => x ∈ A)

open Classical in
/-- **The mirror has lower density `1/2` on the candidate family.** Let `c` count the first `n`
strings of the target that the mirror names. On `ℕ` each class is answered inside itself, so
`n ≤ 2 c + 2`. On `A ∪ F` the class `A` is answered inside itself, so
`n ≤ 2 c + 1 + |F|`. -/
theorem mirror_lowerDensity (A : Set ℕ) :
    (mirror A).LowerDensityAtLeast (finitePerturbations A) id (1 / 2) := by
  intro K hK e he
  have hKinf := infinite_of_isEnumeration he
  have hA : ∀ t, e t ∈ A → mirrorRule A (prefixList e (t + 1)) = A := fun t ht => by
    rw [mirrorRule_prefixList]
    exact ite_eq_left_iff.2 fun h => absurd ht h
  rcases hK with rfl | ⟨F, hF, rfl⟩
  · refine half_le_lowerDensity (c := 2) fun n => ?_
    set P := firstStrings Set.univ n
    have h1 := mirror_count hKinf he (Set.subset_univ A) hA (n := n)
      (Q := P.filter (· ∈ A)) fun x => mem_filter
    have h2 := mirror_count hKinf he (Set.subset_univ Aᶜ) (fun t ht => by
        rw [mirrorRule_prefixList]
        exact ite_eq_right_iff.2 fun h => absurd h ht) (n := n)
      (Q := P.filter fun x => ¬ x ∈ A) fun x => by rw [mem_filter, Set.mem_compl_iff]
    have hsplit := card_filter_add_card_filter_not (s := P) (fun x => x ∈ A)
    rw [card_firstStrings hKinf] at hsplit
    have hO := card_filter_split P (outputSet (mirror A) e) A
    rw [densityCount_eq_card_filter hKinf]
    have : n ≤ 2 * (P.filter (· ∈ outputSet (mirror A) e)).card + 2 := by omega
    exact_mod_cast this
  · refine half_le_lowerDensity (c := 1 + hF.toFinset.card) fun n => ?_
    set P := firstStrings (A ∪ F) n
    have h1 := mirror_count hKinf he Set.subset_union_left hA (n := n)
      (Q := P.filter (· ∈ A)) fun x => mem_filter
    have hsplit := card_filter_add_card_filter_not (s := P) (fun x => x ∈ A)
    rw [card_firstStrings hKinf] at hsplit
    have hrest : (P.filter fun x => ¬ x ∈ A).card ≤ hF.toFinset.card := by
      refine card_le_card fun x hx => ?_
      obtain ⟨hxP, hxA⟩ := mem_filter.1 hx
      exact hF.mem_toFinset.2 ((firstStrings_subset hKinf n hxP).resolve_left hxA)
    have hmono : ((P.filter (· ∈ A)).filter (· ∈ outputSet (mirror A) e)).card ≤
        (P.filter (· ∈ outputSet (mirror A) e)).card :=
      card_le_card fun x hx => by
        obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨(mem_filter.1 hx1).1, hx2⟩
    rw [densityCount_eq_card_filter hKinf]
    have : n ≤ 2 * (P.filter (· ∈ outputSet (mirror A) e)).card + (1 + hF.toFinset.card) := by
      omega
    exact_mod_cast this

/-- **No candidate-shaped collection is a witness**, for upper or lower density, at any level and
for every set `A`. -/
theorem finitePerturbations_not_witness (A : Set ℕ) (α : ℝ) :
    ¬ IsBreadthPriceWitness (finitePerturbations A) id α ∧
      ¬ IsLowerBreadthPriceWitness (finitePerturbations A) id α :=
  not_witness_of_half (mirror_finiteError A) (mirror_lowerDensity A) α

/-- **The candidate of `ConsistencyCostsBreadth` is not a witness.** This is `ℕ` together with every
set `A ∪ F`, with `A` the powers of two and `F` finite. -/
theorem candidate_not_witness (α : ℝ) :
    ¬ IsBreadthPriceWitness (finitePerturbations powersOfTwo) id α ∧
      ¬ IsLowerBreadthPriceWitness (finitePerturbations powersOfTwo) id α :=
  finitePerturbations_not_witness powersOfTwo α

/-! ### Collections identifiable in the limit -/

/-- `C` is **identifiable in the limit from text** (Gold; Angluin): some guessing rule, on every
enumeration of every target in `C`, guesses the target itself from some step on. The rule need
not be computable. -/
def IdentifiableInTheLimit (C : Set (Set ℕ)) : Prop :=
  ∃ guess : List ℕ → Set ℕ, ∀ K ∈ C, ∀ e, IsEnumeration K e →
    ∃ N, ∀ t ≥ N, guess (prefixList e t) = K

/-- **The identifying generator**: greedy on the current guess. -/
noncomputable def identifier (guess : List ℕ → Set ℕ) : Generator ℕ := greedy guess

/-- Once the guess is right, the identifying generator names strings of the target. -/
theorem identifier_finiteError {guess : List ℕ → Set ℕ} {K : Set ℕ}
    (hK : ∀ e, IsEnumeration K e → ∃ N, ∀ t ≥ N, guess (prefixList e t) = K) :
    (identifier guess).FiniteError K := by
  intro e he
  obtain ⟨N, hN⟩ := hK e he
  exact ⟨N, fun t ht => greedy_correct_of_subset (infinite_of_isEnumeration he) le_rfl (hN t ht)⟩

open Classical in
/-- **The identifying generator has lower density `1/2`.** After the guess settles at step `N`,
it answers each example from the first `n` strings of the target with an unnamed string among
them. With `c` the number of those strings it names, `n ≤ 2 c + N + 1`. -/
theorem identifier_lowerDensity {guess : List ℕ → Set ℕ} {K : Set ℕ}
    (hK : ∀ e, IsEnumeration K e → ∃ N, ∀ t ≥ N, guess (prefixList e t) = K)
    {e : ℕ → ℕ} (he : IsEnumeration K e) :
    1 / 2 ≤ lowerDensity id (outputSet (identifier guess) e) K := by
  have hKinf := infinite_of_isEnumeration he
  obtain ⟨N, hN⟩ := hK e he
  refine half_le_lowerDensity (c := N + 1) fun n => ?_
  have hQ : (firstStrings K n).filter (· ∈ K) = firstStrings K n :=
    filter_true_of_mem fun x hx => firstStrings_subset hKinf n hx
  have h := card_le_of_responds (identifier guess) he ((firstStrings K n).filter (· ∈ K))
    (fun x hx => firstStrings_subset hKinf n (mem_filter.1 hx).1) N fun t ht _ hunc => by
      have hpiece : IsInitialPiece ((firstStrings K n).filter (· ∈ K))
          (guess (prefixList e (t + 1))) := by
        rw [hN (t + 1) (by omega)]
        exact isInitialPiece_firstStrings hKinf (le_refl K) n
      exact greedy_responds _ e _ t hpiece hunc
  rw [hQ, card_firstStrings hKinf] at h
  rw [densityCount_eq_card_filter hKinf]
  exact_mod_cast h

/-- **No collection identifiable in the limit is a witness**, for upper or lower density, at any
level. Remark, not formalized: Kalavasis, Mehrotra and Velegkas show that generation with exact
breadth is characterized by Angluin's condition for identification (abstract of arXiv
2412.18530v1). -/
theorem identifiable_not_witness {C : Set (Set ℕ)} (hC : IdentifiableInTheLimit C) (α : ℝ) :
    ¬ IsBreadthPriceWitness C id α ∧ ¬ IsLowerBreadthPriceWitness C id α := by
  obtain ⟨guess, hguess⟩ := hC
  exact not_witness_of_half (fun K hK => identifier_finiteError (hguess K hK))
    (fun K hK e he => identifier_lowerDensity (hguess K hK) he) α

/-! ### The cited theorems of Kleinberg and Wei -/

/-- **Kleinberg and Wei, Theorem 2.5 (cited, not proved here).** For every countable collection
of infinite languages over `ℕ` and every `c < 1/2`, some generator has finite error on every
target and upper density at least `c` (order `rank = id`).

Remark, not formalized: their generator may name a shown string before it settles. Replacing such
outputs by fresh strings changes finitely many outputs on each run and leaves densities unchanged,
so we expect the transcription to `Generator` to be faithful. -/
def KleinbergWeiUpper : Prop :=
  ∀ C : Set (Set ℕ), C.Countable → (∀ K ∈ C, K.Infinite) → ∀ c : ℝ, c < 1 / 2 →
    ∃ G : Generator ℕ, (∀ K ∈ C, G.FiniteError K) ∧ G.UpperDensityAtLeast C id c

/-- **Kleinberg and Wei, Theorem 2.6 (cited, not proved here).** For every countable collection
of infinite languages over `ℕ`, some generator has finite error on every target and lower density
at least `1/8`. -/
def KleinbergWeiLower : Prop :=
  ∀ C : Set (Set ℕ), C.Countable → (∀ K ∈ C, K.Infinite) →
    ∃ G : Generator ℕ, (∀ K ∈ C, G.FiniteError K) ∧ G.LowerDensityAtLeast C id (1 / 8)

open Classical in
/-- If `P` holds on the infinite members of `C` and on every finite set, it holds on all of `C`.
We use it to drop finite members, which have no enumeration. -/
theorem restrict_infinite {C : Set (Set ℕ)} {P : Set ℕ → Prop}
    (h : ∀ K ∈ {K ∈ C | K.Infinite}, P K) (hfin : ∀ K, ¬ K.Infinite → P K) : ∀ K ∈ C, P K :=
  fun K hK => if hinf : K.Infinite then h K ⟨hK, hinf⟩ else hfin K hinf

/-- **Under Kleinberg and Wei's Theorem 2.5, a countable upper-density witness has level at least
`1/2`.** Below `1/2`, their consistent generator breaks clause (iii). With `witness_le_half`, the
level of such a witness is exactly `1/2`. -/
theorem countable_not_witness_of_kleinbergWei (hKW : KleinbergWeiUpper) {C : Set (Set ℕ)}
    (hC : C.Countable) {α : ℝ} (hα : α < 1 / 2) : ¬ IsBreadthPriceWitness C id α := by
  intro h
  obtain ⟨G, hfin, hden⟩ := hKW {K ∈ C | K.Infinite} (hC.mono fun _ hK => hK.1)
    (fun _ hK => hK.2) α hα
  refine h.2.2 G (restrict_infinite hfin fun K hK e he => ?_) ?_
  · exact absurd (infinite_of_isEnumeration he) hK
  · exact restrict_infinite hden fun K hK e he => absurd (infinite_of_isEnumeration he) hK

/-- **Under Kleinberg and Wei's Theorem 2.6, a countable witness needs a level above `1/8`.** The
conclusion covers lower-density witnesses and also upper-density witnesses. -/
theorem countable_not_lowerWitness_of_kleinbergWei (hKW : KleinbergWeiLower) {C : Set (Set ℕ)}
    (hC : C.Countable) {α : ℝ} (hα : α ≤ 1 / 8) :
    ¬ IsLowerBreadthPriceWitness C id α ∧ ¬ IsBreadthPriceWitness C id α := by
  obtain ⟨G, hfin, hden⟩ := hKW {K ∈ C | K.Infinite} (hC.mono fun _ hK => hK.1)
    (fun _ hK => hK.2)
  have hfin' : ∀ K ∈ C, G.FiniteError K :=
    restrict_infinite hfin fun K hK e he => absurd (infinite_of_isEnumeration he) hK
  have hden' : G.LowerDensityAtLeast C id α :=
    lowerDensityAtLeast_mono (restrict_infinite hden fun K hK e he =>
      absurd (infinite_of_isEnumeration he) hK) hα
  exact ⟨fun h => h.2.2 G hfin' hden', fun h => h.2.2 G hfin' hden'.upper⟩

/-! ### Sanity checks -/

/-- The even numbers. -/
def evens : Set ℕ := {x | Even x}

/-- **Sanity check for `identifiable_not_witness`.** The collection `{ℕ, evens}` is identifiable
in the limit: guess `ℕ` once an odd number has been shown, and the evens before. Both members are
infinite and one lies strictly inside the other, so the hypothesis holds in a non-degenerate
case. -/
theorem sanity_identifiable_univ_evens :
    IdentifiableInTheLimit {Set.univ, evens} ∧ evens.Infinite ∧ evens ≠ Set.univ := by
  refine ⟨⟨fun l => if ∃ x ∈ l, ¬ Even x then Set.univ else evens, ?_⟩, ?_, ?_⟩
  · rintro K (rfl | rfl) e he
    · obtain ⟨i, hi⟩ : (1 : ℕ) ∈ Set.range e := he.range_eq ▸ Set.mem_univ 1
      refine ⟨i + 1, fun t ht => ?_⟩
      have hodd : ∃ x ∈ prefixList e t, ¬ Even x :=
        ⟨1, mem_prefixList.2 ⟨i, show i < t by omega, hi⟩, Nat.not_even_one⟩
      exact ite_eq_left_iff.2 fun h => absurd hodd h
    · refine ⟨0, fun t _ => ?_⟩
      refine ite_eq_right_iff.2 fun ⟨x, hx, hodd⟩ => ?_
      obtain ⟨i, -, rfl⟩ := mem_prefixList.1 hx
      exact absurd (he.range_eq ▸ ⟨i, rfl⟩ : e i ∈ evens) hodd
  · exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n)
      (fun a b h => by simpa using h) fun n => (even_two_mul n : Even (2 * n))
  · intro h
    have : (1 : ℕ) ∈ evens := h ▸ Set.mem_univ 1
    exact Nat.not_even_one this

/-- **Sanity check for `candidate_not_witness`.** The candidate family is non-degenerate: it
contains `ℕ`, the infinite set of powers of two, and the powers of two with `3` added. The mirror
generator therefore faces real targets with enumerations. -/
theorem sanity_candidate :
    Set.univ ∈ finitePerturbations powersOfTwo ∧ powersOfTwo ∈ finitePerturbations powersOfTwo ∧
      powersOfTwo ∪ {3} ∈ finitePerturbations powersOfTwo ∧ powersOfTwo.Infinite := by
  refine ⟨Set.mem_insert _ _, Or.inr ⟨∅, Set.finite_empty, by simp⟩,
    Or.inr ⟨{3}, Set.finite_singleton 3, rfl⟩, ?_⟩
  exact Set.infinite_of_injective_forall_mem (f := fun i : ℕ => 2 ^ i)
    (Nat.pow_right_injective le_rfl) fun i => ⟨i, rfl⟩

end LeanInterp.Bridges.BreadthPrice
