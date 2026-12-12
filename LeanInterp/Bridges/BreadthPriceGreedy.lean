import LeanInterp.HallucinationRates.BreadthDefs
import LeanInterp.HallucinationRates.BreadthAdversary

/-!
# Greedy generators and the half-coverage count

Papers: Panigrahi, Wei and Zhang, *Hallucination Rates in Language Generation*, Definition 2.3
(breadth); Kleinberg and Wei, *Density Measures for Language Generation* (arXiv 2504.14370),
Section 2.3.

**Vocabulary.** Strings are naturals, ordered as usual (the order `rank = id` of Definition
2.3). The **target** is the language the adversary enumerates. The example `e t` is shown at
**index** `t`, and the generator answers it at **step** `t + 1`. An **initial piece** of a set
`S` is a finite part of `S` that contains every string of `S` below any of its strings.

**The idea.** The adversary shows one string per step and the generator names one string per
step. A generator that answers each shown string with a fresh string from the same initial piece
of the target therefore names about half of that piece. This file proves the count behind that
sentence and builds the generators that use it.

**Greedy generators.** Fix a rule `S` that maps a history of examples to a set of strings. The
**greedy generator** for `S` names the least string of `S l` that is neither an example nor one of
its own earlier outputs (`greedy`). It recomputes its earlier outputs from the prefixes of the
history, so its output depends only on the history, as Definition 2.1 requires.

**The count.** Let `Q` be a finite set of strings of the target. Suppose that from index `t₀` on,
whenever the adversary shows a string of `Q` while some string of `Q` is still uncovered, the
generator answers with an uncovered string of `Q`. Then
`|Q| ≤ 2 |Q ∩ O| + t₀ + 1`, where `O` is the output set (`card_le_of_responds`). A greedy
generator answers this way whenever `Q` is an initial piece of its current set `S l`
(`greedy_responds`).

**From counts to density.** The first `n` strings of an infinite `K ⊆ ℕ` form the finite set
`firstStrings K n`. The size of its intersection with `O` is the count of Definition 2.3
(`densityCount_eq_card_filter`). A bound `n ≤ 2 count + c` with a constant `c` gives lower
density at least `1/2` (`half_le_lowerDensity`).

## Main declarations

* `firstStrings`, `densityCount_eq_card_filter`, `mem_firstStrings_of_le`: the first `n` strings.
* `IsInitialPiece`: a finite set that is an initial segment of a set of naturals.
* `pick`, `greedyOut`, `greedy`, `greedy_outputAt`: the greedy generator.
* `covered`: the strings shown before step `t` together with the outputs at steps `1, …, t - 1`.
* `card_le_of_responds`: the half-coverage count.
* `greedy_responds`: greedy generators answer inside an initial piece.
* `half_le_lowerDensity`: the count gives lower density `1/2`.
-/

namespace LeanInterp.Bridges.BreadthPrice

open Filter Finset LeanInterp.HallucinationRates

/-! ### The first strings of a language -/

/-- The first `n` strings of `K` in the usual order of the naturals: the strings
`ℓ₁ < ℓ₂ < ⋯ < ℓₙ` of Definition 2.3, for the order `rank = id`. -/
noncomputable def firstStrings (K : Set ℕ) (n : ℕ) : Finset ℕ :=
  (range n).image (Nat.nth (· ∈ K))

/-- The first `n` strings of an infinite language are `n` distinct strings. -/
theorem card_firstStrings {K : Set ℕ} (hK : K.Infinite) (n : ℕ) :
    (firstStrings K n).card = n := by
  rw [firstStrings]
  exact (card_image_of_injective _ (Nat.nth_injective (p := (· ∈ K)) hK)).trans (card_range n)

/-- The first `n` strings of an infinite language lie in the language. -/
theorem firstStrings_subset {K : Set ℕ} (hK : K.Infinite) (n : ℕ) :
    ↑(firstStrings K n) ⊆ K := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  exact Nat.nth_mem_of_infinite (p := (· ∈ K)) hK i

open Classical in
/-- **The first strings form an initial segment.** A string of `K` below one of the first `n`
strings of `K` is itself among them. -/
theorem mem_firstStrings_of_le {K : Set ℕ} (hK : K.Infinite) {n y q : ℕ} (hy : y ∈ K)
    (hq : q ∈ firstStrings K n) (hyq : y ≤ q) : y ∈ firstStrings K n := by
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hq
  have hcount : Nat.nth (· ∈ K) (Nat.count (· ∈ K) y) = y := Nat.nth_count hy
  have hlt : Nat.count (· ∈ K) y < n := by
    by_contra hge
    have hilt : i < Nat.count (· ∈ K) y := by
      have := mem_range.1 hi
      omega
    have := (Nat.nth_lt_nth (p := (· ∈ K)) hK).2 hilt
    omega
  exact mem_image.2 ⟨_, mem_range.2 hlt, hcount⟩

open Classical in
/-- **The count of Definition 2.3 as a finite set.** For the order `rank = id`, the number of the
first `n` strings of `K` that lie in `O` is the size of `firstStrings K n ∩ O`. -/
theorem densityCount_eq_card_filter {K : Set ℕ} (hK : K.Infinite) (O : Set ℕ) (n : ℕ) :
    densityCount id O K n = ((firstStrings K n).filter (· ∈ O)).card := by
  classical
  unfold densityCount firstStrings
  simp only [Set.image_id]
  rw [filter_image, card_image_of_injective _ (Nat.nth_injective (p := (· ∈ K)) hK)]

/-! ### Initial pieces -/

/-- `Q` is an **initial piece** of `S`: every string of `Q` lies in `S`, and every string of `S`
below a string of `Q` lies in `Q`. Then the least uncovered string of `S` lies in `Q` as long as
some string of `Q` is uncovered. -/
def IsInitialPiece (Q : Finset ℕ) (S : Set ℕ) : Prop :=
  ↑Q ⊆ S ∧ ∀ y ∈ S, ∀ q ∈ Q, y ≤ q → y ∈ Q

open Classical in
/-- The strings of `S` among the first `n` strings of `K` form an initial piece of `S`, when
`S ⊆ K`. -/
theorem isInitialPiece_firstStrings {K S : Set ℕ} (hK : K.Infinite) (hS : S ⊆ K) (n : ℕ) :
    IsInitialPiece ((firstStrings K n).filter (· ∈ S)) S := by
  classical
  refine ⟨fun x hx => (mem_filter.1 hx).2, fun y hy q hq hyq => ?_⟩
  exact mem_filter.2 ⟨mem_firstStrings_of_le hK (hS hy) (mem_filter.1 hq).1 hyq, hy⟩

/-! ### The greedy generator -/

open Classical in
/-- **The greedy choice.** The least string of `S` that is neither in the history `l` nor in the
set `E` of excluded strings. If there is none, a string larger than every example. -/
noncomputable def pick (S : Set ℕ) (l : List ℕ) (E : Finset ℕ) : ℕ :=
  if h : ∃ x, x ∈ S ∧ x ∉ l ∧ x ∉ E then Nat.find h else l.sum + 1

/-- The greedy choice is never an example. -/
theorem pick_notMem (S : Set ℕ) (l : List ℕ) (E : Finset ℕ) : pick S l E ∉ l := by
  classical
  unfold pick
  split_ifs with h
  · exact (Nat.find_spec h).2.1
  · intro hmem
    have := le_sum_of_mem' hmem
    omega

/-- **The greedy choice is the least uncovered string of `S`.** If some string `q` of `S` is
neither an example nor excluded, the choice lies in `S`, is not excluded, and is at most `q`. -/
theorem pick_spec {S : Set ℕ} {l : List ℕ} {E : Finset ℕ} {q : ℕ} (hq : q ∈ S) (hl : q ∉ l)
    (hE : q ∉ E) : pick S l E ∈ S ∧ pick S l E ∉ E ∧ pick S l E ≤ q := by
  classical
  have h : ∃ x, x ∈ S ∧ x ∉ l ∧ x ∉ E := ⟨q, hq, hl, hE⟩
  unfold pick
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.2, Nat.find_min' h ⟨hq, hl, hE⟩⟩

/-- **The greedy output.** On the history `l` it picks from `S l`, excluding the examples and its
own outputs on the prefixes of `l` of lengths `1, …, |l| - 1`. In a run at step `t = |l|`, these
are its outputs at the earlier steps `1, …, t - 1`. -/
noncomputable def greedyOut (S : List ℕ → Set ℕ) (l : List ℕ) : ℕ :=
  pick (S l) l ((Ico 1 l.length).attach.image fun s => greedyOut S (l.take s.val))
termination_by l.length
decreasing_by
  have hs := (mem_Ico.1 s.property).2
  simp only [List.length_take]
  omega

/-- **The greedy generator** for the rule `S` (a generator in the sense of Definition 2.1). -/
noncomputable def greedy (S : List ℕ → Set ℕ) : Generator ℕ where
  out := greedyOut S
  out_notMem l := by
    rw [greedyOut]
    exact pick_notMem _ _ _

/-- The prefix of length `s` of the history at step `t` is the history at step `s`. -/
theorem prefixList_take (e : ℕ → ℕ) {s t : ℕ} (hst : s ≤ t) :
    (prefixList e t).take s = prefixList e s := by
  simp only [prefixList, ← List.map_take, List.take_range, Nat.min_eq_left hst]

/-- The history at step `t` has length `t`. -/
theorem length_prefixList (e : ℕ → ℕ) (t : ℕ) : (prefixList e t).length = t := by
  simp [prefixList]

/-- **The greedy generator along a run.** At step `t` it picks from `S` of the history, excluding
the examples and its outputs at steps `1, …, t - 1`. -/
theorem greedy_outputAt (S : List ℕ → Set ℕ) (e : ℕ → ℕ) (t : ℕ) :
    (greedy S).outputAt e t = pick (S (prefixList e t)) (prefixList e t)
      ((Ico 1 t).image fun s => (greedy S).outputAt e s) := by
  classical
  change greedyOut S (prefixList e t) = _
  rw [greedyOut, length_prefixList]
  congr 1
  ext x
  simp only [mem_image, mem_attach, true_and, Subtype.exists, mem_Ico]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, by rw [prefixList_take e (by omega)]; rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, by rw [prefixList_take e (by omega)]; rfl⟩

/-! ### The half-coverage count -/

/-- The strings **covered before step `t`** of a run: the examples shown before step `t` and the
generator's outputs at steps `1, …, t - 1`. -/
noncomputable def covered (G : Generator ℕ) (e : ℕ → ℕ) (t : ℕ) : Finset ℕ :=
  (range t).image e ∪ (Ico 1 t).image (G.outputAt e)

/-- The covered set grows with time. -/
theorem covered_mono (G : Generator ℕ) (e : ℕ → ℕ) {s t : ℕ} (hst : s ≤ t) :
    covered G e s ⊆ covered G e t := by
  unfold covered
  refine union_subset_union (image_subset_image ?_) (image_subset_image ?_)
  · exact range_subset_range.2 hst
  · exact Ico_subset_Ico_right hst

/-- Every finite set of strings of the target is shown by some step. -/
theorem exists_shown_by {K : Set ℕ} {e : ℕ → ℕ} (he : IsEnumeration K e) (Q : Finset ℕ)
    (hQ : ↑Q ⊆ K) : ∃ T, ∀ q ∈ Q, ∃ i < T, e i = q := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact ⟨0, fun q hq => absurd hq (notMem_empty q)⟩
  | insert a Q _ ih =>
    obtain ⟨T, hT⟩ := ih fun x hx => hQ (mem_insert_of_mem hx)
    have ha : a ∈ Set.range e := he.range_eq ▸ hQ (mem_insert_self a Q)
    obtain ⟨j, rfl⟩ := ha
    refine ⟨max T (j + 1), fun q hq => ?_⟩
    rcases mem_insert.1 hq with rfl | hq
    · exact ⟨j, by omega, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := hT q hq
      exact ⟨i, by omega, rfl⟩

/-- A string shown at index `i < t` is covered before step `t`. -/
theorem mem_covered_of_shown (G : Generator ℕ) (e : ℕ → ℕ) {i t : ℕ} (hi : i < t) :
    e i ∈ covered G e t :=
  mem_union_left _ (mem_image.2 ⟨i, mem_range.2 hi, rfl⟩)

/-- An output at step `s` with `1 ≤ s < t` is covered before step `t`. -/
theorem mem_covered_of_output (G : Generator ℕ) (e : ℕ → ℕ) {s t : ℕ} (h1 : 1 ≤ s)
    (hs : s < t) : G.outputAt e s ∈ covered G e t :=
  mem_union_right _ (mem_image.2 ⟨s, mem_Ico.2 ⟨h1, hs⟩, rfl⟩)

/-- **Distinct answering steps give distinct outputs.** Two answering steps whose outputs were
uncovered when named give different strings. -/
theorem outputAt_injOn_uncovered (G : Generator ℕ) (e : ℕ → ℕ) (R : Finset ℕ)
    (hR : ∀ t ∈ R, G.outputAt e (t + 1) ∉ covered G e (t + 1)) :
    Set.InjOn (fun t => G.outputAt e (t + 1)) R := by
  have key : ∀ a ∈ R, ∀ b ∈ R, a < b → G.outputAt e (a + 1) ≠ G.outputAt e (b + 1) := by
    intro a _ b hb hab heq
    exact hR b hb (heq ▸ mem_covered_of_output G e (by omega) (by omega))
  intro a ha b hb hab
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hab (key a ha b hb h)
  · exact h
  · exact absurd hab.symm (key b hb a ha h)

open Classical in
/-- **The half-coverage count.** Let `Q` be a finite set of strings of the target `K`. Suppose
that from index `t₀` on, whenever the example `e t` lies in `Q` and some string of `Q` is still
uncovered, the output at the next step is an uncovered string of `Q`. Then
`|Q| ≤ 2 |Q ∩ O| + t₀ + 1`, where `O` is the output set.

Proof idea: let `T` be the first step at which `Q` is covered. The strings of `Q` shown before `T`
are at most the answering steps plus `t₀ + 1`. Each answering step adds a new string of `Q ∩ O`.
The rest of `Q` was covered by outputs, which also lie in `Q ∩ O`. -/
theorem card_le_of_responds (G : Generator ℕ) {K : Set ℕ} {e : ℕ → ℕ} (he : IsEnumeration K e)
    (Q : Finset ℕ) (hQ : ↑Q ⊆ K) (t₀ : ℕ)
    (hresp : ∀ t, t₀ ≤ t → e t ∈ Q → (∃ q ∈ Q, q ∉ covered G e (t + 1)) →
      G.outputAt e (t + 1) ∈ Q ∧ G.outputAt e (t + 1) ∉ covered G e (t + 1)) :
    Q.card ≤ 2 * (Q.filter (· ∈ outputSet G e)).card + t₀ + 1 := by
  classical
  have hex : ∃ T, ∀ q ∈ Q, q ∈ covered G e T := by
    obtain ⟨T, hT⟩ := exists_shown_by he Q hQ
    refine ⟨T, fun q hq => ?_⟩
    obtain ⟨i, hi, rfl⟩ := hT q hq
    exact mem_covered_of_shown G e hi
  set T := Nat.find hex with hTdef
  have hcovT : ∀ q ∈ Q, q ∈ covered G e T := Nat.find_spec hex
  have hunc : ∀ t < T, ∃ q ∈ Q, q ∉ covered G e t := by
    intro t ht
    have := Nat.find_min hex ht
    push Not at this
    exact this
  -- the indices before `T` at which a string of `Q` is shown
  set R := (range T).filter (fun t => e t ∈ Q) with hR
  -- the answering indices: late enough, and before the last one
  set R' := (range (T - 1)).filter (fun t => e t ∈ Q ∧ t₀ ≤ t) with hR'
  set OQ := Q.filter (· ∈ outputSet G e) with hOQ
  have hR'resp : ∀ t ∈ R', G.outputAt e (t + 1) ∈ Q ∧
      G.outputAt e (t + 1) ∉ covered G e (t + 1) := by
    intro t ht
    obtain ⟨htT, hQt, ht₀⟩ := mem_filter.1 ht
    exact hresp t ht₀ hQt (hunc (t + 1) (by have := mem_range.1 htT; omega))
  -- answering steps inject into `Q ∩ O`
  have hR'card : R'.card ≤ OQ.card := by
    refine card_le_card_of_injOn (fun t => G.outputAt e (t + 1)) ?_
      (outputAt_injOn_uncovered G e R' fun t ht => (hR'resp t ht).2)
    intro t ht
    exact mem_filter.2 ⟨(hR'resp t ht).1, t + 1, by omega, rfl⟩
  -- the shown indices are the answering ones, the early ones, and the last one
  have hRsub : R ⊆ R' ∪ range t₀ ∪ {T - 1} := by
    intro t ht
    obtain ⟨htT, hQt⟩ := mem_filter.1 ht
    have htT' := mem_range.1 htT
    by_cases h₀ : t₀ ≤ t
    · by_cases hlast : t = T - 1
      · exact mem_union_right _ (mem_singleton.2 hlast)
      · exact mem_union_left _ (mem_union_left _
          (mem_filter.2 ⟨mem_range.2 (by omega), hQt, h₀⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_range.2 (by omega)))
  have hRcard : R.card ≤ R'.card + t₀ + 1 := by
    refine (card_le_card hRsub).trans ?_
    refine (card_union_le _ _).trans ?_
    have := card_union_le R' (range t₀)
    simp only [card_range, card_singleton] at this ⊢
    omega
  -- `Q` is covered at `T` by shown strings and outputs
  have hQsub : Q ⊆ R.image e ∪ OQ := by
    intro q hq
    have hc := hcovT q hq
    rcases mem_union.1 hc with hs | ho
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hs
      exact mem_union_left _ (mem_image.2 ⟨i, mem_filter.2 ⟨hi, hq⟩, rfl⟩)
    · obtain ⟨s, hs, rfl⟩ := mem_image.1 ho
      exact mem_union_right _ (mem_filter.2 ⟨hq, s, (mem_Ico.1 hs).1, rfl⟩)
  have hQcard : Q.card ≤ R.card + OQ.card :=
    (card_le_card hQsub).trans ((card_union_le _ _).trans (by
      have := card_image_le (s := R) (f := e)
      omega))
  omega

/-- **Greedy generators answer inside an initial piece.** If `Q` is an initial piece of the
greedy rule's set at step `t + 1`, and some string of `Q` is uncovered, the greedy output at step
`t + 1` is an uncovered string of `Q`. -/
theorem greedy_responds (S : List ℕ → Set ℕ) (e : ℕ → ℕ) (Q : Finset ℕ) (t : ℕ)
    (hpiece : IsInitialPiece Q (S (prefixList e (t + 1))))
    (hunc : ∃ q ∈ Q, q ∉ covered (greedy S) e (t + 1)) :
    (greedy S).outputAt e (t + 1) ∈ Q ∧
      (greedy S).outputAt e (t + 1) ∉ covered (greedy S) e (t + 1) := by
  classical
  obtain ⟨q, hqQ, hqc⟩ := hunc
  have hqS := hpiece.1 hqQ
  have hql : q ∉ prefixList e (t + 1) := by
    intro h
    obtain ⟨i, hi, rfl⟩ := mem_prefixList.1 h
    exact hqc (mem_covered_of_shown _ e hi)
  have hqE : q ∉ (Ico 1 (t + 1)).image fun s => (greedy S).outputAt e s := fun h =>
    hqc (mem_union_right _ h)
  obtain ⟨hpS, hpE, hpq⟩ := pick_spec hqS hql hqE
  rw [greedy_outputAt]
  refine ⟨hpiece.2 _ hpS q hqQ hpq, fun hc => ?_⟩
  rcases mem_union.1 hc with hs | ho
  · obtain ⟨i, hi, hieq⟩ := mem_image.1 hs
    refine pick_notMem _ _ _ (mem_prefixList.2 ⟨i, mem_range.1 hi, hieq⟩)
  · exact hpE ho

/-! ### From counts to lower density -/

/-- **A count `n ≤ 2 · count + c` gives lower density at least `1/2`.** The constant `c` is
swamped as `n` grows. -/
theorem half_le_lowerDensity {O K : Set ℕ} {c : ℝ}
    (h : ∀ n : ℕ, (n : ℝ) ≤ 2 * densityCount id O K n + c) : 1 / 2 ≤ lowerDensity id O K := by
  refine le_of_forall_sub_le fun ε hε => ?_
  refine le_liminf_of_le (isBoundedUnder_densityRatio id O K).isCoboundedUnder_ge ?_
  filter_upwards [eventually_ge_atTop (⌈|c| / ε⌉₊ + 1)] with n hn
  have hnpos : (0 : ℝ) < n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hceil : |c| / ε ≤ n := by
    have h1 := Nat.le_ceil (|c| / ε)
    have h2 : ((⌈|c| / ε⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    linarith
  have hc : c ≤ 2 * ε * n := by
    rw [div_le_iff₀ hε] at hceil
    have hnε : 0 ≤ (n : ℝ) * ε := by positivity
    nlinarith [le_abs_self c]
  have hn' := h n
  unfold densityRatio
  rw [le_div_iff₀ hnpos]
  nlinarith

end LeanInterp.Bridges.BreadthPrice
