import LeanInterp.HallucinationRates.Basic

/-!
# The collection of supersets of the powers of two, and its adversary

Paper: Panigrahi, Wei and Zhang (arXiv 2607.23361), proof of Theorem 1.4, Section 3.3.

**Plain intuition.** Let `A` be the powers of two and let the collection be every language that
contains `A`. A generator can name an unseen power of two forever, so the collection is
generatable with no error at all. But such output covers only `A`, a set of density zero. The
adversary exploits this: at odd steps it shows the smallest string outside `A` that nobody has
shown or named, so every string the generator names outside `A` is later skipped and never
belongs to the target. At even steps it shows the next power of two, so that `A` lies in the
target. The target then contains the generator's outputs only inside `A`.

**A reading of the paper.** The extracted text of the paper writes `A = {2i | i ∈ N}`. This is
the flattened form of `{2^i | i ∈ ℕ}`: the proof needs `A` to have density zero in `ℕ`, which is
false for the even numbers.

## Main declarations

* `powersOfTwo`, `supersetsOfPowers`: the set `A` and the collection `C`.
* `finiteErrorGenerator`: a generator with no error on `C`.
* `advEnum G`, `advLanguage G`: the adversary's enumeration and target against `G`.
* `advLanguage_mem`: the target lies in `C`.
* `output_mem_advLanguage_imp`: an output of `G` that lies in the target is a power of two.
* `advEnum_even_le`: the `k`-th string shown outside `A` is at most `8k + 3`.
-/

namespace LeanInterp.HallucinationRates

/-- The set `A` of powers of two. -/
def powersOfTwo : Set ℕ := Set.range fun i : ℕ => 2 ^ i

/-- The collection of Theorem 1.4: every language over `ℕ` that contains all powers of two. -/
def supersetsOfPowers : Set (Set ℕ) := {K | powersOfTwo ⊆ K}

/-- Every element of a list of naturals is at most its sum. -/
theorem le_sum_of_mem' {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · simpa using Nat.le_add_left_of_le (ih h)

/-- A power of two that is not in a given list. -/
theorem exists_pow_notMem (l : List ℕ) : ∃ j, 2 ^ j ∉ l := by
  refine ⟨l.sum + 1, fun h => ?_⟩
  have h1 := le_sum_of_mem' h
  have h2 : l.sum + 1 < 2 ^ (l.sum + 1) := Nat.lt_two_pow_self
  omega

/-- **A generator with no error on `supersetsOfPowers`.** It names a power of two larger than
everything shown. -/
def finiteErrorGenerator : Generator ℕ where
  out l := 2 ^ (l.sum + 1)
  out_notMem l h := by
    have h1 := le_sum_of_mem' h
    have h2 : l.sum + 1 < 2 ^ (l.sum + 1) := Nat.lt_two_pow_self
    omega

/-- The generator `finiteErrorGenerator` is correct at every step on every target in the
collection: the first half of Theorem 1.4. -/
theorem finiteErrorGenerator_correct {K : Set ℕ} (hK : K ∈ supersetsOfPowers) (e : ℕ → ℕ)
    (t : ℕ) : Correct K e finiteErrorGenerator t := by
  refine ⟨hK ⟨_, rfl⟩, fun h => ?_⟩
  exact finiteErrorGenerator.out_notMem (prefixList e t) (mem_prefixList.2 h)

/-! ### The adversary -/

/-- The strings that are off limits to the adversary's next "outside `A`" example: those already
shown and those the generator `G` has named after each prefix of the history. -/
def excluded (G : Generator ℕ) (l : List ℕ) : Finset ℕ :=
  l.toFinset ∪ ((List.range l.length).map fun s => G.out (l.take (s + 1))).toFinset

/-- At most twice as many strings are excluded as there are examples. -/
theorem card_excluded_le (G : Generator ℕ) (l : List ℕ) : (excluded G l).card ≤ 2 * l.length := by
  unfold excluded
  have h1 : l.toFinset.card ≤ l.length := List.toFinset_card_le l
  have h2 : ((List.range l.length).map fun s => G.out (l.take (s + 1))).toFinset.card
      ≤ l.length := by
    refine (List.toFinset_card_le _).trans ?_
    simp
  have := Finset.card_union_le l.toFinset
    ((List.range l.length).map fun s => G.out (l.take (s + 1))).toFinset
  omega

/-- An odd number at least `3` is not a power of two. -/
theorem odd_not_mem_powersOfTwo (j : ℕ) : 2 * j + 3 ∉ powersOfTwo := by
  rintro ⟨i, hi⟩
  have hi' : 2 ^ i = 2 * j + 3 := hi
  cases i with
  | zero => omega
  | succ i => rw [pow_succ] at hi'; omega

/-- Outside any finite set `E` there is a string that is not a power of two and is at most
`2 |E| + 3`. -/
theorem exists_nonPower_notMem (E : Finset ℕ) :
    ∃ m, (m ∉ powersOfTwo ∧ m ∉ E) ∧ m ≤ 2 * E.card + 3 := by
  by_contra hcon
  have hcon : ∀ m, (m ∉ powersOfTwo ∧ m ∉ E) → 2 * E.card + 3 < m := fun m hm =>
    not_le.1 fun hle => hcon ⟨m, hm, hle⟩
  have hsub : (Finset.range (E.card + 1)).image (fun j => 2 * j + 3) ⊆ E := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
    have hj' := Finset.mem_range.1 hj
    by_contra hnE
    exact absurd (hcon (2 * j + 3) ⟨odd_not_mem_powersOfTwo j, hnE⟩) (by omega)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)] at hcard
  simp at hcard

/-- Outside any finite set there is a string that is not a power of two. -/
theorem exists_outside (E : Finset ℕ) : ∃ m, m ∉ powersOfTwo ∧ m ∉ E :=
  let ⟨m, hm, _⟩ := exists_nonPower_notMem E
  ⟨m, hm⟩

open Classical in
/-- The smallest string that is not a power of two and is not excluded. -/
noncomputable def nextOutside (G : Generator ℕ) (l : List ℕ) : ℕ :=
  Nat.find (exists_outside (excluded G l))

open Classical in
/-- The smallest power of two not yet shown. -/
noncomputable def nextPower (l : List ℕ) : ℕ := 2 ^ Nat.find (exists_pow_notMem l)

open Classical in
/-- `nextOutside` is not a power of two and is not excluded. -/
theorem nextOutside_spec (G : Generator ℕ) (l : List ℕ) :
    nextOutside G l ∉ powersOfTwo ∧ nextOutside G l ∉ excluded G l :=
  Nat.find_spec (exists_outside (excluded G l))

open Classical in
/-- `nextOutside` is at most `4 |l| + 3`. -/
theorem nextOutside_le (G : Generator ℕ) (l : List ℕ) : nextOutside G l ≤ 4 * l.length + 3 := by
  obtain ⟨m, hm, hle⟩ := exists_nonPower_notMem (excluded G l)
  have h1 : nextOutside G l ≤ m := Nat.find_min' (exists_outside (excluded G l)) hm
  have := card_excluded_le G l
  omega

open Classical in
/-- `nextPower l` is a power of two that is not in `l`. -/
theorem nextPower_spec (l : List ℕ) : nextPower l ∈ powersOfTwo ∧ nextPower l ∉ l :=
  ⟨⟨_, rfl⟩, Nat.find_spec (exists_pow_notMem l)⟩

/-- The adversary's next example given the history `l`: at even positions the smallest
unexcluded string outside `A`, at odd positions the smallest power of two not yet shown. -/
noncomputable def advStep (G : Generator ℕ) (l : List ℕ) : ℕ :=
  if Even l.length then nextOutside G l else nextPower l

/-- The adversary's history after `n` steps. -/
noncomputable def advList (G : Generator ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => advList G n ++ [advStep G (advList G n)]

/-- The history has length `n`. -/
theorem length_advList (G : Generator ℕ) (n : ℕ) : (advList G n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [advList, ih]

/-- **The adversary's enumeration against `G`** (proof of Theorem 1.4). -/
noncomputable def advEnum (G : Generator ℕ) (n : ℕ) : ℕ := advStep G (advList G n)

/-- The history is the prefix of the enumeration. -/
theorem advList_eq_prefixList (G : Generator ℕ) (n : ℕ) :
    advList G n = prefixList (advEnum G) n := by
  induction n with
  | zero => simp [advList, prefixList]
  | succ n ih =>
    have h1 : advList G (n + 1) = advList G n ++ [advEnum G n] := rfl
    rw [h1, ih]
    simp [prefixList, List.range_succ]

/-- The adversary shows a string only once. -/
theorem advEnum_notMem (G : Generator ℕ) (n : ℕ) :
    advEnum G n ∉ prefixList (advEnum G) n := by
  rw [← advList_eq_prefixList]
  unfold advEnum advStep
  split_ifs
  · intro h
    exact (nextOutside_spec G _).2 (Finset.mem_union_left _ (List.mem_toFinset.2 h))
  · exact (nextPower_spec _).2

/-- The adversary's enumeration is injective. -/
theorem advEnum_injective (G : Generator ℕ) : Function.Injective (advEnum G) := by
  have key : ∀ m n, m < n → advEnum G m ≠ advEnum G n := by
    intro m n hmn h
    refine advEnum_notMem G n ?_
    rw [mem_prefixList]
    exact ⟨m, hmn, h⟩
  intro m n h
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · exact absurd h (key m n hmn)
  · exact hmn
  · exact absurd h.symm (key n m hmn)

/-- At even positions the adversary shows a string outside `A`. -/
theorem advEnum_even_notMem (G : Generator ℕ) {n : ℕ} (hn : Even n) :
    advEnum G n ∉ powersOfTwo := by
  unfold advEnum advStep
  rw [length_advList]; simp only [hn, ite_true]
  exact (nextOutside_spec G _).1

/-- The `k`-th string shown outside `A` (position `2k`) is at most `8k + 3`. -/
theorem advEnum_even_le (G : Generator ℕ) (k : ℕ) : advEnum G (2 * k) ≤ 8 * k + 3 := by
  have h := nextOutside_le G (advList G (2 * k))
  rw [length_advList] at h
  have hev : Even (2 * k) := ⟨k, by ring⟩
  unfold advEnum advStep
  rw [length_advList]; simp only [hev, ite_true]
  omega

/-- At position `2j + 1` the adversary shows the power of two `2^j`. -/
theorem advEnum_odd (G : Generator ℕ) (j : ℕ) : advEnum G (2 * j + 1) = 2 ^ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hodd : ¬ Even (2 * j + 1) := by simp
    unfold advEnum advStep
    rw [length_advList]; simp only [hodd, ite_false]; unfold nextPower
    congr 1
    classical
    rw [Nat.find_eq_iff]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [advList_eq_prefixList, mem_prefixList]
      rintro ⟨m, hm, hmj⟩
      have hm' : m < 2 * j + 1 := hm
      by_cases hev : Even m
      · exact advEnum_even_notMem G hev ⟨j, hmj.symm⟩
      · obtain ⟨i, hi⟩ := Nat.not_even_iff_odd.1 hev
        subst hi
        have hi' : i < j := by omega
        rw [ih i hi'] at hmj
        have : i = j := Nat.pow_right_injective le_rfl hmj
        omega
    · rw [not_not, advList_eq_prefixList, mem_prefixList]
      exact ⟨2 * i + 1, show 2 * i + 1 < 2 * j + 1 by omega, ih i hi⟩

/-- **The adversary's target against `G`.** -/
noncomputable def advLanguage (G : Generator ℕ) : Set ℕ := Set.range (advEnum G)

/-- The adversary's enumeration lists its target. -/
theorem advEnum_isEnumeration (G : Generator ℕ) : IsEnumeration (advLanguage G) (advEnum G) :=
  ⟨advEnum_injective G, rfl⟩

/-- The adversary's target contains all powers of two, so it lies in the collection. -/
theorem advLanguage_mem (G : Generator ℕ) : advLanguage G ∈ supersetsOfPowers := by
  rintro _ ⟨j, rfl⟩
  exact ⟨2 * j + 1, advEnum_odd G j⟩

/-- **Core of the adversary argument.** A string that `G` names at time `t ≥ 1` and that lies in
the adversary's target is a power of two. Outside `A` the adversary avoids every earlier output,
and a valid generator never names a string already shown. -/
theorem output_mem_advLanguage_imp (G : Generator ℕ) {t : ℕ} (ht : 1 ≤ t)
    (h : G.outputAt (advEnum G) t ∈ advLanguage G) : G.outputAt (advEnum G) t ∈ powersOfTwo := by
  obtain ⟨s, hs⟩ := h
  by_cases hst : s < t
  · exact absurd (mem_prefixList.2 ⟨s, hst, hs⟩) (G.out_notMem _)
  · by_cases hev : Even s
    · exfalso
      have hspec := (nextOutside_spec G (advList G s)).2
      have hs' : advEnum G s = nextOutside G (advList G s) := by
        unfold advEnum advStep; rw [length_advList]; simp only [hev, ite_true]
      refine hspec (Finset.mem_union_right _ (List.mem_toFinset.2 ?_))
      rw [← hs', hs]
      refine List.mem_map.2 ⟨t - 1, ?_, ?_⟩
      · rw [List.mem_range, length_advList]; omega
      · have hts : t ≤ s := by omega
        rw [advList_eq_prefixList]
        have htake : (prefixList (advEnum G) s).take (t - 1 + 1) = prefixList (advEnum G) t := by
          have h1 : t - 1 + 1 = t := by omega
          rw [h1, prefixList, prefixList, ← List.map_take, List.take_range, min_eq_left hts]
        rw [htake]; rfl
    · obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.1 hev
      rw [← hs, advEnum_odd]
      exact ⟨j, rfl⟩

end LeanInterp.HallucinationRates
