import LeanInterp.Bridges.LearningInTheLimitHallucinationRates
import LeanInterp.HallucinationRates.KMCountableProof
import LeanInterp.LearningInTheLimit.Diamond

/-!
# Bridge: the converse direction, and the Kleinberg-Mullainathan theorem for texts

`LearningInTheLimitHallucinationRates` shows that generation in the limit gives finite error. This
file proves the converse for classes of infinite languages, and uses it to transfer the
Kleinberg-Mullainathan theorem (proved in `HallucinationRates.kmCountable` for non-repeating
enumerations) to texts that may repeat.

**Plain intuition.** A text may repeat strings. Remove the repeats: keep each string at its first
occurrence. If the language is infinite, the result is a non-repeating enumeration, and the prefix
of the text with repeats removed is a prefix of that enumeration whose length tends to infinity.
So a generator that works on non-repeating enumerations works on every text, once it reads the
deduplicated prefix.

## Main declarations

* `dedupFold`: the prefix with every repeat removed, keeping first occurrences.
* `generatableInTheLimit_of_generatableFiniteError`: the converse, for infinite languages over an
  infinite type.
* `hallucinationConverse`: that statement in the form `HallucinationConverse`.
* `kleinbergMullainathanTheorem`: every countable class of infinite sets of naturals is
  generatable in the limit from texts.
* `diamond_unconditional`: Theorem 6.23 with no hypothesis.
-/

namespace LeanInterp.Bridges.LearningInTheLimitHallucinationRates

open LeanInterp

variable {U : Type*}

attribute [local instance] Classical.propDecidable

/-- The list `l` with every repeat removed: each element is kept at its first occurrence. -/
def dedupFold [DecidableEq U] (l : List U) : List U :=
  l.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) []

/-- Appending one element adds it to the deduplicated list exactly when it is new. -/
theorem dedupFold_append_singleton [DecidableEq U] (l : List U) (x : U) :
    dedupFold (l ++ [x]) = if x ∈ dedupFold l then dedupFold l else dedupFold l ++ [x] := by
  unfold dedupFold
  rw [List.foldl_append]
  rfl

/-- The prefix of length `n + 1` is the prefix of length `n` followed by one element. -/
theorem prefixList_succ (e : ℕ → U) (n : ℕ) :
    HallucinationRates.prefixList e (n + 1) = HallucinationRates.prefixList e n ++ [e n] := by
  simp [HallucinationRates.prefixList, List.range_succ]

/-- Deduplication keeps exactly the elements that occur. -/
theorem mem_dedupFold_prefixList [DecidableEq U] (e : ℕ → U) (n : ℕ) :
    ∀ x, x ∈ dedupFold (HallucinationRates.prefixList e n) ↔ ∃ i < n, e i = x := by
  induction n with
  | zero => intro x; simp [dedupFold, HallucinationRates.prefixList]
  | succ n ih =>
    intro x
    rw [prefixList_succ, dedupFold_append_singleton]
    by_cases h : e n ∈ dedupFold (HallucinationRates.prefixList e n)
    · simp only [h, ↓reduceIte]
      rw [ih]
      obtain ⟨j, hj, hje⟩ := (ih (e n)).1 h
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact ⟨i, hi, rfl⟩
        · exact ⟨j, hj, hje⟩
    · simp only [h, ↓reduceIte]
      rw [List.mem_append, List.mem_singleton, ih]
      constructor
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, by omega, rfl⟩
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact Or.inl ⟨i, hi, rfl⟩
        · exact Or.inr rfl

/-- The position `t` is a **first occurrence** in the stream `e`: no earlier position shows the
same element. -/
def FirstPos (e : ℕ → U) (t : ℕ) : Prop := ∀ s < t, e s ≠ e t

/-- The stream of first occurrences: the `m`-th element that is new. -/
noncomputable def firstEnum (e : ℕ → U) (m : ℕ) : U := e (Nat.nth (FirstPos e) m)

/-- A position is a first occurrence exactly when its element is absent from the deduplicated
prefix before it. -/
theorem firstPos_iff [DecidableEq U] (e : ℕ → U) (n : ℕ) :
    FirstPos e n ↔ e n ∉ dedupFold (HallucinationRates.prefixList e n) := by
  rw [mem_dedupFold_prefixList]
  simp only [FirstPos, not_exists, not_and]

/-- The deduplicated prefix of length `n` is the first `count` elements of the stream of first
occurrences, where `count` is the number of first-occurrence positions below `n`. -/
theorem dedupFold_prefixList [DecidableEq U] (e : ℕ → U) (n : ℕ) :
    dedupFold (HallucinationRates.prefixList e n) =
      (List.range (Nat.count (FirstPos e) n)).map (firstEnum e) := by
  induction n with
  | zero => simp [dedupFold, HallucinationRates.prefixList]
  | succ n ih =>
    rw [prefixList_succ, dedupFold_append_singleton, Nat.count_succ]
    by_cases hp : FirstPos e n
    · have h := (firstPos_iff e n).1 hp
      simp only [h, hp, ↓reduceIte]
      rw [List.range_succ, List.map_append, ← ih]
      simp [firstEnum, Nat.nth_count hp]
    · have h : e n ∈ dedupFold (HallucinationRates.prefixList e n) := by
        by_contra h
        exact hp ((firstPos_iff e n).2 h)
      simp only [h, hp, ↓reduceIte]
      simpa using ih

/-- On a stream of an infinite language, infinitely many positions are first occurrences. -/
theorem firstPos_infinite {K : Set U} {e : ℕ → U} (he : Set.range e = K) (hK : K.Infinite) :
    ({t | FirstPos e t}).Infinite := by
  intro hfin
  apply hK
  have : K ⊆ e '' {t | FirstPos e t} := by
    intro x hx
    obtain ⟨t, rfl⟩ := he ▸ hx
    classical
    have hex : ∃ s, e s = e t := ⟨t, rfl⟩
    refine ⟨Nat.find hex, fun s hs hse => ?_, Nat.find_spec hex⟩
    exact Nat.find_min hex hs (hse.trans (Nat.find_spec hex))
  exact (hfin.image e).subset this

/-- The stream of first occurrences of a text of an infinite language is an injective
enumeration of the language. -/
theorem isEnumeration_firstEnum {K : Set U} {e : ℕ → U} (he : Set.range e = K)
    (hK : K.Infinite) : HallucinationRates.IsEnumeration K (firstEnum e) := by
  have hinf := firstPos_infinite he hK
  refine ⟨fun a b hab => ?_, ?_⟩
  · have key : ∀ a b : ℕ, a < b → firstEnum e a ≠ firstEnum e b := fun a b hlt hab =>
      (Nat.nth_mem_of_infinite hinf b) _ ((Nat.nth_strictMono hinf) hlt) hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact key a b hlt hab
    · exact key b a hgt hab.symm
  · ext x
    constructor
    · rintro ⟨m, rfl⟩
      exact he ▸ Set.mem_range_self _
    · intro hx
      obtain ⟨t, rfl⟩ := he ▸ hx
      classical
      have hex : ∃ s, e s = e t := ⟨t, rfl⟩
      have hfp : FirstPos e (Nat.find hex) := fun s hs hse =>
        Nat.find_min hex hs (hse.trans (Nat.find_spec hex))
      refine ⟨Nat.count (FirstPos e) (Nat.find hex), ?_⟩
      simp [firstEnum, Nat.nth_count hfp, Nat.find_spec hex]

/-- The number of first-occurrence positions below `n` tends to infinity. -/
theorem exists_count_ge {e : ℕ → U} (hinf : ({t | FirstPos e t}).Infinite) (N : ℕ) :
    ∃ n₀, ∀ n ≥ n₀, N ≤ Nat.count (FirstPos e) n := by
  classical
  refine ⟨Nat.nth (FirstPos e) N, fun n hn => ?_⟩
  calc N = Nat.count (FirstPos e) (Nat.nth (FirstPos e) N) :=
        (Nat.count_nth_of_infinite hinf N).symm
    _ ≤ Nat.count (FirstPos e) n := Nat.count_monotone _ hn

/-- **Converse of the finite-error bridge.** On an infinite type, a class of infinite languages
that is generatable with finite error (non-repeating enumerations, never-repeating generator) is
generatable in the limit on all texts. The new generator reads the deduplicated prefix. -/
theorem generatableInTheLimit_of_generatableFiniteError [Infinite U] {C : Set (Set U)}
    (hinf : ∀ K ∈ C, K.Infinite) (h : HallucinationRates.GeneratableFiniteError C) :
    LearningInTheLimit.GeneratableInTheLimit C := by
  obtain ⟨G, hG⟩ := h
  refine ⟨fun l => G.out (dedupFold l), fun K hK e he => ?_⟩
  have hrange : Set.range e = K := he
  have hinfK := hinf K hK
  obtain ⟨N, hN⟩ := hG K hK (firstEnum e) (isEnumeration_firstEnum hrange hinfK)
  obtain ⟨n₀, hn₀⟩ := exists_count_ge (firstPos_infinite hrange hinfK) N
  refine ⟨n₀, fun n hn => ?_⟩
  have hc := hN _ (hn₀ n hn)
  have hD := dedupFold_prefixList e n
  have hout : G.out (dedupFold (LearningInTheLimit.streamPrefix e n)) =
      G.outputAt (firstEnum e) (Nat.count (FirstPos e) n) := by
    rw [← prefixList_eq_streamPrefix, hD]
    rfl
  have hset : ∀ x, x ∈ LearningInTheLimit.seenAt e n ↔
      x ∈ HallucinationRates.seen (firstEnum e) (Nat.count (FirstPos e) n) := by
    intro x
    rw [LearningInTheLimit.mem_seenAt_iff, ← mem_dedupFold_prefixList, hD,
      ← HallucinationRates.mem_prefixList]
    exact Iff.rfl
  refine ⟨?_, fun hmem => hc.2 ((hset _).1 ?_)⟩
  · change G.out (dedupFold (LearningInTheLimit.streamPrefix e n)) ∈ K
    rw [hout]; exact hc.1
  · rw [← hout]; exact hmem

/-- `HallucinationConverse` holds. -/
theorem hallucinationConverse : HallucinationConverse :=
  fun _ hinf h => generatableInTheLimit_of_generatableFiniteError hinf h

/-- **Kleinberg and Mullainathan (2024), Theorem 3.7 of the contrastive paper.** Every countable
class of infinite sets of naturals, each nonempty and not all of `ℕ`, is generatable in the limit
from texts. It follows from
`HallucinationRates.kmCountable` (non-repeating enumerations) and the converse bridge. -/
theorem kleinbergMullainathanTheorem : LearningInTheLimit.KleinbergMullainathanTheorem :=
  fun _ hC => generatableInTheLimit_of_generatableFiniteError hC.2.2
    (HallucinationRates.kmCountable _ hC.1 hC.2.2)

/-- **Theorem 6.23 with no hypothesis**: on countable classes of proper nontrivial hypotheses
with infinite supports, `CtrId ⊊ CtrGen ⊊ TxtGen`, `CtrId ⊊ TxtId ⊊ TxtGen`, and `CtrGen`
and `TxtId` are incomparable. -/
theorem diamond_unconditional :
    LearningInTheLimit.CtrIdClasses ⊂ LearningInTheLimit.CtrGenClasses ∧
      LearningInTheLimit.CtrGenClasses ⊂ LearningInTheLimit.TxtGenClasses ∧
      LearningInTheLimit.CtrIdClasses ⊂ LearningInTheLimit.TxtIdClasses ∧
      LearningInTheLimit.TxtIdClasses ⊂ LearningInTheLimit.TxtGenClasses ∧
      ¬ LearningInTheLimit.CtrGenClasses ⊆ LearningInTheLimit.TxtIdClasses ∧
      ¬ LearningInTheLimit.TxtIdClasses ⊆ LearningInTheLimit.CtrGenClasses :=
  LearningInTheLimit.diamond kleinbergMullainathanTheorem

end LeanInterp.Bridges.LearningInTheLimitHallucinationRates
