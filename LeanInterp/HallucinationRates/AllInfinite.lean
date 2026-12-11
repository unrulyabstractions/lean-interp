import LeanInterp.HallucinationRates.Basic

/-!
# The collection of all infinite languages cannot be generated at any rate

Paper: Panigrahi, Wei and Zhang (arXiv 2607.23361), Theorem 1.3, Section 3.2.

**Plain intuition.** Let the collection be every infinite set of natural numbers. Whatever the
generator names at time `t`, the adversary next shows a number larger than every number shown or
named so far. The generator's output can then never appear in the target language later, so every
step is wrong. Hallucination does not help: the error rate is `1`.

## Main declarations

* `allInfinite`: the collection of all infinite subsets of `ℕ`.
* `adversaryEnum G`: the adversary's enumeration against the generator `G`.
* `exists_adversary_never_correct`: against every generator, a target and enumeration on which
  no step is ever correct (Theorem 1.3, second half).
* `not_betaGeneratable_allInfinite`: `allInfinite` is not `β`-generatable for any `β < 1`
  (Theorem 1.3, first half).
-/

namespace LeanInterp.HallucinationRates

/-- The collection of all infinite languages over `ℕ` (the collection in Theorem 1.3). -/
def allInfinite : Set (Set ℕ) := {L | L.Infinite}

/-- The adversary's bookkeeping against `G`: after `n` steps, the list of examples shown and a
bound that is at least every example shown and every string `G` named so far. The next example is
one more than the bound. -/
def adversaryState (G : Generator ℕ) : ℕ → List ℕ × ℕ
  | 0 => ([], 0)
  | n + 1 =>
    let s := adversaryState G n
    let l := s.1 ++ [s.2 + 1]
    (l, max (s.2 + 1) (G.out l))

/-- **The adversary's enumeration against `G`** (proof of Theorem 1.3): each example is larger
than everything shown or named before. -/
def adversaryEnum (G : Generator ℕ) (n : ℕ) : ℕ := (adversaryState G n).2 + 1

/-- The list of examples kept in the bookkeeping is the prefix of the enumeration. -/
theorem adversaryState_fst (G : Generator ℕ) (n : ℕ) :
    (adversaryState G n).1 = prefixList (adversaryEnum G) n := by
  induction n with
  | zero => simp [adversaryState, prefixList]
  | succ n ih =>
    simp only [adversaryState, prefixList, List.range_succ, List.map_append, List.map_cons,
      List.map_nil] at ih ⊢
    rw [ih]
    rfl

/-- The bound grows by at least one at each step. -/
theorem adversaryState_snd_succ (G : Generator ℕ) (n : ℕ) :
    (adversaryState G n).2 + 1 ≤ (adversaryState G (n + 1)).2 := by
  simp [adversaryState]

/-- The bound dominates the generator's output at the step just taken. -/
theorem output_le_bound (G : Generator ℕ) (n : ℕ) :
    G.out (prefixList (adversaryEnum G) (n + 1)) ≤ (adversaryState G (n + 1)).2 := by
  rw [← adversaryState_fst]
  simp only [adversaryState]
  exact le_max_right _ _

/-- The adversary's enumeration is strictly increasing. -/
theorem adversaryEnum_strictMono (G : Generator ℕ) : StrictMono (adversaryEnum G) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  unfold adversaryEnum
  have := adversaryState_snd_succ G n
  omega

/-- The target language built against `G`: the set of the adversary's examples. -/
def adversaryLanguage (G : Generator ℕ) : Set ℕ := Set.range (adversaryEnum G)

/-- The adversary's target language is infinite, so it belongs to `allInfinite`. -/
theorem adversaryLanguage_mem (G : Generator ℕ) : adversaryLanguage G ∈ allInfinite :=
  Set.infinite_range_of_injective (adversaryEnum_strictMono G).injective

/-- The adversary's enumeration lists its target language. -/
theorem adversaryEnum_isEnumeration (G : Generator ℕ) :
    IsEnumeration (adversaryLanguage G) (adversaryEnum G) :=
  ⟨(adversaryEnum_strictMono G).injective, rfl⟩

/-- **Theorem 1.3, second half.** Against every generator `G`, the adversary has a target language
in `allInfinite` and an enumeration on which `G` never names a correct unseen string. -/
theorem exists_adversary_never_correct (G : Generator ℕ) :
    ∃ K ∈ allInfinite, ∃ e, IsEnumeration K e ∧ ∀ t, 1 ≤ t → ¬ Correct K e G t := by
  refine ⟨adversaryLanguage G, adversaryLanguage_mem G, adversaryEnum G,
    adversaryEnum_isEnumeration G, fun t ht ⟨hK, hnew⟩ => ?_⟩
  obtain ⟨s, hs⟩ := hK
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hout := output_le_bound G t'
  by_cases hst : s < t' + 1
  · exact hnew ⟨s, hst, hs⟩
  · have hmono : adversaryEnum G (t' + 1) ≤ adversaryEnum G s :=
      (adversaryEnum_strictMono G).monotone (by omega)
    have h2 : G.out (prefixList (adversaryEnum G) (t' + 1)) = adversaryEnum G s := hs.symm
    have e1 : adversaryEnum G (t' + 1) = (adversaryState G (t' + 1)).2 + 1 := rfl
    omega

/-- Every step is wrong on the adversary's enumeration, so the wrong count up to `t` is `t`. -/
theorem errorCount_eq_of_never_correct {U : Type*} (K : Set U) (e : ℕ → U) (G : Generator U)
    (h : ∀ t, 1 ≤ t → ¬ Correct K e G t) (t : ℕ) : errorCount K e G t = t := by
  classical
  unfold errorCount
  rw [Finset.filter_true_of_mem (fun s hs => h s (Finset.mem_Icc.1 hs).1)]
  simp

/-- **Theorem 1.3, first half.** The collection of all infinite languages is not `β`-generatable
in the limit for any `β < 1`. -/
theorem not_betaGeneratable_allInfinite {β : ℝ} (hβ : β < 1) : ¬ BetaGeneratable allInfinite β := by
  rintro ⟨G, hG⟩
  obtain ⟨K, hK, e, he, hnever⟩ := exists_adversary_never_correct G
  have h := (rateAtMost_iff G allInfinite β).1 hG K hK e he ((1 - β) / 2) (by linarith)
  obtain ⟨T, hT⟩ := h
  have ht := hT (T + 1) (by omega)
  rw [errorCount_eq_of_never_correct K e G hnever] at ht
  have hpos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  nlinarith

end LeanInterp.HallucinationRates
