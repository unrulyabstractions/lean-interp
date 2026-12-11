import LeanInterp.HallucinationRates.BreadthDefs
import LeanInterp.HallucinationRates.BreadthAdversary

/-!
# Breadth cannot be bought with hallucination (Theorem 1.4)

Paper: Panigrahi, Wei and Zhang (arXiv 2607.23361), Theorem 1.4, Section 3.3, and the statement
of Theorem 1.5.

**Plain intuition.** The collection of all languages containing the powers of two is generatable
with no error. Yet no generator, however much it hallucinates, can generate it with positive
upper density: the adversary of `BreadthAdversary.lean` forces every correct output into the
powers of two, a set of density zero in the target. So letting the algorithm be wrong more often
does not make it broader.

## Main declarations

* `supersetsOfPowers_generatableFiniteError`: first half of Theorem 1.4, no error and upper
  density `0` is possible.
* `upperDensity_adversary_eq_zero`: against every generator, the target has output density `0`.
* `not_generatable_with_upper_density`: second half of Theorem 1.4, for every `α > 0` and every
  rate `β`, the collection is not `β`-generatable with upper density `α`.
* `sanity_adversary_target`: the target built by the adversary is a member of the collection,
  so the theorem is not vacuous.
* `BreadthHierarchy`: Theorem 1.5, stated and open.
-/

open Filter

namespace LeanInterp.HallucinationRates

/-- **Slow growth of the logarithm.** For every `ε > 0`, eventually
`(log₂ (8n + 4) + 1) / n ≤ ε`. -/
theorem eventually_log_div_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((Nat.log 2 (8 * n + 4) : ℝ) + 1) / n ≤ ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < ε * Real.log 2 / 16 := by positivity
  have hlit := (Real.isLittleO_log_id_atTop.def hc)
  have htend : Tendsto (fun n : ℕ => (8 * (n : ℝ) + 4)) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have h1 := htend.eventually hlit
  filter_upwards [h1, eventually_ge_atTop (⌈16 / ε⌉₊ + 1)] with n hn hn2
  have hnpos : (0 : ℝ) < n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hpos : (0 : ℝ) < 8 * n + 4 := by positivity
  simp only [id, Real.norm_eq_abs, abs_of_pos hpos] at hn
  have hlogle : Real.log (8 * n + 4) ≤ ε * Real.log 2 / 16 * (8 * n + 4) :=
    (le_abs_self _).trans hn
  have hL : (Nat.log 2 (8 * n + 4) : ℝ) ≤ Real.log (8 * n + 4) / Real.log 2 := by
    have := Real.natLog_le_logb (8 * n + 4) 2
    rw [Real.logb] at this
    simpa using this
  have hL2 : (Nat.log 2 (8 * n + 4) : ℝ) ≤ ε / 16 * (8 * n + 4) := by
    refine hL.trans ?_
    rw [div_le_iff₀ hlog2]
    nlinarith
  have hn3 : (16 / ε : ℝ) ≤ n := by
    have h := Nat.le_ceil (16 / ε)
    have h' : ((⌈16 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn2
    push_cast at h'
    linarith
  have hn4 : (16 : ℝ) ≤ ε * n := by
    rw [div_le_iff₀ hε] at hn3; linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hεn : ε ≤ ε * n := by nlinarith
  rw [div_le_iff₀ hnpos]
  nlinarith

/-- **Counting bound.** Among the first `n` strings of the adversary's target, at most
`log₂ (8n + 4) + 1` lie in the output set of `G`. -/
theorem densityCount_adversary_le (G : Generator ℕ) (n : ℕ) :
    densityCount id (outputSet G (advEnum G)) (advLanguage G) n ≤ Nat.log 2 (8 * n + 4) + 1 := by
  classical
  set K := advLanguage G with hK
  have hKinf : K.Infinite := Set.infinite_range_of_injective (advEnum_injective G)
  have hinf : (Set.ofPred (· ∈ K)).Infinite := hKinf
  -- at least `n` strings of `K` are below `8n + 4`
  have hcount : n ≤ Nat.count (· ∈ K) (8 * n + 4) := by
    rw [Nat.count_eq_card_filter_range]
    have hle : (Finset.range n).card ≤ ((Finset.range (8 * n + 4)).filter (· ∈ K)).card := by
      refine Finset.card_le_card_of_injOn (fun k => advEnum G (2 * k)) ?_ ?_
      · intro k hk
        have hk' : k < n := Finset.mem_range.1 hk
        have := advEnum_even_le G k
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
        exact ⟨by omega, ⟨2 * k, rfl⟩⟩
      · intro a _ b _ hab
        have := advEnum_injective G hab
        omega
    simpa using hle
  unfold densityCount
  simp only [Set.image_id]
  refine le_trans (Finset.card_le_card_of_injOn (Nat.nth (· ∈ K))
    (t := (Finset.range (8 * n + 4)).filter (· ∈ powersOfTwo)) ?_ ?_) ?_
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi ⊢
    obtain ⟨hin, hiO⟩ := hi
    have hmemK : Nat.nth (· ∈ K) i ∈ K := Nat.nth_mem_of_infinite hinf i
    refine ⟨Nat.nth_lt_of_lt_count (lt_of_lt_of_le hin hcount), ?_⟩
    obtain ⟨t, ht, hz⟩ := hiO
    rw [← hz] at hmemK ⊢
    exact output_mem_advLanguage_imp G ht hmemK
  · exact (Nat.nth_injective hinf).injOn
  · have hsub : (Finset.range (8 * n + 4)).filter (· ∈ powersOfTwo) ⊆
        (Finset.range (Nat.log 2 (8 * n + 4) + 1)).image (fun j => 2 ^ j) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      obtain ⟨hlt, j, rfl⟩ := hm
      refine Finset.mem_image.2 ⟨j, Finset.mem_range.2 ?_, rfl⟩
      have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hlt.le
      omega
    refine (Finset.card_le_card hsub).trans ?_
    have := Finset.card_image_le (s := Finset.range (Nat.log 2 (8 * n + 4) + 1))
      (f := fun j : ℕ => 2 ^ j)
    simpa using this

/-- **Against every generator the target has output density zero.** The upper density of the
generator's output set in the adversary's target is at most `0`, hence `0`. -/
theorem upperDensity_adversary_le (G : Generator ℕ) :
    upperDensity id (outputSet G (advEnum G)) (advLanguage G) ≤ 0 := by
  refine upperDensity_le_of_eventually _ _ _ fun ε hε => ?_
  filter_upwards [eventually_log_div_le hε] with n hn
  unfold densityRatio
  have hle : (densityCount id (outputSet G (advEnum G)) (advLanguage G) n : ℝ)
      ≤ (Nat.log 2 (8 * n + 4) : ℝ) + 1 := by exact_mod_cast densityCount_adversary_le G n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc _ ≤ ((Nat.log 2 (8 * n + 4) : ℝ) + 1) / n := div_le_div_of_nonneg_right hle hn0
    _ ≤ ε := hn
    _ = 0 + ε := by ring

/-- **Theorem 1.4, first half.** The collection of languages containing all powers of two is
generatable with finite error (in fact with no error at all). -/
theorem supersetsOfPowers_generatableFiniteError : GeneratableFiniteError supersetsOfPowers :=
  ⟨finiteErrorGenerator, fun _ hK _ _ => ⟨0, fun t _ => finiteErrorGenerator_correct hK _ t⟩⟩

/-- **Theorem 1.4, second half.** For every `α > 0`, no generator generates the collection with
upper density `α`. The hallucination rate plays no role: the adversary defeats every generator,
whatever its error rate. -/
theorem not_generatable_with_upper_density {α : ℝ} (hα : 0 < α) :
    ¬ ∃ G : Generator ℕ, G.UpperDensityAtLeast supersetsOfPowers id α := by
  rintro ⟨G, hG⟩
  have h := hG (advLanguage G) (advLanguage_mem G) (advEnum G) (advEnum_isEnumeration G)
  linarith [upperDensity_adversary_le G]

/-- **Theorem 1.4 as stated in the paper.** The collection is generatable with finite error, and
for every rate `β ≤ 1` and every `α > 0` it is not `β`-generatable with upper density `α`. -/
theorem theorem_1_4 :
    GeneratableFiniteError supersetsOfPowers ∧
      ∀ β α : ℝ, 0 < α → ¬ BetaGeneratableWithUpper supersetsOfPowers id β α :=
  ⟨supersetsOfPowers_generatableFiniteError, fun _ _ hα ⟨G, _, hu⟩ =>
    not_generatable_with_upper_density hα ⟨G, hu⟩⟩

/-- **Sanity check.** The hypotheses are not vacuous: against the finite-error generator the
adversary's target is a member of the collection, the enumeration lists it, and the generator
there has no wrong step. -/
theorem sanity_adversary_target :
    advLanguage finiteErrorGenerator ∈ supersetsOfPowers ∧
      IsEnumeration (advLanguage finiteErrorGenerator) (advEnum finiteErrorGenerator) ∧
      ∀ t, Correct (advLanguage finiteErrorGenerator) (advEnum finiteErrorGenerator)
        finiteErrorGenerator t :=
  ⟨advLanguage_mem _, advEnum_isEnumeration _,
    fun t => finiteErrorGenerator_correct (advLanguage_mem _) _ t⟩

/-! ### Theorem 1.5, stated -/

/-- **Theorem 1.5 (open).** For every breadth `α ∈ [0, 1/2]` and rate `β ∈ (0, 1]` there is a
collection `C` over a countable universe, with an ordering `rank` of the universe, that is
`β`-generatable with lower density `α`, is not `β'`-generatable for any `β' < β` (whatever the
breadth), and is not `γ`-generatable with upper density `α' > α` for any `γ ≤ 1`.

Status: **stated, open.** The proof of the paper needs two ingredients that are not yet in Lean.
First, the tree collection `C_{β,α}` with bins of `q_i + 1` strings (Lemmas 3.8 to 3.10), a
variant of the collection of Theorem 1.2. Second, an ordering of the universe built from a
partition of `ℕ` into sets of upper and lower density `2α`, `0` and `1 - 2α`, in which two strings
may share a rank. The definitions of this file already allow non-injective `rank`.

The clause `(rank '' K).Infinite` rules out a degenerate order. If a language had finitely many
ranks, the `n`th string of `K` would be undefined for large `n` and every upper density would be
`0`. In the paper's ordering the ranks of each language fill `ℕ`. -/
def BreadthHierarchy : Prop :=
  ∀ α : ℝ, 0 ≤ α → α ≤ 1 / 2 → ∀ β : ℝ, 0 < β → β ≤ 1 →
    ∃ (U : Type) (C : Set (Set U)) (rank : U → ℕ), (∀ K ∈ C, (rank '' K).Infinite) ∧
      BetaGeneratableWithLower C rank β α ∧
      (∀ β' : ℝ, β' < β → ¬ BetaGeneratable C β') ∧
      (∀ α' γ : ℝ, α < α' → γ ≤ 1 → ¬ BetaGeneratableWithUpper C rank γ α')

end LeanInterp.HallucinationRates
