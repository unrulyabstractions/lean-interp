import LeanInterp.HallucinationRates.Basic

/-!
# Breadth of generation

Paper: Panigrahi, Wei and Zhang (arXiv 2607.23361), Section 2.2, after Kleinberg and Wei.

**Plain intuition.** Correct output is not enough: a generator that names only one string out of
a million in the target language is not very useful. The **breadth** of a generator measures
which fraction of the target language it actually names. To say "fraction" of an infinite set,
the strings are put in a fixed order, and we look at the share of the first `n` strings of the
target that the generator ever outputs. The **upper density** is the largest long-run share and
the **lower density** is the smallest.

## Ordering of the universe

The paper fixes a linear order on the universe. In Theorem 1.5 it uses a map `f : U → ℕ` that is
not injective (two strings with the same `f`-value are never compared), and it argues about the
density of `f (O)` in `f (K)`. We model an order by such a map `rank : U → ℕ` and measure the
density of `rank '' L` among the first `n` elements of `rank '' K`. For an injective `rank` this
is exactly the paper's definition.

## Main declarations

* `outputSet G e`: the set `O(E, G)` of strings the generator ever outputs.
* `densityCount rank L K n`: how many of the first `n` strings of `K` lie in `L`.
* `upperDensity`, `lowerDensity`: the `limsup` and `liminf` of the share (Section 2.2).
* `Generator.UpperDensityAtLeast`, `Generator.LowerDensityAtLeast`: Definition 2.3.
* `BetaGeneratableWithUpper`, `BetaGeneratableWithLower`: `β`-generatable with breadth `α`.
* `Generator.LowerDensityAtLeast.upper`: lower density `α` implies upper density `α`.
-/

open Filter

namespace LeanInterp.HallucinationRates

variable {U : Type*}

/-- The set `O(E, G) = {z₁, z₂, …}` of strings that the generator ever outputs on the
enumeration `e` (Section 2.2). -/
def outputSet (G : Generator U) (e : ℕ → U) : Set U := {x | ∃ t, 1 ≤ t ∧ G.outputAt e t = x}

/-- **Counting the first `n` strings.** Among the `n` strings of `K` that come first in the order
`rank`, how many lie in `L`. Formally, the `i`-th smallest value of `rank '' K` is tested for
membership in `rank '' L`. -/
noncomputable def densityCount (rank : U → ℕ) (L K : Set U) (n : ℕ) : ℕ := by
  classical exact
    ((Finset.range n).filter fun i => Nat.nth (· ∈ rank '' K) i ∈ rank '' L).card

/-- The share `|L ∩ {ℓ'₁, …, ℓ'ₙ}| / n` of the first `n` strings of `K` that lie in `L`. -/
noncomputable def densityRatio (rank : U → ℕ) (L K : Set U) (n : ℕ) : ℝ :=
  (densityCount rank L K n : ℝ) / n

/-- The **upper density** of `L` in `K` (the paper's `μ_up(L, K)`): the `limsup` of the share. -/
noncomputable def upperDensity (rank : U → ℕ) (L K : Set U) : ℝ :=
  limsup (densityRatio rank L K) atTop

/-- The **lower density** of `L` in `K` (the paper's `μ_low(L, K)`): the `liminf` of the share. -/
noncomputable def lowerDensity (rank : U → ℕ) (L K : Set U) : ℝ :=
  liminf (densityRatio rank L K) atTop

/-- The count never exceeds `n`. -/
theorem densityCount_le (rank : U → ℕ) (L K : Set U) (n : ℕ) : densityCount rank L K n ≤ n := by
  classical
  unfold densityCount
  calc _ ≤ (Finset.range n).card := Finset.card_filter_le _ _
    _ = n := Finset.card_range n

/-- The share is nonnegative. -/
theorem densityRatio_nonneg (rank : U → ℕ) (L K : Set U) (n : ℕ) :
    0 ≤ densityRatio rank L K n := by
  unfold densityRatio; positivity

/-- The share is at most `1`. -/
theorem densityRatio_le_one (rank : U → ℕ) (L K : Set U) (n : ℕ) :
    densityRatio rank L K n ≤ 1 := by
  unfold densityRatio
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [div_le_one (by exact_mod_cast hn)]
    exact_mod_cast densityCount_le rank L K n

/-- The shares form a bounded sequence, so `limsup` and `liminf` are the honest ones. -/
theorem isBoundedUnder_densityRatio (rank : U → ℕ) (L K : Set U) :
    IsBoundedUnder (· ≤ ·) atTop (densityRatio rank L K) :=
  isBoundedUnder_of ⟨1, fun n => densityRatio_le_one rank L K n⟩

/-- The shares are bounded below as well. -/
theorem isBoundedUnder_ge_densityRatio (rank : U → ℕ) (L K : Set U) :
    IsBoundedUnder (· ≥ ·) atTop (densityRatio rank L K) :=
  isBoundedUnder_of ⟨0, fun n => densityRatio_nonneg rank L K n⟩

/-- Upper density is nonnegative. -/
theorem upperDensity_nonneg (rank : U → ℕ) (L K : Set U) : 0 ≤ upperDensity rank L K :=
  le_limsup_of_frequently_le
    (Eventually.of_forall fun n => densityRatio_nonneg rank L K n).frequently
    (isBoundedUnder_densityRatio rank L K)

/-- Lower density is at most upper density. -/
theorem lowerDensity_le_upperDensity (rank : U → ℕ) (L K : Set U) :
    lowerDensity rank L K ≤ upperDensity rank L K :=
  liminf_le_limsup (isBoundedUnder_densityRatio rank L K) (isBoundedUnder_ge_densityRatio rank L K)

/-- **Upper density at most `a`, unfolded.** If the share is eventually below every `a + ε`, the
upper density is at most `a`. -/
theorem upperDensity_le_of_eventually (rank : U → ℕ) (L K : Set U) {a : ℝ}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, densityRatio rank L K n ≤ a + ε) :
    upperDensity rank L K ≤ a := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  exact limsup_le_of_le (isBoundedUnder_ge_densityRatio rank L K).isCoboundedUnder_le
    (h ε hε)

/-! ### Generation with breadth -/

/-- `G` **generates with upper density `α`** (Definition 2.3): for every target `K ∈ C` and every
enumeration, the output set has upper density at least `α` in `K`. -/
def Generator.UpperDensityAtLeast (G : Generator U) (C : Set (Set U)) (rank : U → ℕ) (α : ℝ) :
    Prop :=
  ∀ K ∈ C, ∀ e, IsEnumeration K e → α ≤ upperDensity rank (outputSet G e) K

/-- `G` **generates with lower density `α`** (Definition 2.3). -/
def Generator.LowerDensityAtLeast (G : Generator U) (C : Set (Set U)) (rank : U → ℕ) (α : ℝ) :
    Prop :=
  ∀ K ∈ C, ∀ e, IsEnumeration K e → α ≤ lowerDensity rank (outputSet G e) K

/-- Lower density `α` implies upper density `α`. -/
theorem Generator.LowerDensityAtLeast.upper {G : Generator U} {C : Set (Set U)}
    {rank : U → ℕ} {α : ℝ} (h : G.LowerDensityAtLeast C rank α) :
    G.UpperDensityAtLeast C rank α :=
  fun K hK e he => (h K hK e he).trans (lowerDensity_le_upperDensity _ _ _)

/-- `C` is **`β`-generatable with upper density `α`**: one generator `β`-generates `C` and also
generates with upper density `α`. -/
def BetaGeneratableWithUpper (C : Set (Set U)) (rank : U → ℕ) (β α : ℝ) : Prop :=
  ∃ G : Generator U, G.RateAtMost C β ∧ G.UpperDensityAtLeast C rank α

/-- `C` is **`β`-generatable with lower density `α`**. -/
def BetaGeneratableWithLower (C : Set (Set U)) (rank : U → ℕ) (β α : ℝ) : Prop :=
  ∃ G : Generator U, G.RateAtMost C β ∧ G.LowerDensityAtLeast C rank α

/-- Lower density `α` implies upper density `α` for `β`-generation. -/
theorem BetaGeneratableWithLower.upper {C : Set (Set U)} {rank : U → ℕ} {β α : ℝ}
    (h : BetaGeneratableWithLower C rank β α) : BetaGeneratableWithUpper C rank β α := by
  obtain ⟨G, hr, hl⟩ := h
  exact ⟨G, hr, hl.upper⟩

/-- Every generator generates with density `0`, so breadth `0` is no restriction. -/
theorem Generator.upperDensityAtLeast_zero (G : Generator U) (C : Set (Set U)) (rank : U → ℕ) :
    G.UpperDensityAtLeast C rank 0 :=
  fun _ _ _ _ => upperDensity_nonneg _ _ _

/-! ### Sanity checks -/

/-- Sanity check: with the identity order, the whole of `ℕ` has density `1` in itself, so the
density notion is not constantly `0`. -/
theorem upperDensity_self_nat : upperDensity (id : ℕ → ℕ) Set.univ Set.univ = 1 := by
  have hcount : ∀ n, densityCount (id : ℕ → ℕ) Set.univ Set.univ n = n := by
    intro n
    classical
    unfold densityCount
    simp
  have hratio : ∀ n, 1 ≤ n → densityRatio (id : ℕ → ℕ) Set.univ Set.univ n = 1 := by
    intro n hn
    unfold densityRatio
    rw [hcount, div_self (by exact_mod_cast (by omega : n ≠ 0))]
  have : densityRatio (id : ℕ → ℕ) Set.univ Set.univ =ᶠ[atTop] fun _ => (1 : ℝ) :=
    eventually_atTop.2 ⟨1, hratio⟩
  unfold upperDensity
  rw [limsup_congr this, limsup_const]

end LeanInterp.HallucinationRates
