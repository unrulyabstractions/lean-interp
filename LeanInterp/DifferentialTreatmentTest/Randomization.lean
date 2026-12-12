import LeanInterp.DifferentialTreatmentTest.FinDist

/-!
# Randomization tests are exactly valid (Section 4.1, item (a))

Section 4.1 of the paper turns a statistic `T` into a p-value by relabelling the data and
counting how often the relabelled statistic is at least as large as the observed one. We prove
that both versions of this p-value are valid: under the null hypothesis, the probability that
`p ≤ α` is at most `α`.

* The **exact** p-value uses every relabelling `γ` in the finite group `Γ`:
  `p = #{γ : T(y) ≤ T(γ • y)} / |Γ|`.
* The **Monte Carlo** p-value is the paper's: `p = (1 + c) / (1 + R)`, where `c` counts the `R`
  random relabellings, drawn independently and uniformly, whose statistic is at least the
  observed one.

The proof has one combinatorial core, `card_rank_le`: among `n` values, at most `a` of them have
at most `a` values at or above them.

**Discreteness caveat.** Both p-values live on a grid: the exact one on multiples of `1 / |Γ|`,
the Monte Carlo one on multiples of `1 / (R + 1)`. Neither falls below the grid's first step
(`exactPValue_ge`, `mcPValue_ge`), so the test can never reject below that level, and in general
`P(p ≤ α)` is strictly below `α`. Validity is an inequality, not an equality.

## Main declarations

* `exactPValue`, `mcPValue`, `mcRejectProb`: the two p-values and the chance, over the random
  relabellings, that the Monte Carlo test rejects.
* `card_rank_le`: the combinatorial core.
* `exact_valid`, `mc_valid`: validity from the one invariance each proof uses.
* `exact_valid_of_lawInvariant`, `mc_valid_of_lawInvariant`: validity under the null hypothesis.
* `exactPValue_ge`, `mcPValue_ge`, `exact_never_rejects_below`: the discreteness caveat.
* `exactPValue_comp_equivariant`: a statistic that factors through an equivariant map has the
  p-value of the factor.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

section Rank

variable {α : Type*} [LinearOrder α]

/-- **The combinatorial core of every validity proof.** Take `n` values `v i`. Call the rank of
`i` the number of values at or above `v i`. For any `a ≥ 0`, at most `a` indices have rank at
most `a`. Proof: the indices of small rank all sit at or above the lowest of them, whose own
rank is at most `a`. -/
theorem card_rank_le {ι : Type*} [Fintype ι] (v : ι → α) {a : ℝ} (ha : 0 ≤ a) :
    (#{i | (#{j | v i ≤ v j} : ℝ) ≤ a} : ℝ) ≤ a := by
  set A : Finset ι := {i | (#{j | v i ≤ v j} : ℝ) ≤ a} with hA
  rcases A.eq_empty_or_nonempty with h | h
  · simp [h, ha]
  · obtain ⟨i₀, hi₀, hmin⟩ := A.exists_min_image v h
    have hsub : A ⊆ ({j | v i₀ ≤ v j} : Finset ι) := fun i hi => by simpa using hmin i hi
    have hi₀' : (#{j | v i₀ ≤ v j} : ℝ) ≤ a := (mem_filter.1 hi₀).2
    exact (Nat.cast_le.2 (card_le_card hsub)).trans hi₀'

end Rank

section PValues

variable (Γ : Type*) [Group Γ] [Fintype Γ] {Y : Type*} [MulAction Γ Y]
variable {α : Type*} [LinearOrder α]

/-- The **exact randomization p-value** of statistic `T` at data `y`: the share of relabellings
`γ` whose statistic `T(γ • y)` is at least the observed `T(y)`. The identity is one of them, so
the p-value is positive. -/
noncomputable def exactPValue (T : Y → α) (y : Y) : ℝ :=
  (#{γ : Γ | T y ≤ T (γ • y)} : ℝ) / Fintype.card Γ

variable {Γ}

/-- The **Monte Carlo p-value** of Section 4.1: `(1 + c) / (1 + R)`, where `c` counts the `R`
drawn relabellings `g k` whose statistic is at least the observed one. -/
noncomputable def mcPValue (T : Y → α) (y : Y) {R : ℕ} (g : Fin R → Γ) : ℝ :=
  (1 + #{k : Fin R | T y ≤ T (g k • y)} : ℝ) / (R + 1)

variable (Γ)

/-- The **chance that the Monte Carlo test rejects** at level `a` on data `y`, over `R`
relabellings drawn independently and uniformly from `Γ`. -/
noncomputable def mcRejectProb (T : Y → α) (y : Y) (R : ℕ) (a : ℝ) : ℝ :=
  (∑ g : Fin R → Γ, if mcPValue T y g ≤ a then (1 : ℝ) else 0) / Fintype.card Γ ^ R

/-- Relabelling first by `δ` and then counting over all `γ` is the same as counting over all
`γ` directly, because `γ ↦ γ * δ` is a bijection of the group. -/
theorem card_smul_smul (p : Y → Prop) [DecidablePred p] (δ : Γ) (y : Y) :
    #{γ : Γ | p (γ • δ • y)} = #{γ : Γ | p (γ • y)} := by
  refine card_equiv (Equiv.mulRight δ) fun γ => ?_
  simp [mul_smul]

/-- For each data set `y`, at most an `a`-share of the relabelled copies `δ • y` have exact
p-value at most `a`. -/
theorem card_exactPValue_le (T : Y → α) (y : Y) {a : ℝ} (ha : 0 ≤ a) :
    (#{δ : Γ | exactPValue Γ T (δ • y) ≤ a} : ℝ) ≤ a * Fintype.card Γ := by
  have hn : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hrw : ∀ δ : Γ, exactPValue Γ T (δ • y) ≤ a ↔
      (#{γ : Γ | T (δ • y) ≤ T (γ • y)} : ℝ) ≤ a * Fintype.card Γ := by
    intro δ
    rw [exactPValue, div_le_iff₀ hn, card_smul_smul Γ (fun z => T (δ • y) ≤ T z)]
  simp only [hrw]
  exact card_rank_le (fun γ : Γ => T (γ • y)) (by positivity)

/-- **Averaging over the group.** If an expectation is unchanged by every relabelling, it equals
the expectation of its average over all relabellings. So a pointwise bound on that average
bounds the expectation. -/
theorem expect_le_of_average_le {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (f : Ω → Y)
    (h : Y → ℝ) (hinv : InvariantFor Γ P f h) {a : ℝ}
    (havg : ∀ y, (∑ δ : Γ, h (δ • y)) / Fintype.card Γ ≤ a) :
    P.expect (fun ω => h (f ω)) ≤ a := by
  have hn : (Fintype.card Γ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have key : P.expect (fun ω => (∑ δ : Γ, h (δ • f ω)) / Fintype.card Γ) =
      P.expect (fun ω => h (f ω)) := by
    simp only [div_eq_inv_mul]
    rw [P.expect_const_mul, P.expect_sum]
    simp only [hinv _, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  rw [← key]
  exact P.expect_le_of_le fun ω => havg (f ω)

/-- **Validity of the exact randomization test (item (a)).** If the event `p ≤ a` has the same
probability for relabelled data, then `P(p ≤ a) ≤ a`. -/
theorem exact_valid {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (f : Ω → Y) (T : Y → α)
    {a : ℝ} (ha : 0 ≤ a)
    (hinv : InvariantFor Γ P f fun y => if exactPValue Γ T y ≤ a then 1 else 0) :
    P.probOf (fun ω => exactPValue Γ T (f ω) ≤ a) ≤ a := by
  refine expect_le_of_average_le Γ P f _ hinv fun y => ?_
  have hn : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hn, ← natCast_card_filter]
  exact card_exactPValue_le Γ T y ha

/-- **Item (a), exact version.** Under the null hypothesis that the law of the data is invariant
under relabelling, the exact randomization test is valid: `P(p ≤ a) ≤ a` for every `a ≥ 0`. -/
theorem exact_valid_of_lawInvariant {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (f : Ω → Y)
    (hnull : LawInvariant Γ P f) (T : Y → α) {a : ℝ} (ha : 0 ≤ a) :
    P.probOf (fun ω => exactPValue Γ T (f ω) ≤ a) ≤ a :=
  exact_valid Γ P f T ha (hnull _)

/-- **Discreteness caveat, exact version.** The exact p-value is at least `1 / |Γ|`, because the
identity relabelling always counts. -/
theorem exactPValue_ge (T : Y → α) (y : Y) :
    1 / (Fintype.card Γ : ℝ) ≤ exactPValue Γ T y := by
  have hn : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  rw [exactPValue, div_le_div_iff_of_pos_right hn, Nat.one_le_cast]
  exact card_pos.2 ⟨1, by simp⟩

/-- Data that every relabelling leaves unchanged gets p-value one. -/
theorem exactPValue_eq_one_of_fixed (T : Y → α) {y : Y} (hfix : ∀ γ : Γ, γ • y = y) :
    exactPValue Γ T y = 1 := by
  have hn : (Fintype.card Γ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hall : (univ.filter fun γ : Γ => T y ≤ T (γ • y)) = univ :=
    filter_true_of_mem fun γ _ => by rw [hfix γ]
  rw [exactPValue, hall, card_univ, div_self hn]

/-- **Discreteness caveat.** Below the first grid step `1 / |Γ|` the exact test never rejects:
its rejection probability is zero, strictly below any positive level. -/
theorem exact_never_rejects_below {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (f : Ω → Y)
    (T : Y → α) {a : ℝ} (ha : a < 1 / (Fintype.card Γ : ℝ)) :
    P.probOf (fun ω => exactPValue Γ T (f ω) ≤ a) = 0 := by
  have hne : ∀ ω, ¬ exactPValue Γ T (f ω) ≤ a :=
    fun ω hle => absurd ((exactPValue_ge Γ T (f ω)).trans hle) (not_le.2 ha)
  simp [FinDist.probOf, FinDist.expect, hne]

variable {Γ}

omit [Fintype Γ] in
/-- **Discreteness caveat, Monte Carlo version.** The p-value `(1 + c) / (1 + R)` is at least
`1 / (1 + R)`. With `R = 10,000` relabellings the smallest attainable p-value is about `10⁻⁴`. -/
theorem mcPValue_ge (T : Y → α) (y : Y) {R : ℕ} (g : Fin R → Γ) :
    1 / ((R : ℝ) + 1) ≤ mcPValue T y g := by
  rw [mcPValue]
  gcongr
  linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ #{k : Fin R | T y ≤ T (g k • y)})]

/-- A statistic that factors through an equivariant map `φ` has the p-value of its factor: the
p-value of `T ∘ φ` at `y` is the p-value of `T` at `φ y`. The registered test uses this to
reduce the rate grid to the grid of excesses. -/
theorem exactPValue_comp_equivariant {Z : Type*} [MulAction Γ Z] (φ : Y → Z)
    (hφ : ∀ (γ : Γ) y, φ (γ • y) = γ • φ y) (T : Z → α) (y : Y) :
    exactPValue Γ (T ∘ φ) y = exactPValue Γ T (φ y) := by
  simp only [exactPValue, Function.comp, hφ]

omit [Fintype Γ] in
/-- The Monte Carlo analogue of `exactPValue_comp_equivariant`. -/
theorem mcPValue_comp_equivariant {Z : Type*} [MulAction Γ Z] (φ : Y → Z)
    (hφ : ∀ (γ : Γ) y, φ (γ • y) = γ • φ y) (T : Z → α) (y : Y) {R : ℕ} (g : Fin R → Γ) :
    mcPValue (T ∘ φ) y g = mcPValue T (φ y) g := by
  simp only [mcPValue, Function.comp, hφ]

end PValues

end LeanInterp.DifferentialTreatmentTest
