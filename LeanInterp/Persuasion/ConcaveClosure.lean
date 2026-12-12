import LeanInterp.Persuasion.Game

/-!
# The concave closure and Corollary 2 (Kamenica and Gentzkow 2011, Section I.B)

The paper defines the **concave closure** of `v̂` as

`V(μ) = sup {z | (μ, z) ∈ co(v̂)}`,

where `co(v̂)` is the convex hull of the graph of `v̂` over the beliefs. A point `(μ, z)` lies in
this hull exactly when some Bayes-plausible distribution of posteriors `τ` with mean `μ` has
`E_τ v̂ = z` (`mem_convexHull_graphOn_iff`). With Proposition 1 this gives **Corollary 2**: the
value of an optimal signal is `V(μ₀)`, and Sender benefits from persuasion if and only if
`V(μ₀) > v̂(μ₀)`.

The paper also notes that `V` is concave and is the smallest concave function above `v̂`. We prove
both (`concaveOn_concaveClosure`, `le_concaveClosure`, `concaveClosure_le`).

We state "the value of an optimal signal is `V(μ₀)`" as: `V(μ₀)` is the least upper bound of the
values of signals (`Game.isLUB_signalValues`). The paper argues that the bound is attained,
because `v̂` is upper semicontinuous. We prove attainment for threshold receivers
(`Threshold.lean`) and list the general case as open (`Game.OptimalSignalExists`).

## Main declarations

* `concaveClosure`: the paper's `V`, defined through the convex hull of the graph.
* `mem_convexHull_graphOn_iff`: points of the hull are pairs `(mean τ, E_τ f)`.
* `le_concaveClosure`, `concaveClosure_le`, `concaveOn_concaveClosure`: `V` is the smallest
  concave majorant of `f`.
* `concaveClosure_congr`: `V` depends only on the values of `f` on beliefs.
* `Game.isLUB_signalValues`, `Game.signalValue_le_concaveClosure`,
  `Game.benefits_iff_lt_concaveClosure`: Corollary 2.
-/

namespace LeanInterp.Persuasion

open Finset

universe u

section

variable {Ω : Type u} [Fintype Ω]

/-- **The concave closure** `V(μ) = sup {z | (μ, z) ∈ co(f)}` of a function `f` on beliefs
(Section I.B). Here `co(f)` is the convex hull of the graph of `f` over the set of beliefs. If the
set is empty or unbounded, Lean's `sSup` returns `0`; for a bounded `f` and a belief `μ` neither
happens. -/
noncomputable def concaveClosure (f : (Ω → ℝ) → ℝ) (μ : Ω → ℝ) : ℝ :=
  sSup {z | (μ, z) ∈ convexHull ℝ ((beliefs Ω).graphOn f)}

/-- **Points of the convex hull of the graph.** `(μ, z)` lies in `co(f)` if and only if some
distribution of posteriors that is Bayes plausible for `μ` has `E_τ f = z`. This is the
observation behind the paper's remark that `co(v̂)` is the set of `(μ, z)` such that, with prior
`μ`, some signal has value `z`. -/
theorem mem_convexHull_graphOn_iff (f : (Ω → ℝ) → ℝ) (μ : Ω → ℝ) (z : ℝ) :
    (μ, z) ∈ convexHull ℝ ((beliefs Ω).graphOn f) ↔
      ∃ τ : PosteriorDist Ω, BayesPlausible μ τ ∧ expect τ f = z := by
  constructor
  · rw [mem_convexHull_iff_exists_fintype]
    rintro ⟨ι, _, w, q, hw, hsum, hq, hx⟩
    have hgraph : ∀ i, IsBelief (q i).1 ∧ f (q i).1 = (q i).2 := fun i => Set.mem_graphOn.1 (hq i)
    refine ⟨ofFamily univ w (fun i => (q i).1),
      ⟨isDistOfPosteriors_ofFamily _ _ _ (fun i _ => hw i) hsum fun i _ _ => (hgraph i).1, ?_⟩,
      ?_⟩
    · rw [mean_ofFamily]
      simpa only [Prod.fst_sum, Prod.smul_fst] using congrArg Prod.fst hx
    · rw [expect_ofFamily]
      have h2 := congrArg Prod.snd hx
      simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at h2
      rw [← h2]
      exact sum_congr rfl fun i _ => by rw [(hgraph i).2]
  · rintro ⟨τ, ⟨hτ, hmean⟩, hz⟩
    have hm := hτ.mass
    rw [expect_eq_sum] at hm
    simp only [mul_one] at hm
    have hgraph : ∀ ν ∈ τ.support, (ν, f ν) ∈ (beliefs Ω).graphOn f := fun ν hν =>
      Set.mem_graphOn.2 ⟨hτ.support_isBelief ν hν, rfl⟩
    have hmem := τ.support.centerMass_mem_convexHull (fun ν _ => hτ.nonneg ν) (hm ▸ one_pos)
      hgraph
    rw [Finset.centerMass_eq_of_sum_1 _ _ hm] at hmem
    convert hmem using 1
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, Prod.smul_fst]
      rw [← mean_eq_sum, hmean]
    · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
      rw [← expect_eq_sum, hz]

/-- The set whose supremum defines `V(μ)`, rewritten through Bayes-plausible distributions. -/
theorem setOf_mem_convexHull_graphOn (f : (Ω → ℝ) → ℝ) (μ : Ω → ℝ) :
    {z | (μ, z) ∈ convexHull ℝ ((beliefs Ω).graphOn f)}
      = {z | ∃ τ : PosteriorDist Ω, BayesPlausible μ τ ∧ expect τ f = z} := by
  ext z
  exact mem_convexHull_graphOn_iff f μ z

/-- The concave closure as a supremum over Bayes-plausible distributions of posteriors. -/
theorem concaveClosure_eq_sSup (f : (Ω → ℝ) → ℝ) (μ : Ω → ℝ) :
    concaveClosure f μ = sSup {z | ∃ τ : PosteriorDist Ω, BayesPlausible μ τ ∧ expect τ f = z} := by
  rw [concaveClosure, setOf_mem_convexHull_graphOn]

/-- Two functions that agree on beliefs have the same expectation under a distribution of
posteriors. -/
theorem expect_congr {τ : PosteriorDist Ω} (hτ : IsDistOfPosteriors τ) {f g : (Ω → ℝ) → ℝ}
    (hfg : ∀ ν, IsBelief ν → f ν = g ν) : expect τ f = expect τ g := by
  rw [expect_eq_sum, expect_eq_sum]
  exact sum_congr rfl fun ν hν => by rw [hfg ν (hτ.support_isBelief ν hν)]

/-- The concave closure depends only on the values of `f` on beliefs. -/
theorem concaveClosure_congr {f g : (Ω → ℝ) → ℝ} (hfg : ∀ ν, IsBelief ν → f ν = g ν)
    (μ : Ω → ℝ) : concaveClosure f μ = concaveClosure g μ := by
  rw [concaveClosure_eq_sSup, concaveClosure_eq_sSup]
  congr 1
  ext z
  constructor <;> rintro ⟨τ, hτ, rfl⟩
  · exact ⟨τ, hτ, (expect_congr hτ.1 hfg).symm⟩
  · exact ⟨τ, hτ, expect_congr hτ.1 hfg⟩

/-- An expectation under a distribution of posteriors is at most any bound of `f` on beliefs. -/
theorem expect_le_of_le {τ : PosteriorDist Ω} (hτ : IsDistOfPosteriors τ) {f : (Ω → ℝ) → ℝ}
    {M : ℝ} (hf : ∀ ν, IsBelief ν → f ν ≤ M) : expect τ f ≤ M := by
  have hm := hτ.mass
  rw [expect_eq_sum] at hm ⊢
  calc ∑ ν ∈ τ.support, τ ν * f ν ≤ ∑ ν ∈ τ.support, τ ν * M :=
        sum_le_sum fun ν hν => mul_le_mul_of_nonneg_left (hf ν (hτ.support_isBelief ν hν))
          (hτ.nonneg ν)
    _ = M := by rw [← sum_mul]; simpa only [mul_one, one_mul] using congrArg (· * M) hm

/-- A belief puts all its weight on itself: the point mass is Bayes plausible. -/
theorem bayesPlausible_single {μ : Ω → ℝ} (hμ : IsBelief μ) :
    BayesPlausible μ (Finsupp.single μ 1) := by
  refine ⟨⟨fun ν => ?_, fun ν hν => ?_, ?_⟩, ?_⟩
  · rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  · rw [Finsupp.support_single _ one_ne_zero, mem_singleton] at hν
    exact hν ▸ hμ
  · simp only [expect, Finsupp.linearCombination_single, smul_eq_mul, mul_one]
  · simp only [mean, Finsupp.linearCombination_single, id, one_smul]

/-- The set whose supremum is `V(μ)` is nonempty at a belief and bounded when `f` is. -/
theorem bddAbove_closureSet {f : (Ω → ℝ) → ℝ} {M : ℝ} (hf : ∀ ν, IsBelief ν → f ν ≤ M)
    (μ : Ω → ℝ) :
    BddAbove {z | ∃ τ : PosteriorDist Ω, BayesPlausible μ τ ∧ expect τ f = z} := by
  refine ⟨M, ?_⟩
  rintro z ⟨τ, hτ, rfl⟩
  exact expect_le_of_le hτ.1 hf

/-- Every Bayes-plausible `τ` gives a lower bound `E_τ f ≤ V(μ)`. -/
theorem expect_le_concaveClosure {f : (Ω → ℝ) → ℝ} {M : ℝ} (hf : ∀ ν, IsBelief ν → f ν ≤ M)
    {μ : Ω → ℝ} {τ : PosteriorDist Ω} (hτ : BayesPlausible μ τ) :
    expect τ f ≤ concaveClosure f μ := by
  rw [concaveClosure_eq_sSup]
  exact le_csSup (bddAbove_closureSet hf μ) ⟨τ, hτ, rfl⟩

/-- **`V` lies above `f`** at every belief. -/
theorem le_concaveClosure {f : (Ω → ℝ) → ℝ} {M : ℝ} (hf : ∀ ν, IsBelief ν → f ν ≤ M)
    {μ : Ω → ℝ} (hμ : IsBelief μ) : f μ ≤ concaveClosure f μ := by
  have h := expect_le_concaveClosure hf (bayesPlausible_single hμ)
  simpa only [expect, Finsupp.linearCombination_single, smul_eq_mul, one_mul] using h

/-- **`V` is below every concave majorant.** If `g` is concave on the beliefs and `f ≤ g` there,
then `V ≤ g` at every belief. The proof is Jensen's inequality for `g`. -/
theorem concaveClosure_le {f g : (Ω → ℝ) → ℝ} (hg : ConcaveOn ℝ (beliefs Ω) g)
    (hfg : ∀ ν, IsBelief ν → f ν ≤ g ν) {μ : Ω → ℝ} (hμ : IsBelief μ) :
    concaveClosure f μ ≤ g μ := by
  rw [concaveClosure_eq_sSup]
  refine csSup_le ⟨f μ, Finsupp.single μ 1, bayesPlausible_single hμ, ?_⟩ ?_
  · simp only [expect, Finsupp.linearCombination_single, smul_eq_mul, one_mul]
  rintro z ⟨τ, ⟨hτ, hmean⟩, rfl⟩
  have hm := hτ.mass
  rw [expect_eq_sum] at hm
  simp only [mul_one] at hm
  have hjensen := hg.le_map_sum (t := τ.support) (w := fun ν => τ ν) (p := id)
    (fun ν _ => hτ.nonneg ν) hm fun ν hν => hτ.support_isBelief ν hν
  simp only [id] at hjensen
  rw [← mean_eq_sum, hmean] at hjensen
  rw [expect_eq_sum]
  refine le_trans (sum_le_sum fun ν hν => ?_) hjensen
  exact mul_le_mul_of_nonneg_left (hfg ν (hτ.support_isBelief ν hν)) (hτ.nonneg ν)

/-- A mixing bound for suprema: if `a x + b y ≤ c` for all `x ∈ s` and `y ∈ t`, with
`a + b = 1` and `a, b ≥ 0`, then `a sup s + b sup t ≤ c`. -/
theorem mix_csSup_le {s t : Set ℝ} (hs : s.Nonempty) (ht : t.Nonempty) {a b c : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1)
    (h : ∀ x ∈ s, ∀ y ∈ t, a * x + b * y ≤ c) : a * sSup s + b * sSup t ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨x, hx, hxε⟩ := exists_lt_of_lt_csSup hs (sub_lt_self (sSup s) hε)
  obtain ⟨y, hy, hyε⟩ := exists_lt_of_lt_csSup ht (sub_lt_self (sSup t) hε)
  have h1 : a * sSup s ≤ a * (x + ε) := mul_le_mul_of_nonneg_left (by linarith) ha
  have h2 : b * sSup t ≤ b * (y + ε) := mul_le_mul_of_nonneg_left (by linarith) hb
  have h3 := h x hx y hy
  nlinarith

/-- **`V` is concave** on the beliefs (Section I.B: "V is concave by construction"). Mixing two
Bayes-plausible distributions gives a Bayes-plausible distribution for the mixed prior. -/
theorem concaveOn_concaveClosure {f : (Ω → ℝ) → ℝ} {M : ℝ} (hf : ∀ ν, IsBelief ν → f ν ≤ M) :
    ConcaveOn ℝ (beliefs Ω) (concaveClosure f) := by
  refine ⟨convex_beliefs, fun μ hμ ν hν a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rw [concaveClosure, concaveClosure, concaveClosure]
  refine mix_csSup_le ?_ ?_ ha hb hab fun x hx y hy => ?_
  · exact ⟨f μ, (mem_convexHull_graphOn_iff f μ _).2 ⟨_, bayesPlausible_single hμ,
      by simp only [expect, Finsupp.linearCombination_single, smul_eq_mul, one_mul]⟩⟩
  · exact ⟨f ν, (mem_convexHull_graphOn_iff f ν _).2 ⟨_, bayesPlausible_single hν,
      by simp only [expect, Finsupp.linearCombination_single, smul_eq_mul, one_mul]⟩⟩
  · have hmix := (convex_convexHull ℝ ((beliefs Ω).graphOn f)) hx hy ha hb hab
    have hmem : (a • μ + b • ν, a * x + b * y) ∈ convexHull ℝ ((beliefs Ω).graphOn f) := by
      simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hmix
    refine le_csSup ?_ hmem
    rw [setOf_mem_convexHull_graphOn]
    exact bddAbove_closureSet hf (a • μ + b • ν)

/-! ### Corollary 2 -/

end

section Corollary2

namespace Game

variable {Ω A : Type} [Fintype Ω] [Fintype A] [Nonempty A] (G : Game Ω A) {μ₀ : Ω → ℝ}

/-- Sender's payoff at a belief is bounded by `∑_a ∑_ω |v(a, ω)|`. -/
theorem senderValue_le {μ : Ω → ℝ} (hμ : IsBelief μ) :
    G.senderValue μ ≤ ∑ a, ∑ ω, |G.v a ω| := by
  have hle1 : ∀ ω, μ ω ≤ 1 := fun ω => by
    rw [← hμ.2]
    exact single_le_sum (fun ω' _ => hμ.1 ω') (mem_univ ω)
  calc G.senderValue μ = ∑ ω, μ ω * G.v (G.chosenAction μ) ω := rfl
    _ ≤ ∑ ω, |G.v (G.chosenAction μ) ω| := sum_le_sum fun ω _ => by
        calc μ ω * G.v (G.chosenAction μ) ω ≤ μ ω * |G.v (G.chosenAction μ) ω| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (hμ.1 ω)
          _ ≤ 1 * |G.v (G.chosenAction μ) ω| := mul_le_mul_of_nonneg_right (hle1 ω) (abs_nonneg _)
          _ = |G.v (G.chosenAction μ) ω| := one_mul _
    _ ≤ ∑ a, ∑ ω, |G.v a ω| :=
        single_le_sum (f := fun a => ∑ ω, |G.v a ω|)
          (fun a _ => sum_nonneg fun ω _ => abs_nonneg _) (mem_univ _)

/-- Every signal's value is at most `V(μ₀)`. -/
theorem signalValue_le_concaveClosure (hμ : IsBelief μ₀) {S : Type} [Fintype S]
    (π : Signal Ω S) : G.signalValue μ₀ π ≤ concaveClosure G.senderValue μ₀ := by
  rw [G.signalValue_eq_expect hμ.1]
  exact expect_le_concaveClosure (fun ν hν => G.senderValue_le hν) (bayesPlausible_induced hμ)

/-- **Corollary 2, first part.** For an interior prior, `V(μ₀)` is the least upper bound of the
values of all signals: no signal does better, and signals come arbitrarily close. -/
theorem isLUB_signalValues (hμ₀ : IsInterior μ₀) :
    IsLUB {z | ∃ (S : Type) (_ : Fintype S) (π : Signal Ω S), G.signalValue μ₀ π = z}
      (concaveClosure G.senderValue μ₀) := by
  rw [G.signalValues_eq_bayesPlausible_expects hμ₀, concaveClosure_eq_sSup]
  exact isLUB_csSup ⟨_, _, bayesPlausible_single hμ₀.1, rfl⟩
    (bddAbove_closureSet (fun ν hν => G.senderValue_le hν) μ₀)

/-- **Corollary 2, second part.** For an interior prior, Sender benefits from persuasion if and
only if `V(μ₀) > v̂(μ₀)`. -/
theorem benefits_iff_lt_concaveClosure (hμ₀ : IsInterior μ₀) :
    G.BenefitsFromPersuasion μ₀ ↔ G.senderValue μ₀ < concaveClosure G.senderValue μ₀ := by
  constructor
  · rintro ⟨S, _, π, hπ⟩
    exact hπ.trans_le (G.signalValue_le_concaveClosure hμ₀.1 π)
  · intro h
    obtain ⟨z, ⟨S, _, π, rfl⟩, hz⟩ := (G.isLUB_signalValues hμ₀).exists_between h
    exact ⟨S, inferInstance, π, hz.1⟩

/-- **An optimal signal exists** (stated after Corollary 1): some signal has a value at least that
of every other signal. The paper derives this from the upper semicontinuity of `v̂`. We prove it
for threshold receivers (`thresholdGame_optimalSignalExists`); the general case is open here. -/
def OptimalSignalExists (μ₀ : Ω → ℝ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (π : Signal Ω S),
    ∀ (S' : Type) (_ : Fintype S') (π' : Signal Ω S'), G.signalValue μ₀ π' ≤ G.signalValue μ₀ π

end Game

end Corollary2

end LeanInterp.Persuasion
