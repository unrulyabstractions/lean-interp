import LeanInterp.SpectralIdentifiability.Perturbation

/-!
# Spectral identifiability: the deterministic core and event form of Theorems 6.1 and 6.8

Paper: Dhor and Chen, arXiv 2608.10172, Definition 3.3, Section 6 (Theorem 6.1, Lemmas 6.3 to 6.7,
Theorem 6.8). The sample-size thresholds and the rate `M^{-1/2}` are in `IdentifiabilityRate.lean`.

**Notation.** `A` is the `N × N` realisation to estimate. From `M` samples we form the empirical
second-moment matrix `Ĝ` of the lifted states and the empirical cross-moment matrix `Ĉ` of next
states against states; `G` and `C` are their population values, with `C = A G`. The estimate of
`A` is `Ĉ Ĝ⁻¹`. The matrix `G` is **bounded below by `η`** (`IsCoercive G η`) when
`η ‖v‖² ≤ Re ⟪v, G v⟫` for every `v`. We write `A = V D V⁻¹` with `D` diagonal; `κ₂(V)` is the
condition number `‖V‖ ‖V⁻¹‖` and `κ₀` bounds it; `Δ` is the least distance between two
eigenvalues of `A`. Norms of matrices are operator norms. The **spectral distance** is the
optimal matching distance of the eigenvalues: the least, over pairings of the eigenvalues of
`Â` with those of `A`, of the largest distance between paired eigenvalues.

**The argument.** The proof of Theorem 6.1 has three steps.
1. *Concentration* (Lemma 6.3). With high probability `Ĝ` and `Ĉ` are within
   `ε_M = c₃ L² √((N + log(1/δ)) / M)` of `G` and `C`. (Lemma 6.3 has a second-order term
   `(N + log(1/δ)) / M` that the paper absorbs into `c₃` for large `M`.)
2. *Least-squares stability* (Lemma 6.4). On that event `‖Ĉ Ĝ⁻¹ - A‖ ≤ (2/η) (1 + ‖A‖) ε_M`.
3. *Spectral perturbation* (Lemmas 6.5 and 6.7). An operator-norm bound on `Â - A` becomes a
   bound on the optimal matching of the eigenvalues.

Step 2 is proved in full (`leastSquares_stability`), and so is the Bauer–Fike half of step 3
(`bauerFike_eigenvalueTuple`). Mathlib lacks three classical results, which we state as named
hypotheses:
* `SubGaussianGramianConcentration` (Lemma 6.3): sub-Gaussian sample-covariance concentration.
  It covers `Ĝ`; the paper's bound for `Ĉ` uses matrix Bernstein instead. The theorems assume the
  joint conclusion for the sample at hand, `GramianEvent`, and do not derive it from this `def`.
* `MatchingUnderGap` (Lemma 6.5): Bauer–Fike puts each eigenvalue of `Â` within `κ₀ ‖Â - A‖` of
  some eigenvalue of `A`. Under a spectral gap this gives a pairing that is one to one. The
  proof needs the continuity of eigenvalues along `A + s (Â - A)`.
* `GapFreeMatching` (Lemma 6.7, Elsner–Bhatia): the matching bound with factor `2N - 1`.

Everything else is proved. This file proves the event inclusion. `IdentifiabilityRate.lean`
proves the threshold arithmetic.

We prove the bound for the estimator `Ĉ Ĝ⁻¹`, which ignores the controls (Section 6.4). The paper
passes to the full EDMDc estimator, which also fits the control matrix `B`, through a remainder
`R_M` that it absorbs into the constant (its equation (41)). We do not formalize that step.

## Main declarations

* `SpectrallyIdentifiable`: Definition 3.3.
* `SubGaussianGramianConcentration`, `GramianEvent`, `MatchingUnderGap`, `GapFreeMatching`: the
  open ingredients.
* `spectralDistance_le_of_close`, `spectralDistance_le_of_close_gapFree`: the deterministic core.
* `spectralDistance_bound_prob`, `spectralDistance_bound_prob_gapFree`: the event form.
-/

namespace LeanInterp.SpectralIdentifiability

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {N : ℕ}

/-! ## Definition 3.3 and the open ingredients -/

/-- **Spectral identifiability** (Definition 3.3). The estimators `Â_M` recover the spectrum of
`A` at rate `r(M)`: for every confidence level `δ` there are a constant `C` and a sample size
`M₀` beyond which the spectral distance (optimal matching of eigenvalues) exceeds `C r(M)` with
probability at most `δ`. -/
def SpectrallyIdentifiable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (estimator : ℕ → Ω → Matrix (Fin N) (Fin N) ℂ) (A : Matrix (Fin N) (Fin N) ℂ)
    (rate : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M →
    P {ω | C * rate M < spectralDistance (estimator M ω) A} ≤ ENNReal.ofReal δ

/-- **Sub-Gaussian Gramian concentration (Lemma 6.3, open).** Take `M` independent, identically
distributed random vectors `z_m` in `ℂᴺ` whose one-dimensional projections `Re ⟪w, z_m⟫`
(`‖w‖ = 1`) are sub-Gaussian with variance proxy `L²` (a sub-Gaussian bound on the moment
generating function forces mean zero). Let `G` be their second-moment matrix. For `0 < δ < 1/2`,
the empirical second-moment matrix is within
`c₃ L² (√((N + log(1/δ)) / M) + (N + log(1/δ)) / M)` of `G` except with probability `δ`.
Mathlib has sub-Gaussian scalars but not this matrix inequality (it needs a covering argument). -/
def SubGaussianGramianConcentration (c₃ : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N M : ℕ)
    (L δ : ℝ) (z : Fin M → Ω → EuclideanSpace ℂ (Fin N)) (G : Matrix (Fin N) (Fin N) ℂ),
    0 < M → 0 < δ → δ < 1 / 2 → (∀ m, Measurable (z m)) → iIndepFun z P →
    (∀ m m', IdentDistrib (z m) (z m') P P) →
    (∀ m (w : EuclideanSpace ℂ (Fin N)), ‖w‖ = 1 →
      HasSubgaussianMGF (fun ω => RCLike.re ⟪w, z m ω⟫_ℂ) (L ^ 2).toNNReal P) →
    (∀ m i j, ∫ ω, z m ω i * star (z m ω j) ∂P = G i j) →
    P {ω | c₃ * L ^ 2 * (√((N + Real.log (1 / δ)) / M) + (N + Real.log (1 / δ)) / M) <
      ‖(M : ℂ)⁻¹ • ∑ m, vecMulVec (WithLp.ofLp (z m ω)) (star (WithLp.ofLp (z m ω))) - G‖}
      ≤ ENNReal.ofReal δ

/-- **The concentration event** (the conclusion of Lemma 6.3 for the sample at hand). Except
with probability `δ`, both empirical Gramians are within `ε` of their population values. -/
def GramianEvent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G C : Matrix (Fin N) (Fin N) ℂ) (Ghat Chat : Ω → Matrix (Fin N) (Fin N) ℂ) (ε δ : ℝ) :
    Prop :=
  P {ω | ε < ‖Ghat ω - G‖ ∨ ε < ‖Chat ω - C‖} ≤ ENNReal.ofReal δ

/-- **Matching under a spectral gap (Lemma 6.5, open).** Let `A = V D V⁻¹` with `κ₂(V) ≤ κ₀`
and eigenvalues separated by `Δ > 0`. If `‖Â - A‖ ≤ Δ / (2κ₀)`, some permutation pairs the
eigenvalues of `Â` with those of `A` within `κ₀ ‖Â - A‖`. The paper's proof deforms `A` into `Â`
and uses that eigenvalues move continuously, which Mathlib does not provide. (The paper also
claims the permutation is unique; that part is false, see `not_matchingUnderGapUnique` in
`MatchingCounterexample.lean`.) -/
def MatchingUnderGap : Prop :=
  ∀ (N : ℕ) (A Ahat V : Matrix (Fin N) (Fin N) ℂ) (a ahat : Fin N → ℂ) (Δ κ₀ : ℝ),
    IsUnit V.det → A = V * diagonal a * V⁻¹ → conditionNumber V ≤ κ₀ → 0 < Δ →
    IsSeparated a Δ → ‖Ahat - A‖ ≤ Δ / (2 * κ₀) → IsEigenvalueTuple Ahat ahat →
    ∃ π : Equiv.Perm (Fin N), ∀ k, ‖ahat k - a (π k)‖ ≤ κ₀ * ‖Ahat - A‖

/-- **Gap-free optimal matching (Lemma 6.7, Elsner–Bhatia, open).** For `A = V D V⁻¹` with
`κ₂(V) ≤ κ₀` and any `Â`, the optimal matching distance of the spectra is at most
`(2N - 1) κ₀ ‖Â - A‖`. No separation is needed. The proof also rests on the continuity of
eigenvalues. -/
def GapFreeMatching : Prop :=
  ∀ (N : ℕ) (A Ahat V : Matrix (Fin N) (Fin N) ℂ) (a ahat : Fin N → ℂ) (κ₀ : ℝ),
    IsUnit V.det → A = V * diagonal a * V⁻¹ → conditionNumber V ≤ κ₀ →
    IsEigenvalueTuple Ahat ahat → matchingDistance ahat a ≤ (2 * N - 1) * κ₀ * ‖Ahat - A‖

/-! ## The deterministic core -/

/-- **The condition number is at least one** (for `N ≥ 1`): `1 = ‖V V⁻¹‖ ≤ ‖V‖ ‖V⁻¹‖`. -/
theorem one_le_conditionNumber [NeZero N] {V : Matrix (Fin N) (Fin N) ℂ} (hV : IsUnit V.det) :
    1 ≤ conditionNumber V := by
  have h := norm_mul_le V V⁻¹
  rwa [mul_nonsing_inv V hV, CStarRing.norm_one] at h

/-- The estimation error of `Ĉ Ĝ⁻¹` on the event where both Gramians are `ε`-close. -/
theorem estimator_error_le {A C G Chat Ghat : Matrix (Fin N) (Fin N) ℂ} {η ε : ℝ} (hη : 0 < η)
    (hG : IsCoercive G η) (hC : C = A * G) (hGc : ‖Ghat - G‖ ≤ ε) (hCc : ‖Chat - C‖ ≤ ε)
    (hεη : ε ≤ η / 2) : ‖Chat * Ghat⁻¹ - A‖ ≤ 2 / η * (1 + ‖A‖) * ε := by
  have h := (leastSquares_stability (Chat := Chat) hη hG hC (hGc.trans hεη)).2
  calc ‖Chat * Ghat⁻¹ - A‖ ≤ 2 / η * (‖Chat - C‖ + ‖A‖ * ‖Ghat - G‖) := h
    _ ≤ 2 / η * (ε + ‖A‖ * ε) := by gcongr
    _ = 2 / η * (1 + ‖A‖) * ε := by ring

/-- **Theorem 6.1 (i), deterministic core.** Assume the matching lemma. Let `A = V D V⁻¹` have
eigenvalues separated by `Δ`, let `G` be bounded below by `η`, and `C = A G`. If both Gramians
are within `ε ≤ η/2` and `κ₀ (2/η)(1 + ‖A‖) ε ≤ Δ/2`, the spectrum of `Ĉ Ĝ⁻¹` is within
`κ₀ (2/η)(1 + ‖A‖) ε` of that of `A` in the optimal matching distance. -/
theorem spectralDistance_le_of_close [NeZero N] (hMatch : MatchingUnderGap)
    {A V : Matrix (Fin N) (Fin N) ℂ} {a : Fin N → ℂ} {Δ κ₀ η ε : ℝ} (hV : IsUnit V.det)
    (hA : A = V * diagonal a * V⁻¹) (hκ : conditionNumber V ≤ κ₀) (hΔ : 0 < Δ)
    (hsep : IsSeparated a Δ) (hη : 0 < η) {C G Chat Ghat : Matrix (Fin N) (Fin N) ℂ}
    (hG : IsCoercive G η) (hC : C = A * G) (hGc : ‖Ghat - G‖ ≤ ε) (hCc : ‖Chat - C‖ ≤ ε)
    (hεη : ε ≤ η / 2) (hεΔ : κ₀ * (2 / η * (1 + ‖A‖) * ε) ≤ Δ / 2) :
    spectralDistance (Chat * Ghat⁻¹) A ≤ κ₀ * (2 / η * (1 + ‖A‖) * ε) := by
  have hκ₀ : 0 < κ₀ := zero_lt_one.trans_le ((one_le_conditionNumber hV).trans hκ)
  have herr := estimator_error_le hη hG hC hGc hCc hεη
  have hgap : ‖Chat * Ghat⁻¹ - A‖ ≤ Δ / (2 * κ₀) := by
    -- κ₀ · error ≤ κ₀ · (2/η)(1 + ‖A‖) ε ≤ Δ/2
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨ahat, hahat⟩ := exists_isEigenvalueTuple (Chat * Ghat⁻¹) (Fintype.card_fin N)
  obtain ⟨π, hπ⟩ := hMatch N A _ V a ahat Δ κ₀ hV hA hκ hΔ hsep hgap hahat
  have ha : IsEigenvalueTuple A a := hA ▸ isEigenvalueTuple_conj_diagonal hV a
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hGc
  have hbound0 : 0 ≤ κ₀ * (2 / η * (1 + ‖A‖) * ε) := by positivity
  rw [spectralDistance_eq hahat ha]
  refine matchingDistance_le_of_forall hbound0 π fun k => (hπ k).trans ?_
  exact mul_le_mul_of_nonneg_left herr hκ₀.le

/-- **Theorem 6.8, deterministic core.** Assume the Elsner–Bhatia lemma. Without any spectral
gap, if both Gramians are within `ε ≤ η/2`, the optimal matching distance is at most
`(2N - 1) κ₀ (2/η)(1 + ‖A‖) ε`. -/
theorem spectralDistance_le_of_close_gapFree [NeZero N] (hEB : GapFreeMatching)
    {A V : Matrix (Fin N) (Fin N) ℂ} {a : Fin N → ℂ} {κ₀ η ε : ℝ} (hV : IsUnit V.det)
    (hA : A = V * diagonal a * V⁻¹) (hκ : conditionNumber V ≤ κ₀) (hη : 0 < η)
    {C G Chat Ghat : Matrix (Fin N) (Fin N) ℂ} (hG : IsCoercive G η) (hC : C = A * G)
    (hGc : ‖Ghat - G‖ ≤ ε) (hCc : ‖Chat - C‖ ≤ ε) (hεη : ε ≤ η / 2) :
    spectralDistance (Chat * Ghat⁻¹) A ≤ (2 * N - 1) * κ₀ * (2 / η * (1 + ‖A‖) * ε) := by
  have hκ₀ : 0 < κ₀ := zero_lt_one.trans_le ((one_le_conditionNumber hV).trans hκ)
  have hN : (0 : ℝ) ≤ 2 * N - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
    linarith
  have herr := estimator_error_le hη hG hC hGc hCc hεη
  obtain ⟨ahat, hahat⟩ := exists_isEigenvalueTuple (Chat * Ghat⁻¹) (Fintype.card_fin N)
  have ha : IsEigenvalueTuple A a := hA ▸ isEigenvalueTuple_conj_diagonal hV a
  rw [spectralDistance_eq hahat ha]
  exact (hEB N A _ V a ahat κ₀ hV hA hκ hahat).trans
    (mul_le_mul_of_nonneg_left herr (mul_nonneg hN hκ₀.le))

/-! ## The event form -/

/-- **Theorem 6.1 (i), event form.** Under the matching lemma and the concentration event, the
spectral distance exceeds `κ₀ (2/η)(1 + ‖A‖) ε` with probability at most `δ`. -/
theorem spectralDistance_bound_prob [NeZero N] (hMatch : MatchingUnderGap)
    {A V : Matrix (Fin N) (Fin N) ℂ} {a : Fin N → ℂ} {Δ κ₀ η ε δ : ℝ} (hV : IsUnit V.det)
    (hA : A = V * diagonal a * V⁻¹) (hκ : conditionNumber V ≤ κ₀) (hΔ : 0 < Δ)
    (hsep : IsSeparated a Δ) (hη : 0 < η) {C G : Matrix (Fin N) (Fin N) ℂ}
    (hG : IsCoercive G η) (hC : C = A * G) (hεη : ε ≤ η / 2)
    (hεΔ : κ₀ * (2 / η * (1 + ‖A‖) * ε) ≤ Δ / 2) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Ghat Chat : Ω → Matrix (Fin N) (Fin N) ℂ)
    (hevent : GramianEvent P G C Ghat Chat ε δ) :
    P {ω | κ₀ * (2 / η * (1 + ‖A‖) * ε) < spectralDistance (Chat ω * (Ghat ω)⁻¹) A} ≤
      ENNReal.ofReal δ := by
  -- off the Gramian event, the deterministic bound applies
  refine (measure_mono fun ω hω => ?_).trans hevent
  by_contra hgood
  simp only [Set.mem_ofPred_eq, not_or, not_lt] at hω hgood
  exact (not_lt.2 (spectralDistance_le_of_close hMatch hV hA hκ hΔ hsep hη hG hC hgood.1
    hgood.2 hεη hεΔ)) hω

/-- **Theorem 6.8, event form.** Under the Elsner–Bhatia lemma and the concentration event, the
spectral distance exceeds `(2N - 1) κ₀ (2/η)(1 + ‖A‖) ε` with probability at most `δ`. -/
theorem spectralDistance_bound_prob_gapFree [NeZero N] (hEB : GapFreeMatching)
    {A V : Matrix (Fin N) (Fin N) ℂ} {a : Fin N → ℂ} {κ₀ η ε δ : ℝ} (hV : IsUnit V.det)
    (hA : A = V * diagonal a * V⁻¹) (hκ : conditionNumber V ≤ κ₀) (hη : 0 < η)
    {C G : Matrix (Fin N) (Fin N) ℂ} (hG : IsCoercive G η) (hC : C = A * G) (hεη : ε ≤ η / 2)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Ghat Chat : Ω → Matrix (Fin N) (Fin N) ℂ)
    (hevent : GramianEvent P G C Ghat Chat ε δ) :
    P {ω | (2 * N - 1) * κ₀ * (2 / η * (1 + ‖A‖) * ε) <
      spectralDistance (Chat ω * (Ghat ω)⁻¹) A} ≤ ENNReal.ofReal δ := by
  -- off the Gramian event, the deterministic bound applies
  refine (measure_mono fun ω hω => ?_).trans hevent
  by_contra hgood
  simp only [Set.mem_ofPred_eq, not_or, not_lt] at hω hgood
  exact (not_lt.2 (spectralDistance_le_of_close_gapFree hEB hV hA hκ hη hG hC hgood.1
    hgood.2 hεη)) hω

end LeanInterp.SpectralIdentifiability
