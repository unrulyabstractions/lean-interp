import LeanInterp.SpectralIdentifiability.Spectrum

/-!
# A matching minimax lower bound (Theorem 7.1)

Paper: Dhor and Chen, arXiv 2608.10172, Section 7.1, Theorem 7.1 and equations (57) to (60).

**The idea.** No estimator of the spectrum beats the rate `M^{-1/2}`. The proof is **Le Cam's
two-point method**. Pick two matrices `A₀` and `A₁` in the class `A(Δ, κ₀)` whose spectra are
`ε` apart. If the data cannot tell them apart well, every estimator is far from one of them.

The argument has three steps.

1. *Le Cam's lemma* (`leCam_two_point`). Let `p₀` and `p₁` be the densities of the data under
   the two hypotheses, and `ℓ₀`, `ℓ₁` the losses of an estimator. The triangle inequality gives
   `ε ≤ ℓ₀ + ℓ₁` at every data point. So at every point
   `ε · min(p₀, p₁) ≤ (ℓ₀ + ℓ₁) · min(p₀, p₁) ≤ ℓ₀ p₀ + ℓ₁ p₁`. Integrating gives
   `ε · overlap ≤ risk₀ + risk₁`, where the **overlap** `∫ min(p₀, p₁)` equals `1 - TV`. Hence
   the larger risk is at least `(ε/2)(1 - TV)`. This pointwise-minimum argument is what gives
   the printed constant `(ε/2)(1 - TV)` of (60). A cruder argument, which bounds the probability
   that the loss exceeds `ε/2`, gives only `(ε/4)(1 - TV)`.
2. *The two hypotheses* (`twoPoint_mem_class`, `spectralDistance_twoPoint`). A diagonal `A₀`
   with entries `2Δ` apart, and `A₁ = A₀ + ε e_i e_iᵀ` with `ε ≤ Δ/2`. Both lie in
   `A(Δ, 1) ⊆ A(Δ, κ₀)`, and their spectral distance is exactly `ε`.
3. *Statistical closeness.* In the Gaussian model (57) with `ε = σ / √(2 g₁ M)`, the
   Kullback-Leibler divergence of the two data laws is `1/4` on average over the design, and
   Pinsker's inequality gives `TV ≤ √(1/8) < 1/2`. Mathlib has neither the Gaussian divergence
   formula nor Pinsker's inequality for general measures. We state this step as the named
   hypothesis `GaussianTwoPointCloseness` and prove the bound conditional on it.

We keep the statistical model abstract: a reference measure `ρ` on the data space, and a density
`law A` of the data when the true matrix is `A`. The Gaussian model is one instance.

## Main declarations

* `leCam_two_point`, `leCam_two_point_max`: Le Cam's two-point lemma, fully proved.
* `twoPointPerturbation`, `twoPoint_mem_class`, `spectralDistance_twoPoint`: the two hypotheses.
* `GaussianTwoPointCloseness`: the open statistical-closeness step.
* `minimax_lower_bound`, `minimax_lower_bound_rate`: Theorem 7.1, conditional on that step.
* `twoPoint_hypotheses_nondegenerate`, `leCam_overlap_example`: sanity checks.
-/

namespace LeanInterp.SpectralIdentifiability

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

variable {N : ℕ}

/-! ## Le Cam's two-point lemma -/

/-- **Le Cam's two-point lemma** (proof of Theorem 7.1, equation (60)). Let `p₀`, `p₁` be data
densities against `ρ`, and `ℓ₀`, `ℓ₁` the losses of one estimator under the two hypotheses. If
the losses always add up to at least `ε`, then `ε` times the overlap `∫ min(p₀, p₁)` is at most
the sum of the two risks. The pointwise step is `ε · min(p₀, p₁) ≤ ℓ₀ p₀ + ℓ₁ p₁`. We ask the
first risk integrand to be almost everywhere measurable, so that the integral is additive. -/
theorem leCam_two_point {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (p₀ p₁ ℓ₀ ℓ₁ : Ω → ℝ≥0∞) (ε : ℝ≥0∞) (hloss : ∀ ω, ε ≤ ℓ₀ ω + ℓ₁ ω)
    (hmeas : AEMeasurable (fun ω => ℓ₀ ω * p₀ ω) ρ) :
    ε * ∫⁻ ω, min (p₀ ω) (p₁ ω) ∂ρ ≤ ∫⁻ ω, ℓ₀ ω * p₀ ω ∂ρ + ∫⁻ ω, ℓ₁ ω * p₁ ω ∂ρ := by
  have hpoint : ∀ ω, ε * min (p₀ ω) (p₁ ω) ≤ ℓ₀ ω * p₀ ω + ℓ₁ ω * p₁ ω := by
    intro ω
    calc ε * min (p₀ ω) (p₁ ω) ≤ (ℓ₀ ω + ℓ₁ ω) * min (p₀ ω) (p₁ ω) :=
          mul_le_mul_left (hloss ω) _
      _ = ℓ₀ ω * min (p₀ ω) (p₁ ω) + ℓ₁ ω * min (p₀ ω) (p₁ ω) := add_mul _ _ _
      _ ≤ ℓ₀ ω * p₀ ω + ℓ₁ ω * p₁ ω :=
          add_le_add (mul_le_mul_right (min_le_left _ _) _)
            (mul_le_mul_right (min_le_right _ _) _)
  calc ε * ∫⁻ ω, min (p₀ ω) (p₁ ω) ∂ρ ≤ ∫⁻ ω, ε * min (p₀ ω) (p₁ ω) ∂ρ :=
        lintegral_const_mul_le _ _
    _ ≤ ∫⁻ ω, (ℓ₀ ω * p₀ ω + ℓ₁ ω * p₁ ω) ∂ρ := lintegral_mono hpoint
    _ = _ := lintegral_add_left' hmeas _

/-- **The larger risk** (equation (60)). Under the hypotheses of `leCam_two_point`, `ε` times
the overlap is at most twice the larger of the two risks. So the larger risk is at least
`(ε/2)(1 - TV)`. -/
theorem leCam_two_point_max {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (p₀ p₁ ℓ₀ ℓ₁ : Ω → ℝ≥0∞) (ε : ℝ≥0∞) (hloss : ∀ ω, ε ≤ ℓ₀ ω + ℓ₁ ω)
    (hmeas : AEMeasurable (fun ω => ℓ₀ ω * p₀ ω) ρ) :
    ε * ∫⁻ ω, min (p₀ ω) (p₁ ω) ∂ρ ≤
      2 * max (∫⁻ ω, ℓ₀ ω * p₀ ω ∂ρ) (∫⁻ ω, ℓ₁ ω * p₁ ω ∂ρ) := by
  refine (leCam_two_point ρ p₀ p₁ ℓ₀ ℓ₁ ε hloss hmeas).trans ?_
  rw [two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

/-! ## The two hypotheses -/

/-- **The perturbed hypothesis** `A₁ = A₀ + ε e_i e_iᵀ` (proof of Theorem 7.1), written on the
diagonal: the entry `i` of `a` moves by `ε`. -/
def twoPointPerturbation (a : Fin N → ℂ) (i : Fin N) (ε : ℝ) : Fin N → ℂ :=
  Function.update a i (a i + ε)

/-- The identity matrix has `ℓ²` operator norm at most `1`. -/
theorem l2_opNorm_one_le : ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact pi_norm_le_iff_of_nonneg zero_le_one |>.2 fun _ => by simp

/-- The identity has condition number at most `1`. -/
theorem conditionNumber_one_le : conditionNumber (1 : Matrix (Fin N) (Fin N) ℂ) ≤ 1 := by
  rw [conditionNumber, inv_one]
  calc ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ * ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 * 1 :=
        mul_le_mul l2_opNorm_one_le l2_opNorm_one_le (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- **A separated diagonal matrix is in the class** `A(Δ, κ₀)` for every `κ₀ ≥ 1`. Take `V = 1`. -/
theorem diagonal_mem_class {a : Fin N → ℂ} {Δ κ₀ : ℝ} (ha : IsSeparated a Δ) (hκ : 1 ≤ κ₀) :
    InSpectralClass Δ κ₀ (diagonal a) :=
  ⟨1, a, by simp, by simp, conditionNumber_one_le.trans hκ, ha⟩

/-- **The perturbed entries stay separated.** If the entries of `a` are `2Δ` apart and
`0 ≤ ε ≤ Δ/2`, the entries of the perturbed list are still `Δ` apart. -/
theorem isSeparated_twoPointPerturbation {a : Fin N → ℂ} {Δ ε : ℝ} (hΔ : 0 < Δ)
    (ha : IsSeparated a (2 * Δ)) (hε₀ : 0 ≤ ε) (hε : ε ≤ Δ / 2) (i : Fin N) :
    IsSeparated (twoPointPerturbation a i ε) Δ := by
  have hεnorm : ‖(ε : ℂ)‖ = ε := by simp [abs_of_nonneg hε₀]
  intro k l hkl
  by_cases hk : k = i
  · subst hk
    have hl : l ≠ k := Ne.symm hkl
    have hsep := ha k l hkl
    simp only [twoPointPerturbation, Function.update_self, Function.update_of_ne hl]
    have htri : ‖a k - a l‖ ≤ ‖a k + ε - a l‖ + ‖(ε : ℂ)‖ := by
      calc ‖a k - a l‖ = ‖(a k + ε - a l) - ε‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    linarith
  · by_cases hl : l = i
    · subst hl
      have hsep := ha k l hkl
      simp only [twoPointPerturbation, Function.update_self, Function.update_of_ne hk]
      have htri : ‖a k - a l‖ ≤ ‖a k - (a l + ε)‖ + ‖(ε : ℂ)‖ := by
        calc ‖a k - a l‖ = ‖(a k - (a l + ε)) + ε‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      linarith
    · simp only [twoPointPerturbation, Function.update_of_ne hk, Function.update_of_ne hl]
      linarith [ha k l hkl]

/-- **Both hypotheses lie in the class** `A(Δ, κ₀)` (proof of Theorem 7.1). -/
theorem twoPoint_mem_class {a : Fin N → ℂ} {Δ κ₀ ε : ℝ} (hΔ : 0 < Δ)
    (ha : IsSeparated a (2 * Δ)) (hκ : 1 ≤ κ₀) (hε₀ : 0 ≤ ε) (hε : ε ≤ Δ / 2) (i : Fin N) :
    InSpectralClass Δ κ₀ (diagonal a) ∧
      InSpectralClass Δ κ₀ (diagonal (twoPointPerturbation a i ε)) := by
  refine ⟨diagonal_mem_class (fun k l hkl => ?_) hκ,
    diagonal_mem_class (isSeparated_twoPointPerturbation hΔ ha hε₀ hε i) hκ⟩
  linarith [ha k l hkl]

/-- The diagonal of a diagonal matrix lists its eigenvalues. -/
theorem isEigenvalueTuple_diagonal (a : Fin N → ℂ) : IsEigenvalueTuple (diagonal a) a := by
  simpa using isEigenvalueTuple_conj_diagonal (V := 1) (by simp) a

/-- **The two spectra are exactly `ε` apart** (proof of Theorem 7.1). The pairing of equal
indices costs `ε`. Any pairing must send index `i` somewhere: to `i` it costs `ε`, and to
another index it costs at least `2Δ ≥ ε`. -/
theorem spectralDistance_twoPoint {a : Fin N → ℂ} {Δ ε : ℝ} (hΔ : 0 < Δ)
    (ha : IsSeparated a (2 * Δ)) (hε₀ : 0 ≤ ε) (hε : ε ≤ Δ / 2) (i : Fin N) :
    spectralDistance (diagonal a) (diagonal (twoPointPerturbation a i ε)) = ε := by
  rw [spectralDistance_eq (isEigenvalueTuple_diagonal a)
    (isEigenvalueTuple_diagonal (twoPointPerturbation a i ε))]
  refine le_antisymm (matchingDistance_le_of_forall hε₀ 1 fun k => ?_) ?_
  · by_cases hk : k = i
    · subst hk
      simp [twoPointPerturbation, abs_of_nonneg hε₀]
    · simp [twoPointPerturbation, Function.update_of_ne hk, hε₀]
  · obtain ⟨π, hπ⟩ := exists_matchingDistance_eq a (twoPointPerturbation a i ε)
    rw [hπ]
    refine le_trans ?_ (norm_sub_le_matchingCost _ _ π i)
    by_cases hπi : π i = i
    · simp [twoPointPerturbation, hπi, abs_of_nonneg hε₀]
    · simp only [twoPointPerturbation, Function.update_of_ne hπi]
      linarith [ha i (π i) (Ne.symm hπi)]

/-- The spectral distance is symmetric. -/
theorem spectralDistance_swap (A B : Matrix (Fin N) (Fin N) ℂ) :
    spectralDistance A B = spectralDistance B A :=
  matchingDistance_comm _ _

/-! ## The statistical step and the minimax bound -/

/-- **The statistical-closeness step of Theorem 7.1 (open).** In the noisy-invariance model (57),
`yᵢ = A Ψ(xᵢ) + B uᵢ + eᵢ` with Gaussian noise `N(0, σ² I)`, take `A₀` and `A₁` as in the proof
and `ε = σ / √(2 g₁ M)`. The paper computes the Kullback-Leibler divergence (59) of the two data
laws given the design, averages it to `1/4`, and applies Pinsker's inequality and Jensen's
inequality to get `TV ≤ √(1/8) < 1/2`. This `Prop` asserts the consequence we use: the overlap
`∫ min(p₀, p₁) = 1 - TV` of the joint data laws (design and observations) is at least `1/2`.
Mathlib has no formula for the divergence of two Gaussians and no Pinsker inequality for
general measures, so we leave this step open. The `Prop` takes the densities `law` as an
argument and does not encode the Gaussian model (57): it is an assumption about whichever
`law` the theorems are applied to. -/
def GaussianTwoPointCloseness {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (law : Matrix (Fin N) (Fin N) ℂ → Ω → ℝ≥0∞) (A₀ A₁ : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  1 / 2 ≤ ∫⁻ ω, min (law A₀ ω) (law A₁ ω) ∂ρ

/-- **The risk of an estimator** (Theorem 7.1, equation (58)). The expected spectral distance
between the estimate `Â ω` and the truth `A`, when the data have density `law A` against `ρ`. -/
noncomputable def spectralRisk {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (law : Matrix (Fin N) (Fin N) ℂ → Ω → ℝ≥0∞) (estimator : Ω → Matrix (Fin N) (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (spectralDistance (estimator ω) A) * law A ω ∂ρ

/-- **Theorem 7.1, conditional on `GaussianTwoPointCloseness`.** Every estimator has risk at
least `ε/4` at one of the two hypotheses, and both lie in `A(Δ, κ₀)`. We ask the risk integrand
at `A₀` to be almost everywhere measurable (the paper's measurable estimators). -/
theorem minimax_lower_bound {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (law : Matrix (Fin N) (Fin N) ℂ → Ω → ℝ≥0∞) {a : Fin N → ℂ} {Δ κ₀ ε : ℝ} (hΔ : 0 < Δ)
    (ha : IsSeparated a (2 * Δ)) (hκ : 1 ≤ κ₀) (hε₀ : 0 ≤ ε) (hε : ε ≤ Δ / 2) (i : Fin N)
    (hclose : GaussianTwoPointCloseness ρ law (diagonal a)
      (diagonal (twoPointPerturbation a i ε)))
    (estimator : Ω → Matrix (Fin N) (Fin N) ℂ)
    (hmeas : AEMeasurable (fun ω => ENNReal.ofReal (spectralDistance (estimator ω)
      (diagonal a)) * law (diagonal a) ω) ρ) :
    ∃ A ∈ ({diagonal a, diagonal (twoPointPerturbation a i ε)} :
        Set (Matrix (Fin N) (Fin N) ℂ)),
      InSpectralClass Δ κ₀ A ∧ ENNReal.ofReal (ε / 4) ≤ spectralRisk ρ law estimator A := by
  set A₀ := diagonal a
  set A₁ := diagonal (twoPointPerturbation a i ε)
  obtain ⟨hA₀, hA₁⟩ := twoPoint_mem_class hΔ ha hκ hε₀ hε i
  have hdist : spectralDistance A₀ A₁ = ε := spectralDistance_twoPoint hΔ ha hε₀ hε i
  have hloss : ∀ ω, ENNReal.ofReal ε ≤ ENNReal.ofReal (spectralDistance (estimator ω) A₀) +
      ENNReal.ofReal (spectralDistance (estimator ω) A₁) := by
    intro ω
    have htri := spectralDistance_triangle A₀ (estimator ω) A₁
    rw [hdist, spectralDistance_swap A₀] at htri
    have hnn : ∀ A B : Matrix (Fin N) (Fin N) ℂ, 0 ≤ spectralDistance A B :=
      fun _ _ => matchingDistance_nonneg _ _
    rw [← ENNReal.ofReal_add (hnn _ _) (hnn _ _)]
    exact ENNReal.ofReal_le_ofReal htri
  have hlecam := leCam_two_point_max ρ (law A₀) (law A₁) _ _ _ hloss hmeas
  have hhalf : ENNReal.ofReal ε * (1 / 2) ≤ 2 * max (spectralRisk ρ law estimator A₀)
      (spectralRisk ρ law estimator A₁) :=
    (mul_le_mul_right hclose _).trans hlecam
  have hquarter : 2 * ENNReal.ofReal (ε / 4) = ENNReal.ofReal ε * (1 / 2) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, one_div,
      ← ENNReal.ofReal_inv_of_pos zero_lt_two, ← ENNReal.ofReal_mul hε₀]
    ring_nf
  have hmax : ENNReal.ofReal (ε / 4) ≤ max (spectralRisk ρ law estimator A₀)
      (spectralRisk ρ law estimator A₁) := by
    rw [← hquarter] at hhalf
    exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 hhalf
  rcases le_max_iff.1 hmax with h | h
  · exact ⟨A₀, Set.mem_insert _ _, hA₀, h⟩
  · exact ⟨A₁, Set.mem_insert_of_mem _ rfl, hA₁, h⟩

/-- **The rate of Theorem 7.1** (equation (58)). With `ε = σ / √(2 g₁ M)`, the bound `ε/4` is at
least `σ / (8 √(g₁ M))`, because `4 √2 ≤ 8`. -/
theorem quarter_twoPoint_ge_rate {σ g₁ M : ℝ} (hσ : 0 ≤ σ) (hg : 0 < g₁) (hM : 0 < M) :
    σ / (8 * √(g₁ * M)) ≤ σ / √(2 * g₁ * M) / 4 := by
  have hgm : 0 < √(g₁ * M) := Real.sqrt_pos.2 (mul_pos hg hM)
  have hsplit : √(2 * g₁ * M) = √2 * √(g₁ * M) := by
    rw [mul_assoc, Real.sqrt_mul zero_le_two]
  have hsqrt2 : √2 ≤ 2 := by
    rw [Real.sqrt_le_left zero_le_two]
    norm_num
  rw [hsplit, div_div]
  apply div_le_div_of_nonneg_left hσ (by positivity)
  nlinarith

/-- **Theorem 7.1 with the printed rate**, conditional on `GaussianTwoPointCloseness`. For
`ε = σ / √(2 g₁ M) ≤ Δ/2`, every estimator has risk at least `σ / (8 √(g₁ M))` at one of two
matrices of the class `A(Δ, κ₀)`. -/
theorem minimax_lower_bound_rate {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (law : Matrix (Fin N) (Fin N) ℂ → Ω → ℝ≥0∞) {a : Fin N → ℂ} {Δ κ₀ σ g₁ M : ℝ}
    (hΔ : 0 < Δ) (ha : IsSeparated a (2 * Δ)) (hκ : 1 ≤ κ₀) (hσ : 0 ≤ σ) (hg : 0 < g₁)
    (hM : 0 < M) (hε : σ / √(2 * g₁ * M) ≤ Δ / 2) (i : Fin N)
    (hclose : GaussianTwoPointCloseness ρ law (diagonal a)
      (diagonal (twoPointPerturbation a i (σ / √(2 * g₁ * M)))))
    (estimator : Ω → Matrix (Fin N) (Fin N) ℂ)
    (hmeas : AEMeasurable (fun ω => ENNReal.ofReal (spectralDistance (estimator ω)
      (diagonal a)) * law (diagonal a) ω) ρ) :
    ∃ A, InSpectralClass Δ κ₀ A ∧
      ENNReal.ofReal (σ / (8 * √(g₁ * M))) ≤ spectralRisk ρ law estimator A := by
  have hε₀ : 0 ≤ σ / √(2 * g₁ * M) := div_nonneg hσ (Real.sqrt_nonneg _)
  obtain ⟨A, -, hA, hrisk⟩ :=
    minimax_lower_bound ρ law hΔ ha hκ hε₀ hε i hclose estimator hmeas
  exact ⟨A, hA, (ENNReal.ofReal_le_ofReal (quarter_twoPoint_ge_rate hσ hg hM)).trans hrisk⟩

/-! ## Sanity checks -/

/-- **Sanity check: the two-point hypotheses are met.** For `N = 2`, `a = (0, 2)`, `Δ = 1` and
`ε = 1/2`, the entries are `2Δ` apart, `0 ≤ ε ≤ Δ/2`, both matrices lie in `A(1, 1)`, and their
spectra are `1/2` apart. -/
theorem twoPoint_hypotheses_nondegenerate :
    IsSeparated (![0, 2] : Fin 2 → ℂ) (2 * 1) ∧
      InSpectralClass 1 1 (diagonal (![0, 2] : Fin 2 → ℂ)) ∧
      InSpectralClass 1 1 (diagonal (twoPointPerturbation (![0, 2] : Fin 2 → ℂ) 0 (1 / 2))) ∧
      spectralDistance (diagonal (![0, 2] : Fin 2 → ℂ))
        (diagonal (twoPointPerturbation (![0, 2] : Fin 2 → ℂ) 0 (1 / 2))) = 1 / 2 := by
  have hsep : IsSeparated (![0, 2] : Fin 2 → ℂ) (2 * 1) := by
    intro k l hkl
    fin_cases k <;> fin_cases l <;> simp_all
  have hε : (1 / 2 : ℝ) ≤ 1 / 2 := le_rfl
  obtain ⟨h₀, h₁⟩ := twoPoint_mem_class one_pos hsep le_rfl (by norm_num) hε 0
  exact ⟨hsep, h₀, h₁, spectralDistance_twoPoint one_pos hsep (by norm_num) hε 0⟩

/-- **Sanity check: a non-trivial overlap.** On a two-point data space with counting measure, the
laws `(3/4, 1/4)` and `(1/4, 3/4)` overlap in exactly `1/2`. So `GaussianTwoPointCloseness` can
hold for genuinely different laws, and Le Cam's lemma then has a non-trivial left side. -/
theorem leCam_overlap_example :
    ∫⁻ ω : Bool, min (if ω then (3 / 4 : ℝ≥0∞) else 1 / 4)
      (if ω then (1 / 4 : ℝ≥0∞) else 3 / 4) ∂Measure.count = 1 / 2 := by
  have h14 : (1 / 4 : ℝ≥0∞) ≤ 3 / 4 :=
    ENNReal.div_le_div_right (by norm_num) _
  rw [lintegral_fintype]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, ite_true, Bool.false_eq_true, ite_false,
    Measure.count_singleton, mul_one, min_eq_right h14, min_eq_left h14]
  rw [ENNReal.div_add_div_same, ENNReal.div_eq_div_iff (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num

end LeanInterp.SpectralIdentifiability
