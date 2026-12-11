import LeanInterp.SpectralIdentifiability.Identifiability
import LeanInterp.SpectralIdentifiability.MedianOfMeans

/-!
# Heavy-tailed identifiability with median-of-means Gramians (Theorem 7.2)

Paper: Dhor and Chen, arXiv 2608.10172, Section 7.2 (Theorem 7.2, equations (61), (62)).

**The idea.** The proof of Theorem 6.1 has one stochastic step: the event on which the empirical
Gramians are close to the population ones. Everything after it is deterministic. Theorem 7.2
replaces the empirical Gramians by geometric medians of block Gramians. Minsker's bound then
gives the same kind of event under a second-moment condition only, and the deterministic steps
run unchanged.

We prove exactly this reduction. From Minsker's bound (`MinskerGeometricMedianBound`, open),
applied to the state Gramian and to the cross-Gramian at confidence `δ/2` each, we derive the
concentration event `GramianEvent` at radius `C √v`. The Frobenius norm dominates the operator
norm, so a Frobenius bound gives the operator-norm event. We then feed the event to the
deterministic core of Theorems 6.1 and 6.8. The paper's choice `v = κ₄ (N + p)² / m`, with
block size `m = ⌊M/K⌋`, turns `C √v` into the `M^{-1/2}` rate; we keep `v` general.

## Main declarations

* `medianOfMeans_gramianEvent`: Minsker's bound for both Gramians gives the event.
* `heavyTailed_identifiability`: Theorem 7.2 for the eigenvalue statement (i), conditional on
  Minsker's bound and Lemma 6.5.
* `heavyTailed_identifiability_gapFree`: the same with Lemma 6.7, without a spectral gap.
-/

namespace LeanInterp.SpectralIdentifiability

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

/-- If an `ℓ²` operator-norm distance exceeds `ε`, so does the Frobenius distance. -/
theorem lt_frobenius_of_lt_l2 {X Y : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ} (h : ε < ‖X - Y‖) :
    ε < (open scoped Matrix.Norms.Frobenius in ‖X - Y‖) :=
  h.trans_le (l2_opNorm_le_frobenius_norm (X - Y))

/-- A real-valued probability bound turns into an extended one, for a finite measure. -/
theorem measure_le_ofReal_of_real_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s : Set Ω} {r : ℝ} (h : P.real s ≤ r) : P s ≤ ENNReal.ofReal r := by
  rw [← ofReal_measureReal (measure_ne_top P s)]
  exact ENNReal.ofReal_le_ofReal h

/-- **The median-of-means concentration event** (proof of Theorem 7.2). Take `K ≥ 8 log(2/δ)`
independent block Gramians for the state Gramian `G` and for the cross-Gramian `C`, each with
mean square Frobenius error at most `v`. Assume Minsker's bound with constant `Cs`. Then the
geometric medians `Ĝ`, `Ĉ` are both within `Cs √v` of `G`, `C` in operator norm, except with
probability at most `δ`. -/
theorem medianOfMeans_gramianEvent {Cs : ℝ} (hMinsker : MinskerGeometricMedianBound Cs)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {K : ℕ}
    (Gblocks Cblocks : Fin K → Ω → Matrix (Fin N) (Fin N) ℂ) (G C : Matrix (Fin N) (Fin N) ℂ)
    {v δ : ℝ} (hδ : 0 < δ) (hK : 8 * Real.log (2 / δ) ≤ K)
    (hGmeas : ∀ k, Measurable (Gblocks k)) (hCmeas : ∀ k, Measurable (Cblocks k))
    (hGind : iIndepFun Gblocks P) (hCind : iIndepFun Cblocks P)
    (hGint : ∀ k, Integrable (fun ω => (open scoped Matrix.Norms.Frobenius in
      ‖Gblocks k ω - G‖) ^ 2) P)
    (hCint : ∀ k, Integrable (fun ω => (open scoped Matrix.Norms.Frobenius in
      ‖Cblocks k ω - C‖) ^ 2) P)
    (hGvar : ∀ k, ∫ ω, (open scoped Matrix.Norms.Frobenius in ‖Gblocks k ω - G‖) ^ 2 ∂P ≤ v)
    (hCvar : ∀ k, ∫ ω, (open scoped Matrix.Norms.Frobenius in ‖Cblocks k ω - C‖) ^ 2 ∂P ≤ v)
    (Ghat Chat : Ω → Matrix (Fin N) (Fin N) ℂ)
    (hGmed : ∀ ω, IsGeometricMedian (fun k => Gblocks k ω) (Ghat ω))
    (hCmed : ∀ ω, IsGeometricMedian (fun k => Cblocks k ω) (Chat ω)) :
    GramianEvent P G C Ghat Chat (Cs * √v) δ := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hK2 : 8 * Real.log (1 / (δ / 2)) ≤ K := by rwa [one_div_div]
  have hG := hMinsker Ω P N K Gblocks G v (δ / 2) hδ2 hK2 hGmeas hGind hGint hGvar Ghat hGmed
  have hC := hMinsker Ω P N K Cblocks C v (δ / 2) hδ2 hK2 hCmeas hCind hCint hCvar Chat hCmed
  have hsub : {ω | Cs * √v < ‖Ghat ω - G‖ ∨ Cs * √v < ‖Chat ω - C‖} ⊆
      {ω | Cs * √v < (open scoped Matrix.Norms.Frobenius in ‖Ghat ω - G‖)} ∪
      {ω | Cs * √v < (open scoped Matrix.Norms.Frobenius in ‖Chat ω - C‖)} := by
    intro ω hω
    rcases hω with h | h
    · exact Or.inl (lt_frobenius_of_lt_l2 h)
    · exact Or.inr (lt_frobenius_of_lt_l2 h)
  calc P {ω | Cs * √v < ‖Ghat ω - G‖ ∨ Cs * √v < ‖Chat ω - C‖}
      ≤ P {ω | Cs * √v < (open scoped Matrix.Norms.Frobenius in ‖Ghat ω - G‖)} +
          P {ω | Cs * √v < (open scoped Matrix.Norms.Frobenius in ‖Chat ω - C‖)} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
        add_le_add (measure_le_ofReal_of_real_le hG) (measure_le_ofReal_of_real_le hC)
    _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add hδ2.le hδ2.le, add_halves]

/-- **Theorem 7.2 (i), conditional on Minsker's bound and Lemma 6.5.** Under the hypotheses of
Theorem 6.1, with the sub-Gaussian condition replaced by a second-moment bound `v` on the block
Gramians, the spectrum of `Ĉ Ĝ⁻¹` built from geometric-median-of-means Gramians is within
`κ₀ (2/η)(1 + ‖A‖) Cs √v` of that of `A`, except with probability at most `δ`. The two size
conditions on `Cs √v` are the ones the threshold (35) delivers in Theorem 6.1. -/
theorem heavyTailed_identifiability [NeZero N] (hMatch : MatchingUnderGap) {Cs : ℝ}
    (hMinsker : MinskerGeometricMedianBound Cs)
    {A V : Matrix (Fin N) (Fin N) ℂ} {a : Fin N → ℂ} {Δ κ₀ η : ℝ} (hV : IsUnit V.det)
    (hA : A = V * diagonal a * V⁻¹) (hκ : conditionNumber V ≤ κ₀) (hΔ : 0 < Δ)
    (hsep : IsSeparated a Δ) (hη : 0 < η) {C G : Matrix (Fin N) (Fin N) ℂ}
    (hG : IsCoercive G η) (hC : C = A * G) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {K : ℕ} (Gblocks Cblocks : Fin K → Ω → Matrix (Fin N) (Fin N) ℂ)
    {v δ : ℝ} (hδ : 0 < δ) (hK : 8 * Real.log (2 / δ) ≤ K)
    (hGmeas : ∀ k, Measurable (Gblocks k)) (hCmeas : ∀ k, Measurable (Cblocks k))
    (hGind : iIndepFun Gblocks P) (hCind : iIndepFun Cblocks P)
    (hGint : ∀ k, Integrable (fun ω => (open scoped Matrix.Norms.Frobenius in
      ‖Gblocks k ω - G‖) ^ 2) P)
    (hCint : ∀ k, Integrable (fun ω => (open scoped Matrix.Norms.Frobenius in
      ‖Cblocks k ω - C‖) ^ 2) P)
    (hGvar : ∀ k, ∫ ω, (open scoped Matrix.Norms.Frobenius in ‖Gblocks k ω - G‖) ^ 2 ∂P ≤ v)
    (hCvar : ∀ k, ∫ ω, (open scoped Matrix.Norms.Frobenius in ‖Cblocks k ω - C‖) ^ 2 ∂P ≤ v)
    (Ghat Chat : Ω → Matrix (Fin N) (Fin N) ℂ)
    (hGmed : ∀ ω, IsGeometricMedian (fun k => Gblocks k ω) (Ghat ω))
    (hCmed : ∀ ω, IsGeometricMedian (fun k => Cblocks k ω) (Chat ω))
    (hεη : Cs * √v ≤ η / 2) (hεΔ : κ₀ * (2 / η * (1 + ‖A‖) * (Cs * √v)) ≤ Δ / 2) :
    P {ω | κ₀ * (2 / η * (1 + ‖A‖) * (Cs * √v)) < spectralDistance (Chat ω * (Ghat ω)⁻¹) A} ≤
      ENNReal.ofReal δ :=
  spectralDistance_bound_prob hMatch hV hA hκ hΔ hsep hη hG hC hεη hεΔ P Ghat Chat
    (medianOfMeans_gramianEvent hMinsker P Gblocks Cblocks G C hδ hK hGmeas hCmeas hGind hCind
      hGint hCint hGvar hCvar Ghat Chat hGmed hCmed)

/-- **Theorem 7.2 without a spectral gap, conditional on Minsker's bound and Lemma 6.7.** The
median-of-means version of Theorem 6.8: the optimal matching distance exceeds
`(2N - 1) κ₀ (2/η)(1 + ‖A‖) Cs √v` with probability at most `δ`. -/
theorem heavyTailed_identifiability_gapFree [NeZero N] (hEB : GapFreeMatching) {Cs : ℝ}
    (hMinsker : MinskerGeometricMedianBound Cs)
    {A V : Matrix (Fin N) (Fin N) ℂ} {a : Fin N → ℂ} {κ₀ η : ℝ} (hV : IsUnit V.det)
    (hA : A = V * diagonal a * V⁻¹) (hκ : conditionNumber V ≤ κ₀) (hη : 0 < η)
    {C G : Matrix (Fin N) (Fin N) ℂ} (hG : IsCoercive G η) (hC : C = A * G)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {K : ℕ}
    (Gblocks Cblocks : Fin K → Ω → Matrix (Fin N) (Fin N) ℂ)
    {v δ : ℝ} (hδ : 0 < δ) (hK : 8 * Real.log (2 / δ) ≤ K)
    (hGmeas : ∀ k, Measurable (Gblocks k)) (hCmeas : ∀ k, Measurable (Cblocks k))
    (hGind : iIndepFun Gblocks P) (hCind : iIndepFun Cblocks P)
    (hGint : ∀ k, Integrable (fun ω => (open scoped Matrix.Norms.Frobenius in
      ‖Gblocks k ω - G‖) ^ 2) P)
    (hCint : ∀ k, Integrable (fun ω => (open scoped Matrix.Norms.Frobenius in
      ‖Cblocks k ω - C‖) ^ 2) P)
    (hGvar : ∀ k, ∫ ω, (open scoped Matrix.Norms.Frobenius in ‖Gblocks k ω - G‖) ^ 2 ∂P ≤ v)
    (hCvar : ∀ k, ∫ ω, (open scoped Matrix.Norms.Frobenius in ‖Cblocks k ω - C‖) ^ 2 ∂P ≤ v)
    (Ghat Chat : Ω → Matrix (Fin N) (Fin N) ℂ)
    (hGmed : ∀ ω, IsGeometricMedian (fun k => Gblocks k ω) (Ghat ω))
    (hCmed : ∀ ω, IsGeometricMedian (fun k => Cblocks k ω) (Chat ω))
    (hεη : Cs * √v ≤ η / 2) :
    P {ω | (2 * N - 1) * κ₀ * (2 / η * (1 + ‖A‖) * (Cs * √v)) <
      spectralDistance (Chat ω * (Ghat ω)⁻¹) A} ≤ ENNReal.ofReal δ :=
  spectralDistance_bound_prob_gapFree hEB hV hA hκ hη hG hC hεη P Ghat Chat
    (medianOfMeans_gramianEvent hMinsker P Gblocks Cblocks G C hδ hK hGmeas hCmeas hGind hCind
      hGint hCint hGvar hCvar Ghat Chat hGmed hCmed)

end LeanInterp.SpectralIdentifiability
