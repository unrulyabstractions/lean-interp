import LeanInterp.Bridges.HomogenizationRLHFDiversity

/-!
# Bridge: spillover of a targeted reward onto protected behaviors (Rios-Sialer, Section 8)

Section 8 of the Homogenization paper worries that alignment homogenizes behaviors we wanted to
keep diverse. We split the axes of a behavior characterization in two. The **targeted** axes
`B_T` are the ones a reward speaks about. The **protected** axes `B_U` are the ones we want to
keep. The reward depends on the targeted behavior only, `R(y) = g(B_T(y))`. The RLHF optimum at
strength `β` is the exponential tilt `P_β ∝ P₀ e^{β R}` (`tiltPMF`).

The **spillover** onto a protected behavior `f` is the change `E_β[f] − E₀[f]`. This file shows
that spillover is driven by one number, the covariance of `f` with the reward.

* `hasDerivAt_defaultBehavior_tilt`: each protected default moves at rate `Cov_β(B_{U,i}, R)`.
* `hasDerivAt_meanSqDeviance_tilt_sumSq`: the protected mean square deviance moves at rate
  `Cov_β(‖B_U − μ_U‖², R) / n_U`, with `μ_U` the protected default of `P_β`.
* `expectation_tiltPMF_sub_eq_integral`, `abs_expectation_tiltPMF_sub_le_integral`: the
  spillover is the integral of the covariance, so `|E_β[f] − E₀[f]| ≤ ∫₀^β |Cov_s(f, R)| ds`.
* `covariance_sq_le`, `abs_covariance_le_sqrt`: the Cauchy-Schwarz bound
  `|Cov(f, R)| ≤ sd(f) sd(R)`.
* `covariance_self_le_of_mem_Icc`: a variable with values in `[a, b]` has variance at most
  `((b − a)/2)²` (Popoviciu's inequality).
* `abs_expectation_tiltPMF_sub_le`, `abs_defaultBehavior_tilt_sub_le`: **the spillover bound.**
  A protected axis moves by at most `β (d − c) / 4` when the reward takes values in `[c, d]`.

`HomogenizationModular.lean` uses these facts to say exactly when the spillover vanishes.
-/

namespace LeanInterp.Bridges

open Finset Real Filter Topology LeanInterp LeanInterp.Homogenization

variable {Y : Type*} [Fintype Y] {n : ℕ}

/-! ### The rate of spillover -/

section Rate

/-- **The rate at which a default moves.** Under the tilt `P_β ∝ P₀ e^{β r}`, axis `i` of the
default behavior has derivative `Cov_β(B_i, r)`. For a protected axis and a targeted reward this
is the rate of spillover onto that axis. -/
theorem hasDerivAt_defaultBehavior_tilt (P : PMF Y) (r : Y → ℝ)
    (B : BehaviorCharacterization Y n) (i : Fin n) (β : ℝ) :
    HasDerivAt (fun s => defaultBehavior (tiltPMF P r s) B i)
      (covariance (tiltPMF P r β) (fun y => B.score y i) r) β :=
  hasDerivAt_expectation_tiltPMF P r (fun y => B.score y i) β

omit [Fintype Y] in
/-- A covariance scales with a constant factor in its first argument: `Cov(h / c, r) =
Cov(h, r) / c`. -/
theorem covariance_div_const [Finite Y] (Q : PMF Y) (h r : Y → ℝ) (c : ℝ) :
    covariance Q (fun y => h y / c) r = covariance Q h r / c := by
  simp only [covariance_eq_expectation_centered]
  have hfun : (fun y => h y / c * (r y - expectation Q r)) =
      fun y => c⁻¹ * (h y * (r y - expectation Q r)) := funext fun y => by ring
  rw [hfun, expectation_const_mul, div_eq_inv_mul]

omit [Fintype Y] in
/-- The squared deviance is the squared distance to the default divided by the number of axes:
`∂_Q(y)² = ‖B(y) − μ(Q)‖² / n`. -/
theorem localDeviance_sq_eq [Finite Y] (Q : PMF Y) (B : BehaviorCharacterization Y n) (y : Y) :
    localDeviance Q B y ^ 2 = (∑ i, (B.score y i - defaultBehavior Q B i) ^ 2) / n := by
  rw [localDeviance, deviance, rms_sq_eq]
  rfl

/-- **The rate at which a protected diversity moves.** Under the tilt by any reward `r`, the mean
square deviance of a characterization `B` has derivative `Cov_β(‖B − μ_β‖², r) / n`, where
`μ_β` is the default of `P_β`. Applied to the protected axes this is the rate of spillover onto
the protected diversity. It restates `hasDerivAt_meanSqDeviance_tilt`. -/
theorem hasDerivAt_meanSqDeviance_tilt_sumSq (P : PMF Y) (r : Y → ℝ)
    (B : BehaviorCharacterization Y n) (β : ℝ) :
    HasDerivAt (fun s => meanSqDeviance (tiltPMF P r s) B)
      (covariance (tiltPMF P r β)
        (fun y => ∑ i, (B.score y i - defaultBehavior (tiltPMF P r β) B i) ^ 2) r / n) β := by
  have h := hasDerivAt_meanSqDeviance_tilt P r B β
  simp only [localDeviance_sq_eq] at h
  rwa [covariance_div_const] at h

end Rate

/-! ### Spillover as an integral of the covariance -/

section Integral

/-- An expectation under the tilt is continuous in the strength. -/
theorem continuous_expectation_tiltPMF (P : PMF Y) (r f : Y → ℝ) :
    Continuous fun s => expectation (tiltPMF P r s) f :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_expectation_tiltPMF P r f s).continuousAt

/-- A covariance under the tilt is continuous in the strength. -/
theorem continuous_covariance_tiltPMF (P : PMF Y) (r f g : Y → ℝ) :
    Continuous fun s => covariance (tiltPMF P r s) f g := by
  have hfun : (fun s => covariance (tiltPMF P r s) f g) = fun s =>
      expectation (tiltPMF P r s) (fun y => f y * g y) -
        expectation (tiltPMF P r s) f * expectation (tiltPMF P r s) g :=
    funext fun s => covariance_eq_sub _ f g
  rw [hfun]
  exact (continuous_expectation_tiltPMF P r _).sub
    ((continuous_expectation_tiltPMF P r f).mul (continuous_expectation_tiltPMF P r g))

/-- **Spillover is the integral of the covariance.** For every observable `f` and strength `β`,
`E_β[f] − E₀[f] = ∫₀^β Cov_s(f, r) ds`. -/
theorem expectation_tiltPMF_sub_eq_integral (P : PMF Y) (r f : Y → ℝ) (β : ℝ) :
    expectation (tiltPMF P r β) f - expectation P f =
      ∫ s in (0 : ℝ)..β, covariance (tiltPMF P r s) f r := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_expectation_tiltPMF P r f s)
    ((continuous_covariance_tiltPMF P r f r).intervalIntegrable 0 β), tiltPMF_zero]

/-- **The first-order spillover bound.** For `β ≥ 0`,
`|E_β[f] − E₀[f]| ≤ ∫₀^β |Cov_s(f, r)| ds`. A protected behavior can move only as far as its
covariance with the reward lets it. -/
theorem abs_expectation_tiltPMF_sub_le_integral (P : PMF Y) (r f : Y → ℝ) {β : ℝ}
    (hβ : 0 ≤ β) :
    |expectation (tiltPMF P r β) f - expectation P f| ≤
      ∫ s in (0 : ℝ)..β, |covariance (tiltPMF P r s) f r| := by
  rw [expectation_tiltPMF_sub_eq_integral]
  exact intervalIntegral.abs_integral_le_integral_abs hβ

end Integral

/-! ### Bounding the covariance -/

section Bounds

omit [Fintype Y] in
/-- A variance `Cov(f, f)` is nonnegative. -/
theorem covariance_self_nonneg [Finite Y] (Q : PMF Y) (f : Y → ℝ) : 0 ≤ covariance Q f f :=
  expectation_nonneg' Q fun _ => mul_self_nonneg _

omit [Fintype Y] in
/-- **Cauchy-Schwarz for covariances**: `Cov(f, g)² ≤ Var(f) Var(g)`. -/
theorem covariance_sq_le [Finite Y] (Q : PMF Y) (f g : Y → ℝ) :
    covariance Q f g ^ 2 ≤ covariance Q f f * covariance Q g g := by
  have := Fintype.ofFinite Y
  set a : Y → ℝ := fun y => √(Q y).toReal * (f y - expectation Q f)
  set b : Y → ℝ := fun y => √(Q y).toReal * (g y - expectation Q g)
  have hsq : ∀ y, √(Q y).toReal * √(Q y).toReal = (Q y).toReal :=
    fun y => Real.mul_self_sqrt ENNReal.toReal_nonneg
  have hcov : ∀ u v : Y → ℝ, covariance Q u v =
      ∑ y, (√(Q y).toReal * (u y - expectation Q u)) *
        (√(Q y).toReal * (v y - expectation Q v)) := fun u v => by
    rw [covariance, expectation_eq_sum]
    refine sum_congr rfl fun y _ => ?_
    linear_combination (-((u y - expectation Q u) * (v y - expectation Q v))) * hsq y
  have hab : covariance Q f g = ∑ y, a y * b y := hcov f g
  have haa : covariance Q f f = ∑ y, a y ^ 2 := by rw [hcov f f]; simp only [a, sq]
  have hbb : covariance Q g g = ∑ y, b y ^ 2 := by rw [hcov g g]; simp only [b, sq]
  rw [hab, haa, hbb]
  exact sum_mul_sq_le_sq_mul_sq univ a b

omit [Fintype Y] in
/-- **The covariance is at most the product of the standard deviations**:
`|Cov(f, g)| ≤ √Var(f) √Var(g)`. -/
theorem abs_covariance_le_sqrt [Finite Y] (Q : PMF Y) (f g : Y → ℝ) :
    |covariance Q f g| ≤ √(covariance Q f f) * √(covariance Q g g) := by
  rw [← Real.sqrt_mul (covariance_self_nonneg Q f)]
  exact Real.abs_le_sqrt (covariance_sq_le Q f g)

omit [Fintype Y] in
/-- **Popoviciu's inequality.** A variable with values in `[a, b]` has variance at most
`((b − a)/2)²`. The variance is at most the mean square distance to the midpoint. -/
theorem covariance_self_le_of_mem_Icc [Finite Y] (Q : PMF Y) {f : Y → ℝ} {a b : ℝ}
    (hf : ∀ y, f y ∈ Set.Icc a b) : covariance Q f f ≤ ((b - a) / 2) ^ 2 := by
  have hsplit := expectation_sq_sub_eq Q f ((a + b) / 2)
  have hvar : covariance Q f f = expectation Q (fun y => (f y - expectation Q f) ^ 2) := by
    rw [covariance]
    simp only [sq]
  have hle : expectation Q (fun y => (f y - (a + b) / 2) ^ 2) ≤ ((b - a) / 2) ^ 2 :=
    expectation_le_const Q fun y => by
      have h1 := (hf y).1
      have h2 := (hf y).2
      nlinarith
  nlinarith [sq_nonneg (expectation Q f - (a + b) / 2)]

omit [Fintype Y] in
/-- **The covariance of two bounded variables.** If `f` takes values in `[a, b]` and `g` in
`[c, d]`, then `|Cov(f, g)| ≤ ((b − a)/2) ((d − c)/2)`. -/
theorem abs_covariance_le_of_mem_Icc [Finite Y] (Q : PMF Y) {f g : Y → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hf : ∀ y, f y ∈ Set.Icc a b) (hg : ∀ y, g y ∈ Set.Icc c d) :
    |covariance Q f g| ≤ (b - a) / 2 * ((d - c) / 2) := by
  have hu : 0 ≤ (b - a) / 2 := by linarith
  have hv : 0 ≤ (d - c) / 2 := by linarith
  have hsq : covariance Q f g ^ 2 ≤ ((b - a) / 2 * ((d - c) / 2)) ^ 2 := by
    calc covariance Q f g ^ 2 ≤ covariance Q f f * covariance Q g g := covariance_sq_le Q f g
      _ ≤ ((b - a) / 2) ^ 2 * ((d - c) / 2) ^ 2 :=
        mul_le_mul (covariance_self_le_of_mem_Icc Q hf) (covariance_self_le_of_mem_Icc Q hg)
          (covariance_self_nonneg Q g) (sq_nonneg _)
      _ = ((b - a) / 2 * ((d - c) / 2)) ^ 2 := by ring
  have habs := sq_le_sq.1 hsq
  rwa [abs_of_nonneg (mul_nonneg hu hv)] at habs

/-- **The spillover bound.** Let `f` take values in `[a, b]` and the reward `r` in `[c, d]`. For
`β ≥ 0` the tilt moves the mean of `f` by at most `β ((b − a)/2) ((d − c)/2)`. -/
theorem abs_expectation_tiltPMF_sub_le (P : PMF Y) {r f : Y → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) (hf : ∀ y, f y ∈ Set.Icc a b) (hr : ∀ y, r y ∈ Set.Icc c d) {β : ℝ}
    (hβ : 0 ≤ β) :
    |expectation (tiltPMF P r β) f - expectation P f| ≤ β * ((b - a) / 2 * ((d - c) / 2)) := by
  refine (abs_expectation_tiltPMF_sub_le_integral P r f hβ).trans ?_
  have hint := (continuous_covariance_tiltPMF P r f r).abs.intervalIntegrable
    (μ := MeasureTheory.volume) 0 β
  calc ∫ s in (0 : ℝ)..β, |covariance (tiltPMF P r s) f r|
      ≤ ∫ _ in (0 : ℝ)..β, (b - a) / 2 * ((d - c) / 2) :=
        intervalIntegral.integral_mono_on hβ hint
          (intervalIntegrable_const (μ := MeasureTheory.volume))
          fun s _ => abs_covariance_le_of_mem_Icc _ hab hcd hf hr
    _ = β * ((b - a) / 2 * ((d - c) / 2)) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- **A protected axis moves by at most `β (d − c) / 4`.** Scores lie in `[0, 1]`, so a reward
with values in `[c, d]` moves axis `i` of the default by at most `β (d − c) / 4` at strength
`β ≥ 0`. -/
theorem abs_defaultBehavior_tilt_sub_le (P : PMF Y) (B : BehaviorCharacterization Y n)
    (i : Fin n) {r : Y → ℝ} {c d : ℝ} (hcd : c ≤ d) (hr : ∀ y, r y ∈ Set.Icc c d) {β : ℝ}
    (hβ : 0 ≤ β) :
    |defaultBehavior (tiltPMF P r β) B i - defaultBehavior P B i| ≤ β * ((d - c) / 4) := by
  have h := abs_expectation_tiltPMF_sub_le P zero_le_one hcd (fun y => B.score_mem y i) hr hβ
  have hq : β * ((1 - 0) / 2 * ((d - c) / 2)) = β * ((d - c) / 4) := by ring
  rw [hq] at h
  exact h

end Bounds

end LeanInterp.Bridges
