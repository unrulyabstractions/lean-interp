import LeanInterp.Homogenization.AxisCovariance
import LeanInterp.Bridges.HomogenizationTilt

/-!
# Ideal properties of a behavior characterization: correlation moves under tilting (Section 5)

Being uncorrelated is a property of the axes together with a distribution. Appendix A of
Rios-Sialer reweights the model by an exponential tilt (`Bridges.tiltPMF`, Eq. A.8). We show that
a tilt can create a correlation that the base model does not have.

Take four responses, the corners of the unit square, with the uniform distribution. Axis `0` is
the first coordinate and axis `1` the second. They are independent, hence uncorrelated. Tilt by
the reward `b₀ b₁`, which is `1` only at the corner `(1, 1)`, with strength `log 2`. The tilted
distribution is `(1/5, 1/5, 1/5, 2/5)` and the covariance of the axes becomes `1/25`.

## Main declarations

* `cornerAxes`, `cornerReward`.
* `cornerAxes_independent`, `cornerAxes_uncorrelated`: the base model.
* `tilt_correlates_axes`: the tilted model.
-/

namespace LeanInterp.Homogenization

open Finset LeanInterp.Bridges

/-- The corners of the unit square as two axes on four responses: axis `0` scores
`(0, 0, 1, 1)` and axis `1` scores `(0, 1, 0, 1)`. -/
noncomputable def cornerAxes : BehaviorCharacterization (Fin 4) 2 where
  score y := ![![0, 0, 1, 1] y, ![0, 1, 0, 1] y]
  score_mem y i := by fin_cases i <;> fin_cases y <;> simp

/-- The reward `b₀ b₁`: `1` at the corner `(1, 1)`, `0` elsewhere. -/
noncomputable def cornerReward (y : Fin 4) : ℝ := cornerAxes.score y 0 * cornerAxes.score y 1

/-- **Sanity check: the two corner axes are independent** under the uniform distribution. So
`AxesIndependent` is satisfiable by a non-constant pair. -/
theorem cornerAxes_independent :
    AxesIndependent (uniformResponses (Fin 4)) (axisFunctions cornerAxes 0)
      (axisFunctions cornerAxes 1) := by
  intro φ ψ
  simp only [expectation_uniformResponses, Fin.sum_univ_four, axisFunctions, cornerAxes]
  simp
  ring

/-- The corner axes are uncorrelated under the uniform distribution. -/
theorem cornerAxes_uncorrelated :
    covariance (uniformResponses (Fin 4)) (axisFunctions cornerAxes 0)
      (axisFunctions cornerAxes 1) = 0 :=
  covariance_eq_zero_of_axesIndependent cornerAxes_independent

/-- Each response has probability `1/4` under the uniform distribution on four responses. -/
theorem uniformResponses_fin4_toReal (y : Fin 4) : (uniformResponses (Fin 4) y).toReal = 1 / 4 := by
  rw [uniformResponses, IsProbabilityVector.toPMF_toReal, uniformVector]
  simp

/-- The tilt of the uniform distribution by the corner reward at strength `log 2` is
`(1/5, 1/5, 1/5, 2/5)`. -/
theorem tilt_corner :
    tilt (fun y => (uniformResponses (Fin 4) y).toReal) cornerReward (Real.log 2) =
      ![1 / 5, 1 / 5, 1 / 5, 2 / 5] := by
  have hexp : ∀ y, Real.exp (Real.log 2 * cornerReward y) = ![1, 1, 1, 2] y := by
    intro y
    fin_cases y <;> simp [cornerReward, cornerAxes, Real.exp_log]
  have hZ : tiltNorm (fun y => (uniformResponses (Fin 4) y).toReal) cornerReward (Real.log 2) =
      5 / 4 := by
    simp only [tiltNorm, uniformResponses_fin4_toReal, hexp, Fin.sum_univ_four]
    simp
    norm_num
  funext y
  rw [tilt_eq, hZ, uniformResponses_fin4_toReal, hexp]
  fin_cases y <;> simp <;> norm_num

/-- **Uncorrelated is not stable under tilting** (item 2b). The corner axes are uncorrelated under
the uniform distribution. After the tilt by `b₀ b₁` at strength `log 2`, their covariance is
`2/5 − (3/5)² = 1/25`. -/
theorem tilt_correlates_axes :
    covariance (uniformResponses (Fin 4)) (axisFunctions cornerAxes 0)
        (axisFunctions cornerAxes 1) = 0 ∧
      covariance (tiltPMF (uniformResponses (Fin 4)) cornerReward (Real.log 2))
        (axisFunctions cornerAxes 0) (axisFunctions cornerAxes 1) = 1 / 25 := by
  refine ⟨cornerAxes_uncorrelated, ?_⟩
  rw [covariance_eq_sub]
  simp only [expectation_tiltPMF, tilt_corner, Fin.sum_univ_four, axisFunctions, cornerAxes]
  simp
  norm_num

end LeanInterp.Homogenization
