import LeanInterp.SpectralIdentifiability.Averaged

/-!
# A nonlinear layer with a rich dictionary

Paper: Dhor and Chen, arXiv 2608.10172, Definition 3.2, Lemma 5.2 and Theorem 5.1.

**The example.** The layer `quadraticLayer` of `Basic` halves `x₀` and sets
`x₁ ← x₁ / 3 + x₀² + u`. The dictionary `(x₀, x₁, x₀², 1)` is rich: its four observables are
linearly independent, and the layer maps their span into itself for every control. The constant
observable matters. Without it the control `u` adds a constant that leaves the span, so the
three-function dictionary of `Basic` satisfies Definition 4.6 but not Koopman invariance
(Definition 4.5). In general, a realisation `Ψ(F) = AΨ + Bu` with `B ≠ 0` is Koopman invariant
only if the span contains the constants.

The pointwise matrix `A_u` is upper triangular with diagonal `(1/2, 1/3, 1/4, 1)`. Its eigenvalue
`1` has the constant observable as eigenfunction, for every control and for the average over a
fair coin flip between the controls `0` and `1`.

## Main declarations

* `quadraticDictionary4`, `quadraticMatrix`: the dictionary and `A_u`.
* `quadraticRich`: the hypotheses of Lemma 5.2 hold in a nonlinear example.
* `quadratic_hasEigenvalue_one`: Theorem 5.1 (d) at a fixed control, in the example.
* `quadratic_averaged_eigenfunction`: Theorem 5.1 (a) and (d) for a two-point control law.
-/

namespace LeanInterp.SpectralIdentifiability

open Matrix MeasureTheory

/-- **The rich dictionary** `(x₀, x₁, x₀², 1)` for `quadraticLayer`. -/
def quadraticDictionary4 (x : Fin 2 → ℝ) : Fin 4 → ℝ := ![x 0, x 1, x 0 ^ 2, 1]

/-- **The pointwise Koopman matrix** of `quadraticLayer` at control `u`. -/
noncomputable def quadraticMatrix (u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 2, 0, 0, 0; 0, 1 / 3, 1, u; 0, 0, 1 / 4, 0; 0, 0, 0, 1]

/-- The layer moves the rich dictionary by `A_u`, for every control. -/
theorem quadratic_realisesAt (u : ℝ) :
    RealisesAt quadraticLayer quadraticDictionary4 u (quadraticMatrix u) := by
  intro x
  ext i
  fin_cases i <;>
    simp [quadraticLayer, quadraticDictionary4, quadraticMatrix] <;> ring

/-- The four observables `x₀, x₁, x₀², 1` are linearly independent. We evaluate a vanishing
combination at the states `0`, `(1, 0)`, `(-1, 0)` and `(0, 1)`. -/
theorem quadraticDictionary4_linearIndependent :
    LinearIndependent ℝ (coordinate quadraticDictionary4) := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have heval : ∀ x : Fin 2 → ℝ, g 0 * x 0 + g 1 * x 1 + g 2 * x 0 ^ 2 + g 3 = 0 := by
    intro x
    have h := congrFun hg x
    simp [coordinate, quadraticDictionary4, Fin.sum_univ_succ] at h
    linarith
  have h0 := heval ![0, 0]
  have h1 := heval ![1, 0]
  have h2 := heval ![-1, 0]
  have h3 := heval ![0, 1]
  simp at h0 h1 h2 h3
  intro i
  fin_cases i <;> simp <;> linarith

/-- **Sanity check for Lemma 5.2 and Theorem 5.1.** The nonlinear `quadraticLayer` with the
dictionary `(x₀, x₁, x₀², 1)` is dictionary-rich: (DR1) and (DR2) both hold. -/
theorem quadraticRich : DictionaryRich quadraticLayer quadraticDictionary4 :=
  ⟨quadraticDictionary4_linearIndependent,
    koopmanInvariant_iff_exists_realisesAt.2 fun u => ⟨_, quadratic_realisesAt u⟩⟩

/-- **Theorem 5.1 (d) in the example.** The eigenvalue `1` of `A_u` is an eigenvalue of the
Koopman operator `K_u`. The last row of `1 - A_u` vanishes. -/
theorem quadratic_hasEigenvalue_one (u : ℝ) :
    (koopmanAt (𝕜 := ℝ) quadraticLayer u).HasEigenvalue 1 := by
  refine hasEigenvalue_koopmanAt quadraticDictionary4_linearIndependent
    (quadratic_realisesAt u) (det_eq_zero_of_row_eq_zero 3 fun j => ?_)
  fin_cases j <;> simp [quadraticMatrix]

/-- **A fair coin flip between the controls `0` and `1`.** -/
noncomputable def coinControl : Measure ℝ :=
  (1 / 2 : ENNReal) • (Measure.dirac 0 + Measure.dirac 1)

/-- The coin-flip law has total mass `1`. -/
theorem coinControl_real_univ : coinControl.real Set.univ = 1 := by
  simp only [Measure.real, coinControl, smul_apply, add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, one_add_one_eq_two]
  rw [ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_one]

/-- Every function of the control is integrable for the coin-flip law. -/
theorem integrable_coinControl (f : ℝ → ℝ) : Integrable f coinControl := by
  refine Integrable.smul_measure (Integrable.add_measure ?_ ?_) (by simp)
  · exact integrable_dirac eNorm_lt_top
  · exact integrable_dirac eNorm_lt_top

/-- **Theorem 5.1 (a) and (d) for a two-point control law.** With controls `0` and `1` equally
likely, the constant observable is an eigenfunction of the averaged Koopman operator with
eigenvalue `1`. Its coefficient vector `e₃` is a left eigenvector of the averaged matrix. -/
theorem quadratic_averaged_eigenfunction :
    averagedKoopman coinControl quadraticLayer (fun x => Pi.single 3 1 ⬝ᵥ quadraticDictionary4 x)
      = (1 : ℝ) • fun x => Pi.single 3 1 ⬝ᵥ quadraticDictionary4 x := by
  refine (averagedKoopman_eigenfunction coinControl quadraticDictionary4_linearIndependent
    quadratic_realisesAt (fun i j => integrable_coinControl _) (by simp) ?_).2
  ext j
  fin_cases j <;>
    simp [averagedMatrix, quadraticMatrix, vecMul, dotProduct, Fin.sum_univ_succ,
      coinControl_real_univ]

end LeanInterp.SpectralIdentifiability
