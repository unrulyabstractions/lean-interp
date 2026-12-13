import LeanInterp.QueerSpectral.Reweighting
import LeanInterp.Bridges.HomogenizationTilt

/-!
# A tilted archive sees no new directions

The library proves that tilting a model never creates support
(`LeanInterp.Bridges.tilt_eq_zero_of_eq_zero`): a response with no base mass has no tilted mass.
Here we read the same fact geometrically. Weight the records `x_y` of an archive by a model `P`,
then by its tilt `P_t ∝ P e^{t r}`. Every direction that the second moment of `P` misses is
missed by the second moment of the tilt. A tilt can reorient the archive inside what it already
spans. It cannot reach a direction the archive never recorded.

## Main declarations

* `weightedMoment_tilt_mulVec_eq_zero`: the kernel of `M_P` lies in the kernel of `M_{P_t}`.
-/

namespace LeanInterp.QueerSpectral

open Matrix LeanInterp.Bridges

/-- **A tilted archive sees no new directions** (target T4, applied to tilts). If `P ≥ 0` and
`M_P v = 0`, then `M_{P_t} v = 0` for every reward `r` and every tilt strength `t`. -/
theorem weightedMoment_tilt_mulVec_eq_zero {d : ℕ} {Y : Type*} [Fintype Y] {P : Y → ℝ}
    (hP : ∀ y, 0 ≤ P y) (r : Y → ℝ) (t : ℝ) (x : Y → Fin d → ℝ) {v : Fin d → ℝ}
    (hv : weightedMoment P x *ᵥ v = 0) : weightedMoment (tilt P r t) x *ᵥ v = 0 :=
  weightedMoment_mulVec_eq_zero hP (fun _ h => tilt_eq_zero_of_eq_zero h) hv

/-- Sanity: the model `(1, 0)` on two records `e₀`, `e₁` of `ℝ²` is nonnegative, and `e₁` lies in
the kernel of its second moment, so the tilt of `(1, 0)` by any reward also misses `e₁`. -/
theorem weightedMoment_tilt_example (r : Fin 2 → ℝ) (t : ℝ) :
    weightedMoment (tilt ![(1 : ℝ), 0] r t) ![![1, 0], ![0, 1]] *ᵥ ![0, 1] = 0 :=
  weightedMoment_tilt_mulVec_eq_zero (fun y => by fin_cases y <;> norm_num) r t _
    weightedMoment_hypotheses.2.2

end LeanInterp.QueerSpectral
