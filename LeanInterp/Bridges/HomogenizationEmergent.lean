import LeanInterp.Bridges.HomogenizationModular

/-!
# Bridge: emergent homogenization (Rios-Sialer, Section 8)

A reward that reads only the targeted axes `B_T` can still homogenize the protected axes `B_U`.
We call this **emergent homogenization**, by analogy with emergent misalignment, where a narrow
fine-tune changes behavior far from its target. `HomogenizationModular.lean` shows that the
protected law stays fixed exactly when `B_U` is independent of `B_T` under the base model. Here
`B_U` and `B_T` may be dependent, and the protected axes are dragged along.

Let the base `P₀` have full support and let the targeted reward `R = g ∘ B_T` attain its maximum
`M`. The **targeted maximizers** are the responses with `R = M`. As `β → ∞`:

* `tendsto_expectation_tiltPMF_atTop`, `tendsto_map_tiltPMF_atTop`: every mean, and the law of
  every behavior, tends to its value under `P₀(· | R = M)`, the base model conditioned on the
  targeted maximizers (`argmaxPMF`).
* `emergent_homogenization`: **the protected diversity tends to the within-maximizer spread**
  `E[∂_U² | R = M]`, the mean square deviance of `B_U` under `P₀(· | R = M)` from its own
  default. It tends to `0` exactly when `B_U` is constant on the targeted maximizers, even
  though `R` never reads `B_U`.
* `map_argmaxPMF_of_behaviorIndependent`, `meanSqDeviance_argmaxPMF_of_independent`: under
  independence the conditioned protected law is the base protected law, so the limit keeps the
  base protected diversity.
* `not_behaviorIndependent_of_emergent_collapse`: full emergent homogenization of a protected
  axis that was diverse under `P₀` forces dependence between `B_U` and `B_T`.

The concrete two-axis example is in `HomogenizationModularExamples.lean`.
-/

namespace LeanInterp.Bridges

open Finset Real Filter Topology LeanInterp LeanInterp.Homogenization

variable {Y : Type*} [Fintype Y] {n m : ℕ} {α γ : Type*}

/-! ### Every behavior converges to its conditional law given the maximizers -/

section Limit

variable (P : PMF Y) (hP : ∀ y, P y ≠ 0) {r : Y → ℝ} {M : ℝ} (hM : ∀ y, r y ≤ M)
  (hA : ∃ y, r y = M)
include hM

/-- **Every mean converges to its conditional mean given the maximizers.** As `β → ∞`,
`E_β[f] → E₀[f | r = M]`. -/
theorem tendsto_expectation_tiltPMF_atTop (f : Y → ℝ) :
    Tendsto (fun β => expectation (tiltPMF P r β) f) atTop
      (𝓝 (expectation (argmaxPMF P hP r M hA) f)) := by
  simp only [expectation_eq_sum]
  exact tendsto_finsetSum _ fun y _ => (tendsto_tiltPMF_atTop P hP hM hA y).mul_const (f y)

/-- **The law of every behavior converges to its conditional law given the maximizers.** For a
behavior `U` and each value `a`, `P_β(U = a) → P₀(U = a | r = M)`. -/
theorem tendsto_map_tiltPMF_atTop (U : Y → α) (a : α) :
    Tendsto (fun β => ((tiltPMF P r β).map U a).toReal) atTop
      (𝓝 (((argmaxPMF P hP r M hA).map U a).toReal)) := by
  classical
  simp only [map_toReal_eq_expectation]
  exact tendsto_expectation_tiltPMF_atTop P hP hM hA _

end Limit

/-! ### Emergent homogenization -/

section Emergent

variable (P : PMF Y) (hP : ∀ y, P y ≠ 0) {nT : ℕ} (BT : BehaviorCharacterization Y nT)
  (BU : BehaviorCharacterization Y m) {g : (Fin nT → ℝ) → ℝ} {M : ℝ}
  (hM : ∀ y, g (BT.score y) ≤ M) (hA : ∃ y, g (BT.score y) = M)
include hP hM hA

/-- **Emergent homogenization.** Let `P₀` have full support, let the targeted reward
`R = g ∘ B_T` attain its maximum `M`, and let the protected characterization `B_U` have at least
one axis. As `β → ∞`:

1. the protected default tends to the default of `P₀(· | R = M)`;
2. the protected mean square deviance tends to `E[∂_U² | R = M]`, the mean square deviance of
   `B_U` under `P₀(· | R = M)`;
3. the protected mean square deviance tends to `0` exactly when `B_U` takes one value on all
   targeted maximizers.

The reward never reads `B_U`. -/
theorem emergent_homogenization (hm : 0 < m) :
    Tendsto (fun β => defaultBehavior (tiltPMF P (fun y => g (BT.score y)) β) BU) atTop
        (𝓝 (defaultBehavior (argmaxPMF P hP (fun y => g (BT.score y)) M hA) BU)) ∧
      Tendsto (fun β => meanSqDeviance (tiltPMF P (fun y => g (BT.score y)) β) BU) atTop
        (𝓝 (meanSqDeviance (argmaxPMF P hP (fun y => g (BT.score y)) M hA) BU)) ∧
      (Tendsto (fun β => meanSqDeviance (tiltPMF P (fun y => g (BT.score y)) β) BU) atTop
          (𝓝 0) ↔
        ∀ y z, g (BT.score y) = M → g (BT.score z) = M → BU.score y = BU.score z) :=
  ⟨tendsto_pi_nhds.2 fun _ => tendsto_expectation_tiltPMF_atTop P hP hM hA _,
    tendsto_meanSqDeviance_tilt_atTop P hP hM hA BU,
    tendsto_meanSqDeviance_tilt_atTop_zero_iff P hP hM hA BU hm⟩

/-- **Under independence the conditioned protected law is the base protected law.** If `B_U`
is independent of `B_T` under `P₀`, then conditioning on the targeted maximizers does not change
the law of `B_U`. The tilted laws are all equal to the base law and converge to the conditioned
one. -/
theorem map_argmaxPMF_of_behaviorIndependent (h : BehaviorIndependent P BU.score BT.score) :
    (argmaxPMF P hP (fun y => g (BT.score y)) M hA).map BU.score = P.map BU.score := by
  ext a
  have hlim := tendsto_map_tiltPMF_atTop P hP hM hA BU.score a
  simp only [map_tiltPMF_of_behaviorIndependent P h g] at hlim
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ a),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top (P.map BU.score) a),
    tendsto_nhds_unique hlim tendsto_const_nhds]

/-- **Under independence the limit keeps the base protected diversity.** The within-maximizer
spread of `B_U` equals its base mean square deviance. -/
theorem meanSqDeviance_argmaxPMF_of_independent (h : BehaviorIndependent P BU.score BT.score) :
    meanSqDeviance (argmaxPMF P hP (fun y => g (BT.score y)) M hA) BU = meanSqDeviance P BU := by
  have hlim := tendsto_meanSqDeviance_tilt_atTop P hP hM hA BU
  simp only [meanSqDeviance_tilt_of_independent P h g] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **Full emergent collapse needs dependence.** If the protected mean square deviance is
positive under `P₀` and tends to `0` under the targeted tilt, then `B_U` is not independent of
`B_T` under `P₀`. -/
theorem not_behaviorIndependent_of_emergent_collapse (hpos : 0 < meanSqDeviance P BU)
    (hcollapse : Tendsto (fun β => meanSqDeviance (tiltPMF P (fun y => g (BT.score y)) β) BU)
      atTop (𝓝 0)) :
    ¬ BehaviorIndependent P BU.score BT.score := fun h => by
  have hlim := tendsto_meanSqDeviance_tilt_atTop P hP hM hA BU
  rw [meanSqDeviance_argmaxPMF_of_independent P hP BT BU hM hA h] at hlim
  exact hpos.ne' (tendsto_nhds_unique hlim hcollapse)

end Emergent

end LeanInterp.Bridges
