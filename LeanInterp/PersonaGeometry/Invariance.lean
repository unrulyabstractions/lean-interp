import LeanInterp.PersonaGeometry.Readings

/-!
# Invariances of the readings (Rios-Sialer, *Breaking Character*, Eqs. 1 and 6 to 13)

The readings should not depend on how we draw the activation space. We check four operations on a
`PersonaShift`.

* **Translating the whole space** by `t` (baseline, organism and default role): every reading is
  unchanged (`translateAll_readings`). The assistant axis is a difference of points, so it ignores
  re-centering (`assistantAxis_add_const`).
* **A linear isometry** of the whole space, for example a rotation: every reading is unchanged
  (`mapAll_readings`).
* **Scaling the whole space** by `c > 0`: every reading is unchanged (`scaleAll_readings`).
* **A common shift of the organism** by `t`, which adds `t` to every drift: the axial contraction
  and the distance matrices are unchanged (`shiftOrganism_invariants`). The readings built from the
  cosine `aᵣ` are not: `Counterexamples.lean` moves `ϑ`, `λ`, `ξ_A` and `δ_A`.

The LessWrong post that preceded the paper defines the along-axis component as the raw projection
`aᵢ = ⟨sᵢ, v⟩` and the **role excess** `ξᵢ = aᵢ − medianᵣ aᵣ`. That excess ignores a common shift
of the organism (`roleExcess_shiftOrganism`). The paper's cosine version does not.

The two parameter-space metrics of Eq. 13 are cosines. They ignore positive scaling, change sign
under negation and ignore isometries (`cosine_smul_left`, `cosine_neg_left`, `cosine_map`). So
`ω` does not see the LoRA scale `α / r` of a weight update.

## Main declarations

* `PersonaShift.translateAll`, `mapAll`, `scaleAll`, `shiftOrganism`.
* `translateAll_readings`, `mapAll_readings`, `scaleAll_readings`, `shiftOrganism_invariants`.
* `roleExcess`, `roleExcess_shiftOrganism`.
* `cosine_smul_left`, `cosine_smul_right`, `cosine_neg_left`, `cosine_comm`, `cosine_map`,
  `weightOverlap_smul_left`.
-/

namespace LeanInterp.PersonaGeometry

open Finset RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {R : Type*} [Fintype R]

/-! ### Means of clouds -/

/-- Translating a cloud translates its mean, on a nonempty cast. -/
theorem castMeanVec_add_const [Nonempty R] (cloud : R → E) (t : E) :
    castMeanVec (fun r => cloud r + t) = castMeanVec cloud + t := by
  have hn : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [castMeanVec, sum_add_distrib, sum_const, card_univ, smul_add,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- A linear map commutes with the mean of a cloud. -/
theorem castMeanVec_map (Q : E →ₗᵢ[ℝ] F) (cloud : R → E) :
    castMeanVec (fun r => Q (cloud r)) = Q (castMeanVec cloud) := by
  simp only [castMeanVec, map_smul, map_sum]

/-- Scaling a cloud scales its mean. -/
theorem castMeanVec_smul (c : ℝ) (cloud : R → E) :
    castMeanVec (fun r => c • cloud r) = c • castMeanVec cloud := by
  simp only [castMeanVec, ← smul_sum, smul_comm c]

/-- **The assistant axis ignores re-centering**: translating the default role and the cast by the
same vector leaves `v` unchanged. -/
theorem assistantAxis_add_const [Nonempty R] (dflt : E) (cloud : R → E) (t : E) :
    assistantAxis (dflt + t) (fun r => cloud r + t) = assistantAxis dflt cloud := by
  rw [assistantAxis, castMeanVec_add_const, add_sub_add_right_eq_sub, assistantAxis]

/-! ### Cosines (Eq. 13) -/

/-- The cosine is symmetric. -/
theorem cosine_comm (x y : E) : cosine x y = cosine y x := by
  rw [cosine, cosine, real_inner_comm, mul_comm]

/-- **The cosine ignores a positive scaling** of its first vector. -/
theorem cosine_smul_left {c : ℝ} (hc : 0 < c) (x y : E) : cosine (c • x) y = cosine x y := by
  rw [cosine, cosine, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hc.le, mul_assoc,
    mul_div_mul_left _ _ hc.ne']

/-- **The cosine ignores a positive scaling** of its second vector. -/
theorem cosine_smul_right {c : ℝ} (hc : 0 < c) (x y : E) : cosine x (c • y) = cosine x y := by
  rw [cosine_comm, cosine_smul_left hc, cosine_comm]

/-- **Negating one vector flips the sign of the cosine.** -/
theorem cosine_neg_left (x y : E) : cosine (-x) y = -cosine x y := by
  rw [cosine, cosine, inner_neg_left, norm_neg, neg_div]

/-- **The cosine ignores a linear isometry** applied to both vectors. -/
theorem cosine_map (Q : E →ₗᵢ[ℝ] F) (x y : E) : cosine (Q x) (Q y) = cosine x y := by
  rw [cosine, cosine, LinearIsometry.inner_map_map, LinearIsometry.norm_map,
    LinearIsometry.norm_map]

/-- **The weight-update overlap ignores the scale of a weight update.** Rescaling a LoRA update by
its factor `α / r > 0` leaves `ω` unchanged. -/
theorem weightOverlap_smul_left {c : ℝ} (hc : 0 < c) (ΔWi ΔWj : E) :
    weightOverlap (c • ΔWi) ΔWj = weightOverlap ΔWi ΔWj :=
  cosine_smul_left hc ΔWi ΔWj

namespace PersonaShift

/-! ### Translating the whole space -/

/-- Translate the baseline, the organism and the default role by one vector `t`. -/
def translateAll (t : E) (P : PersonaShift R E) : PersonaShift R E :=
  ⟨fun r => P.base r + t, fun r => P.organism r + t, P.baseDefault + t⟩

/-- **Translating the whole space changes no reading.** The axis, the drifts, the along-axis
components, the on-axis shifts, the three deformation readings and both distance matrices stay
the same. The on-axis positions move by the constant `⟨t, v̂⟩`. -/
theorem translateAll_readings [Nonempty R] (t : E) (P : PersonaShift R E) :
    (P.translateAll t).axis = P.axis ∧ (P.translateAll t).drift = P.drift ∧
      (P.translateAll t).along = P.along ∧
      (P.translateAll t).orientationDistortion = P.orientationDistortion ∧
      (P.translateAll t).radialDistortion = P.radialDistortion ∧
      (P.translateAll t).axialContraction = P.axialContraction ∧
      distMatrix (P.translateAll t).base = distMatrix P.base ∧
      distMatrix (P.translateAll t).organism = distMatrix P.organism := by
  have hax : (P.translateAll t).axis = P.axis := assistantAxis_add_const _ _ _
  have hdr : (P.translateAll t).drift = P.drift := by
    funext r
    simp only [drift, translateAll, add_sub_add_right_eq_sub]
  have hu : (P.translateAll t).unitAxis = P.unitAxis := by rw [unitAxis, hax, unitAxis]
  have hal : (P.translateAll t).along = P.along := by
    funext r
    rw [along, hdr, hu, along]
  have hsh : (P.translateAll t).axialShift = P.axialShift := by
    funext r
    rw [axialShift, hdr, hu, axialShift]
  have hpos : (P.translateAll t).position = fun r => P.position r + ⟪t, P.unitAxis⟫ := by
    funext r
    rw [position, hu]
    simp only [translateAll, inner_add_left, position]
  refine ⟨hax, hdr, hal, by rw [orientationDistortion, hal, orientationDistortion],
    by rw [radialDistortion, hdr, radialDistortion], ?_, ?_, ?_⟩
  · rw [axialContraction, hpos, hsh, castCov_add_const_left, castVar_add_const, axialContraction]
  · funext r s
    simp only [distMatrix, translateAll, dist_add_right]
  · funext r s
    simp only [distMatrix, translateAll, dist_add_right]

/-! ### A linear isometry of the whole space -/

/-- Apply a linear isometry `Q : E → F` to the baseline, the organism and the default role. -/
def mapAll (Q : E →ₗᵢ[ℝ] F) (P : PersonaShift R E) : PersonaShift R F :=
  ⟨fun r => Q (P.base r), fun r => Q (P.organism r), Q P.baseDefault⟩

/-- **A linear isometry, for example a rotation, changes no reading.** The along-axis components,
the on-axis positions and shifts, the three deformation readings and both distance matrices stay
the same. -/
theorem mapAll_readings (Q : E →ₗᵢ[ℝ] F) (P : PersonaShift R E) :
    (P.mapAll Q).along = P.along ∧ (P.mapAll Q).position = P.position ∧
      (P.mapAll Q).axialShift = P.axialShift ∧
      (P.mapAll Q).orientationDistortion = P.orientationDistortion ∧
      (P.mapAll Q).radialDistortion = P.radialDistortion ∧
      (P.mapAll Q).axialContraction = P.axialContraction ∧
      distMatrix (P.mapAll Q).base = distMatrix P.base ∧
      distMatrix (P.mapAll Q).organism = distMatrix P.organism := by
  have hax : (P.mapAll Q).axis = Q P.axis := by
    simp only [axis, assistantAxis, mapAll, castMeanVec_map, map_sub]
  have hu : (P.mapAll Q).unitAxis = Q P.unitAxis := by
    simp only [unitAxis, unitVec, hax, LinearIsometry.norm_map, map_smul]
  have hdr : ∀ r, (P.mapAll Q).drift r = Q (P.drift r) := fun r => by
    simp only [drift, mapAll, map_sub]
  have hal : (P.mapAll Q).along = P.along := by
    funext r
    rw [along, hdr, hu, LinearIsometry.inner_map_map, LinearIsometry.norm_map, along]
  have hpos : (P.mapAll Q).position = P.position := by
    funext r
    rw [position, hu]
    simp only [mapAll, LinearIsometry.inner_map_map, position]
  have hsh : (P.mapAll Q).axialShift = P.axialShift := by
    funext r
    rw [axialShift, hdr, hu, LinearIsometry.inner_map_map, axialShift]
  have hnorm : (fun r => ‖(P.mapAll Q).drift r‖) = fun r => ‖P.drift r‖ := by
    funext r
    rw [hdr, LinearIsometry.norm_map]
  refine ⟨hal, hpos, hsh, by rw [orientationDistortion, hal, orientationDistortion],
    by rw [radialDistortion, hnorm, radialDistortion],
    by rw [axialContraction, hpos, hsh, axialContraction], ?_, ?_⟩
  · funext r s
    simp only [distMatrix, mapAll, LinearIsometry.dist_map]
  · funext r s
    simp only [distMatrix, mapAll, LinearIsometry.dist_map]

/-! ### Scaling the whole space -/

/-- Scale the baseline, the organism and the default role by `c`. -/
def scaleAll (c : ℝ) (P : PersonaShift R E) : PersonaShift R E :=
  ⟨fun r => c • P.base r, fun r => c • P.organism r, c • P.baseDefault⟩

/-- **Scaling the whole space by `c > 0` changes no reading.** The along-axis components and the
three deformation readings stay the same. Both distance matrices scale by `c`, which keeps every
set of nearest roles (`isNearestSet_smul`). -/
theorem scaleAll_readings {c : ℝ} (hc : 0 < c) (P : PersonaShift R E) :
    (P.scaleAll c).along = P.along ∧
      (P.scaleAll c).orientationDistortion = P.orientationDistortion ∧
      (P.scaleAll c).radialDistortion = P.radialDistortion ∧
      (P.scaleAll c).axialContraction = P.axialContraction ∧
      distMatrix (P.scaleAll c).base = (fun r s => c * distMatrix P.base r s) ∧
      distMatrix (P.scaleAll c).organism = (fun r s => c * distMatrix P.organism r s) := by
  have hax : (P.scaleAll c).axis = c • P.axis := by
    simp only [axis, assistantAxis, scaleAll, castMeanVec_smul, smul_sub]
  have hu : (P.scaleAll c).unitAxis = P.unitAxis := by
    simp only [unitAxis, unitVec, hax, norm_smul, Real.norm_of_nonneg hc.le, smul_smul,
      mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  have hdr : ∀ r, (P.scaleAll c).drift r = c • P.drift r := fun r => by
    simp only [drift, scaleAll, smul_sub]
  have hnorm : ∀ r, ‖(P.scaleAll c).drift r‖ = c * ‖P.drift r‖ := fun r => by
    rw [hdr, norm_smul, Real.norm_of_nonneg hc.le]
  have hal : (P.scaleAll c).along = P.along := by
    funext r
    rw [along, hnorm, hdr, hu, real_inner_smul_left, mul_div_mul_left _ _ hc.ne', along]
  have hpos : (P.scaleAll c).position = fun r => c * P.position r := by
    funext r
    rw [position, hu]
    simp only [scaleAll, real_inner_smul_left, position]
  have hsh : (P.scaleAll c).axialShift = fun r => c * P.axialShift r := by
    funext r
    rw [axialShift, hdr, hu, real_inner_smul_left, axialShift]
  refine ⟨hal, by rw [orientationDistortion, hal, orientationDistortion], ?_, ?_, ?_, ?_⟩
  · rw [radialDistortion, funext hnorm, castSd_smul, castMean_mul_left, abs_of_pos hc,
      mul_div_mul_left _ _ hc.ne', radialDistortion]
  · rw [axialContraction, hpos, hsh, castCov_smul_left, castCov_smul_right, castVar_smul,
      axialContraction]
    by_cases hv : castVar P.position = 0
    · rw [hv]
      simp
    · field_simp
  · funext r s
    simp only [distMatrix, scaleAll, dist_smul₀, Real.norm_of_nonneg hc.le]
  · funext r s
    simp only [distMatrix, scaleAll, dist_smul₀, Real.norm_of_nonneg hc.le]

/-! ### A common shift of the organism -/

/-- Add one vector `t` to every organism vector, which adds `t` to every drift. -/
def shiftOrganism (t : E) (P : PersonaShift R E) : PersonaShift R E :=
  ⟨P.base, fun r => P.organism r + t, P.baseDefault⟩

/-- **A common shift of the organism keeps `ζ` and the distance matrices.** The on-axis shifts move
by the constant `⟨t, v̂⟩`, and the covariance ignores constants. -/
theorem shiftOrganism_invariants [Nonempty R] (t : E) (P : PersonaShift R E) :
    (P.shiftOrganism t).axialContraction = P.axialContraction ∧
      distMatrix (P.shiftOrganism t).base = distMatrix P.base ∧
      distMatrix (P.shiftOrganism t).organism = distMatrix P.organism := by
  have hu : (P.shiftOrganism t).unitAxis = P.unitAxis := rfl
  have hsh : (P.shiftOrganism t).axialShift = fun r => P.axialShift r + ⟪t, P.unitAxis⟫ := by
    funext r
    rw [axialShift, hu]
    simp only [drift, shiftOrganism, add_sub_right_comm, inner_add_left, axialShift]
  refine ⟨?_, rfl, ?_⟩
  · rw [axialContraction, hsh, castCov_add_const_right]
    rfl
  · funext r s
    simp only [distMatrix, shiftOrganism, dist_add_right]

/-! ### The role excess of the LessWrong post -/

/-- The raw projection `aᵢ = ⟨sᵢ, v⟩` of the LessWrong post. -/
noncomputable def projection (P : PersonaShift R E) (r : R) : ℝ := ⟪P.drift r, P.axis⟫

/-- **The role excess** `ξᵢ = aᵢ − medianᵣ aᵣ` of the LessWrong post, with the raw projection, for
a median `m` of the projections. -/
noncomputable def roleExcess (P : PersonaShift R E) (i : R) (m : ℝ) : ℝ := P.projection i - m

/-- **The role excess ignores a common shift of the organism.** Every projection moves by
`c = ⟨t, v⟩`, a median moves with it, and the difference stays. -/
theorem roleExcess_shiftOrganism (t : E) (P : PersonaShift R E) (i : R) {m : ℝ}
    (hm : IsCastMedian P.projection m) :
    IsCastMedian (P.shiftOrganism t).projection (m + ⟪t, P.axis⟫) ∧
      (P.shiftOrganism t).roleExcess i (m + ⟪t, P.axis⟫) = P.roleExcess i m := by
  have hproj : (P.shiftOrganism t).projection = fun r => P.projection r + ⟪t, P.axis⟫ := by
    funext r
    simp only [projection, drift, shiftOrganism, axis, add_sub_right_comm, inner_add_left]
  refine ⟨by rw [hproj, isCastMedian_add_const]; exact hm, ?_⟩
  rw [roleExcess, hproj, roleExcess]
  ring

end PersonaShift

end LeanInterp.PersonaGeometry
