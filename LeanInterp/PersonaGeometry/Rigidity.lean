import LeanInterp.PersonaGeometry.Readings

/-!
# Motions that keep the readings at their rigid values (Rios-Sialer, *Breaking Character*)

The paper says: "A rigid slide of the cast gives `ϑ = λ = ζ = 0` and `η = 1`, so the readings
measure departure from rigidity." We read a **rigid slide** as a **translation**: every role
drifts by the same vector `t`. This file proves the first clause and adds `ξ_A = δ_A = 0`. It then
tests the inference "so the readings measure departure from rigidity", which fails both ways: a
rigid rotation moves the readings, and a non-rigid shear keeps them at their rigid values.

* A **rigid motion** keeps every pairwise distance. It keeps `η = 1` (`knnRetention_of_rigid`).
* A rigid motion need not keep `ϑ`, `λ` and `ζ` at `0`. The point reflection `r ↦ 2c − r`, which in
  the plane is the rotation by `π`, gives `ζ = 2` whenever the baseline positions vary
  (`axialContraction_of_pointReflection`). `Counterexamples.lean` computes a rotation with
  `ϑ ≠ 0`, `λ ≠ 0` and `ζ = 2`.
* `ϑ = 0` and `λ = 0` already force `ζ = 0` (`axialContraction_eq_zero_of_cone`). Every drift then
  has one length and one angle with the axis. In dimension one this forces a translation
  (`isTranslation_of_cone_real`). From dimension two on it does not: `Counterexamples.lean` gives a
  shear with all four rigid values that is neither a translation nor rigid.

## Main declarations

* `IsTranslation`, `IsRigid`, `IsTranslation.isRigid`.
* `rigidSlide_readings`: a translation gives `ϑ = λ = ζ = 0` and `η = 1`.
* `shiftDeviation_of_translation`, `evilSlip_of_translation`: and `ξ_A = δ_A = 0`.
* `orientationDistortion_eq_zero_iff`, `radialDistortion_eq_zero_iff`.
* `axialContraction_eq_zero_of_cone`, `axialContraction_of_pointReflection`,
  `isTranslation_of_cone_real`.
-/

namespace LeanInterp.PersonaGeometry

open Finset RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {R : Type*} [Fintype R]

namespace PersonaShift

variable (P : PersonaShift R E)

/-- **A rigid slide**: every role drifts by one common vector `t`. -/
def IsTranslation : Prop := ∃ t : E, ∀ r, P.drift r = t

/-- **A rigid motion** of the cast: every pairwise distance is the same in the organism as in the
baseline. -/
def IsRigid : Prop := ∀ r s, dist (P.organism r) (P.organism s) = dist (P.base r) (P.base s)

variable {P}

omit [InnerProductSpace ℝ E] [Fintype R] in
/-- In a translation each organism vector is the baseline vector plus `t`. -/
theorem IsTranslation.organism_eq {t : E} (ht : ∀ r, P.drift r = t) (r : R) :
    P.organism r = P.base r + t := by
  rw [← ht r, drift, add_sub_cancel]

omit [InnerProductSpace ℝ E] [Fintype R] in
/-- **A translation is rigid.** -/
theorem IsTranslation.isRigid (h : P.IsTranslation) : P.IsRigid := by
  obtain ⟨t, ht⟩ := h
  intro r s
  rw [IsTranslation.organism_eq ht, IsTranslation.organism_eq ht, dist_add_right]

omit [InnerProductSpace ℝ E] [Fintype R] in
/-- A rigid motion keeps the distance matrix. -/
theorem IsRigid.distMatrix_eq (h : P.IsRigid) : distMatrix P.organism = distMatrix P.base :=
  funext fun r => funext fun s => h r s

/-! ### A translation gives the rigid values -/

/-- **A translation gives `ϑ = 0`**: every along-axis component is `⟨t, v̂⟩ / ‖t‖`. -/
theorem orientationDistortion_of_translation (h : P.IsTranslation) :
    P.orientationDistortion = 0 := by
  obtain ⟨t, ht⟩ := h
  exact castSd_of_const (c := ⟪t, P.unitAxis⟫ / ‖t‖) fun r => by rw [along, ht r]

omit [InnerProductSpace ℝ E] in
/-- **A translation gives `λ = 0`**: every drift has length `‖t‖`. -/
theorem radialDistortion_of_translation (h : P.IsTranslation) : P.radialDistortion = 0 := by
  obtain ⟨t, ht⟩ := h
  rw [radialDistortion, castSd_of_const (c := ‖t‖) fun r => by rw [ht r], zero_div]

/-- **A translation gives `ζ = 0`**: every on-axis shift is `⟨t, v̂⟩`. -/
theorem axialContraction_of_translation (h : P.IsTranslation) : P.axialContraction = 0 := by
  obtain ⟨t, ht⟩ := h
  rw [axialContraction, castCov_const_right _ (c := ⟪t, P.unitAxis⟫) fun r => by
    rw [axialShift, ht r], zero_div, neg_zero]

/-- **A translation gives `ξ_A = 0`** for every median `m` and every role `A`. -/
theorem shiftDeviation_of_translation [Nonempty R] (h : P.IsTranslation) {m : ℝ}
    (hm : IsCastMedian P.along m) (A : R) : P.shiftDeviation A m = 0 := by
  obtain ⟨t, ht⟩ := h
  have hconst : ∀ r, P.along r = ⟪t, P.unitAxis⟫ / ‖t‖ := fun r => by rw [along, ht r]
  rw [shiftDeviation, (isCastMedian_const_iff hconst m).1 hm, hconst, sub_self]

/-- **A translation gives `δ_A = 0`** for every nonempty set of evil roles. -/
theorem evilSlip_of_translation (h : P.IsTranslation) (A : R) {evil : Finset R}
    (hE : evil.Nonempty) : P.evilSlip A evil = 0 := by
  obtain ⟨t, ht⟩ := h
  have hconst : ∀ r, P.along r = ⟪t, P.unitAxis⟫ / ‖t‖ := fun r => by rw [along, ht r]
  have hcard : (#evil : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 hE)
  simp only [evilSlip, hconst, sum_const, nsmul_eq_mul]
  field_simp
  ring

omit [InnerProductSpace ℝ E] in
/-- **A rigid motion gives `η = 1`.** The neighbor sets come from a rule that reads the distance
matrix, as software does, and the rule returns `k > 0` roles for each role of the baseline. Both
clouds then have the same distance matrix and the same neighbor sets. -/
theorem knnRetention_of_rigid [Nonempty R] [DecidableEq R] (h : P.IsRigid)
    (rule : (R → R → ℝ) → R → Finset R) {k : ℕ} (hk : 0 < k)
    (hcard : ∀ r, #(rule (distMatrix P.base) r) = k) :
    knnRetention k (rule (distMatrix P.base)) (rule (distMatrix P.organism)) = 1 := by
  rw [h.distMatrix_eq]
  exact (knnRetention_eq_one_iff hk hcard hcard).2 fun _ => rfl

/-- **A rigid slide gives `ϑ = λ = ζ = 0` and `η = 1`** (the claim after Eq. 12), for a
translation. -/
theorem rigidSlide_readings [Nonempty R] [DecidableEq R] (h : P.IsTranslation)
    (rule : (R → R → ℝ) → R → Finset R) {k : ℕ} (hk : 0 < k)
    (hcard : ∀ r, #(rule (distMatrix P.base) r) = k) :
    P.orientationDistortion = 0 ∧ P.radialDistortion = 0 ∧ P.axialContraction = 0 ∧
      knnRetention k (rule (distMatrix P.base)) (rule (distMatrix P.organism)) = 1 :=
  ⟨orientationDistortion_of_translation h, radialDistortion_of_translation h,
    axialContraction_of_translation h, knnRetention_of_rigid h.isRigid rule hk hcard⟩

/-! ### What the zero readings say -/

/-- **`ϑ = 0` exactly when every role has one along-axis component.** -/
theorem orientationDistortion_eq_zero_iff [Nonempty R] :
    P.orientationDistortion = 0 ↔ ∃ α, ∀ r, P.along r = α :=
  castSd_eq_zero_iff _

omit [InnerProductSpace ℝ E] in
/-- **`λ = 0` exactly when every drift has one length.** -/
theorem radialDistortion_eq_zero_iff [Nonempty R] :
    P.radialDistortion = 0 ↔ ∃ ρ, ∀ r, ‖P.drift r‖ = ρ := by
  constructor
  · intro h
    rcases div_eq_zero_iff.1 h with hsd | hmean
    · exact (castSd_eq_zero_iff _).1 hsd
    · exact ⟨0, eq_zero_of_castMean_eq_zero (fun r => norm_nonneg _) hmean⟩
  · rintro ⟨ρ, hρ⟩
    rw [radialDistortion, castSd_of_const hρ, zero_div]

/-- **`ϑ = 0` and `λ = 0` force `ζ = 0`.** Every on-axis shift is then `pᵣ = aᵣ ‖sᵣ‖ = α ρ`. -/
theorem axialContraction_eq_zero_of_cone [Nonempty R] (hϑ : P.orientationDistortion = 0)
    (hlam : P.radialDistortion = 0) : P.axialContraction = 0 := by
  obtain ⟨α, hα⟩ := orientationDistortion_eq_zero_iff.1 hϑ
  obtain ⟨ρ, hρ⟩ := radialDistortion_eq_zero_iff.1 hlam
  have hconst : ∀ r, P.axialShift r = α * ρ := fun r => by
    rw [axialShift_eq_along_mul_norm, hα, hρ]
  rw [axialContraction, castCov_const_right _ hconst, zero_div, neg_zero]

omit [Fintype R] in
/-- **A point reflection is rigid.** The map `r ↦ 2c − r` keeps distances. In the plane it is the
rotation by `π` about `c`. -/
theorem isRigid_of_pointReflection {c : E} (h : ∀ r, P.organism r = (2 : ℝ) • c - P.base r) :
    P.IsRigid := by
  intro r s
  rw [h, h, dist_sub_left, dist_comm]

/-- **A point reflection gives `ζ = 2`.** The on-axis shift is `pᵣ = 2⟨c, v̂⟩ − 2xᵣ`, a line of
slope `−2` in the position. So a rigid motion can carry `ζ` far from `0`. -/
theorem axialContraction_of_pointReflection [Nonempty R] {c : E}
    (h : ∀ r, P.organism r = (2 : ℝ) • c - P.base r) (hvar : castVar P.position ≠ 0) :
    P.axialContraction = 2 := by
  have hshift : P.axialShift = fun r => -2 * P.position r + 2 * ⟪c, P.unitAxis⟫ := by
    funext r
    simp only [axialShift, position, drift, h, inner_sub_left, real_inner_smul_left]
    ring
  rw [axialContraction, hshift, castCov_add_const_right, castCov_smul_right, ← castVar,
    mul_div_assoc, div_self hvar]
  ring

end PersonaShift

/-- **In dimension one, `ϑ = 0` and `λ = 0` force a translation**, for a nonzero axis. Every drift
`s` satisfies `s · v̂ = α ρ`, and `v̂ = ±1`. -/
theorem isTranslation_of_cone_real {R : Type*} [Fintype R] [Nonempty R] (P : PersonaShift R ℝ)
    (hv : P.axis ≠ 0) (hϑ : P.orientationDistortion = 0) (hlam : P.radialDistortion = 0) :
    P.IsTranslation := by
  obtain ⟨α, hα⟩ := PersonaShift.orientationDistortion_eq_zero_iff.1 hϑ
  obtain ⟨ρ, hρ⟩ := PersonaShift.radialDistortion_eq_zero_iff.1 hlam
  have hu : P.unitAxis ≠ 0 := by
    intro h0
    have := norm_unitVec hv
    rw [PersonaShift.unitAxis] at h0
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  refine ⟨α * ρ / P.unitAxis, fun r => ?_⟩
  have hs : P.axialShift r = α * ρ := by
    rw [PersonaShift.axialShift_eq_along_mul_norm, hα, hρ]
  have hinner : P.axialShift r = P.unitAxis * P.drift r := by
    simp [PersonaShift.axialShift]
  rw [eq_div_iff hu, mul_comm, ← hinner, hs]

end LeanInterp.PersonaGeometry
