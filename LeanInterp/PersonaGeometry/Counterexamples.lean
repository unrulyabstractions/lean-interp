import LeanInterp.PersonaGeometry.Rigidity
import LeanInterp.PersonaGeometry.Invariance
import LeanInterp.PersonaGeometry.Contraction

/-!
# Counterexamples on small casts (Rios-Sialer, *Breaking Character*, Section 3)

Each example is a full `PersonaShift`: a baseline cloud, an organism cloud and a default role. The
default role sits one unit from the center of the cast, so the assistant axis is `v = 1` and every
reading follows the paper's definitions. The plane is `ℂ`, with the real inner product
`⟨z, w⟩ = Re(z w̄)`.

* **A rotation breaks the rigid values** (`rotation_breaks_rigid_values`). Turning the cast
  `1, 2i, 2` by `π` about `0` is rigid. It gives `ϑ ≠ 0`, `λ ≠ 0` and `ζ = 2`, and it keeps
  `η = 1`. The paper's first clause, read for a translation, holds. Its inference that the
  readings measure departure from rigidity fails: this motion is rigid and moves the readings.
* **The rigid values do not force a slide** (`shear_rigid_values`). The cast `0, 10, 30` with drifts
  `i, −i, i` has `ϑ = λ = ζ = 0` and `η = 1`. It is neither a translation nor rigid, so the rigid
  values do not detect this departure from rigidity.
* **A common shift moves the cosine readings** (`commonShift_moves_cosine_readings`). On the line,
  adding `−2` to the drifts `1, 3, 3` gives drifts `−1, 1, 1`. Then `ϑ` and `λ` change, and
  `ξ_A` and `δ_A` move from `0` to `−2`.
* **`ζ = 0` while the axial spread doubles**, as a persona transformation on the line
  (`contractionShift_readings`).

## Main declarations

* `rotationShift`, `rotation_breaks_rigid_values`, `rotation_knnRetention`.
* `shearShift`, `shearNeighbors`, `shear_rigid_values`.
* `commonShiftBefore`, `commonShift_moves_cosine_readings`.
* `contractionShift`, `contractionShift_readings`.
-/

namespace LeanInterp.PersonaGeometry

open Finset Complex RealInnerProductSpace

/-! ### Helpers -/

/-- A quantity that differs on two roles has nonzero variance. -/
theorem castVar_ne_zero_of_ne {R : Type*} [Fintype R] {f : R → ℝ} {r s : R} (h : f r ≠ f s) :
    castVar f ≠ 0 := by
  have : Nonempty R := ⟨r⟩
  intro h0
  have hc := (castVar_eq_zero_iff f).1 h0
  exact h ((hc r).trans (hc s).symm)

/-- A quantity that differs on two roles has nonzero standard deviation. -/
theorem castSd_ne_zero_of_ne {R : Type*} [Fintype R] {f : R → ℝ} {r s : R} (h : f r ≠ f s) :
    castSd f ≠ 0 := by
  have : Nonempty R := ⟨r⟩
  rintro h0
  obtain ⟨c, hc⟩ := (castSd_eq_zero_iff f).1 h0
  exact h ((hc r).trans (hc s).symm)

/-- In the plane, distances compare as their squares. -/
theorem dist_le_dist_of_sq_le {a b c d : ℂ} (h : dist a b ^ 2 ≤ dist c d ^ 2) :
    dist a b ≤ dist c d :=
  (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 h

/-- The squared distance of two complex numbers. -/
theorem dist_sq_eq (a b : ℂ) : dist a b ^ 2 = (a - b).re ^ 2 + (a - b).im ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, sq, sq]

/-- A single role `s ≠ r` is a set of one nearest role of `r` when it is at least as close to `r`
as every third role. -/
theorem isNearestSet_singleton {R : Type*} {D : R → R → ℝ} {r s : R}
    (hsr : s ≠ r) (h : ∀ t, t ≠ s → t ≠ r → D r s ≤ D r t) : IsNearestSet D 1 r {s} := by
  refine ⟨by simpa using hsr.symm, card_singleton s, fun x hx t ht htr => ?_⟩
  rw [mem_singleton] at hx ht
  rw [hx]
  exact h t ht htr

/-! ### A rotation by `π` -/

/-- The baseline cloud `1, 2i, 2` in the plane. -/
noncomputable def rotBase : Fin 3 → ℂ := ![1, 2 * I, 2]

/-- **The rotation by `π` about `0`.** The organism cloud is `−rᴮ`, and the default role sits at
the center of the cast plus `1`. -/
noncomputable def rotationShift : PersonaShift (Fin 3) ℂ :=
  ⟨rotBase, fun r => -rotBase r, castMeanVec rotBase + 1⟩

/-- The organism is the baseline turned by the angle `π`: `rᴼ = e^{iπ} rᴮ`. -/
theorem rotationShift_organism (r : Fin 3) :
    rotationShift.organism r = cexp (Real.pi * I) * rotationShift.base r := by
  simp [rotationShift, exp_pi_mul_I]

/-- The assistant axis of the rotation example is `1`. -/
theorem rotationShift_unitAxis : rotationShift.unitAxis = 1 := by
  simp [PersonaShift.unitAxis, PersonaShift.axis, assistantAxis, rotationShift, unitVec]

/-- The drifts of the rotation example are `−2 rᴮ`. -/
theorem rotationShift_drift (r : Fin 3) : rotationShift.drift r = -2 * rotBase r := by
  simp only [PersonaShift.drift, rotationShift]
  ring

/-- The rotation example is rigid: it is the point reflection through `0`. -/
theorem rotationShift_isRigid : rotationShift.IsRigid :=
  PersonaShift.isRigid_of_pointReflection (c := 0) fun r => by simp [rotationShift]

/-- **A rotation breaks the rigid values.** The rotation by `π` is rigid, yet `ϑ ≠ 0`, `λ ≠ 0` and
`ζ = 2`. The along-axis components are `−1, 0, −1` and the drift lengths `2, 4, 4`. -/
theorem rotation_breaks_rigid_values :
    rotationShift.IsRigid ∧ rotationShift.orientationDistortion ≠ 0 ∧
      rotationShift.radialDistortion ≠ 0 ∧ rotationShift.axialContraction = 2 := by
  have ha0 : rotationShift.along 0 = -1 := by
    rw [PersonaShift.along, rotationShift_unitAxis, rotationShift_drift]
    simp [rotBase, Complex.inner]
  have ha1 : rotationShift.along 1 = 0 := by
    rw [PersonaShift.along, rotationShift_unitAxis, rotationShift_drift]
    simp [rotBase, Complex.inner]
  have hn0 : ‖rotationShift.drift 0‖ = 2 := by
    rw [rotationShift_drift]
    simp [rotBase]
  have hn1 : ‖rotationShift.drift 1‖ = 4 := by
    rw [rotationShift_drift]
    simp [rotBase]
    norm_num
  have hx0 : rotationShift.position 0 = 1 := by
    rw [PersonaShift.position, rotationShift_unitAxis]
    simp [rotationShift, rotBase]
  have hx1 : rotationShift.position 1 = 0 := by
    rw [PersonaShift.position, rotationShift_unitAxis]
    simp [rotationShift, rotBase]
  refine ⟨rotationShift_isRigid, ?_, ?_, ?_⟩
  · exact castSd_ne_zero_of_ne (r := 0) (s := 1) (by rw [ha0, ha1]; norm_num)
  · intro h0
    obtain ⟨ρ, hρ⟩ := PersonaShift.radialDistortion_eq_zero_iff.1 h0
    have h01 := (hρ 0).trans (hρ 1).symm
    rw [hn0, hn1] at h01
    norm_num at h01
  · exact PersonaShift.axialContraction_of_pointReflection (c := 0)
      (fun r => by simp [rotationShift]) (castVar_ne_zero_of_ne (r := 0) (s := 1)
        (by rw [hx0, hx1]; norm_num))

/-- The rotation example keeps `η = 1` for every neighbor rule that returns `k > 0` roles. -/
theorem rotation_knnRetention (rule : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Finset (Fin 3)) {k : ℕ}
    (hk : 0 < k) (hcard : ∀ r, #(rule (distMatrix rotationShift.base) r) = k) :
    knnRetention k (rule (distMatrix rotationShift.base))
      (rule (distMatrix rotationShift.organism)) = 1 :=
  PersonaShift.knnRetention_of_rigid rotationShift_isRigid rule hk hcard

/-! ### A shear with all rigid values -/

/-- The baseline cloud `0, 10, 30` on the real line of the plane. -/
noncomputable def shearBase : Fin 3 → ℂ := ![0, 10, 30]

/-- The drifts `i, −i, i`, at right angles to the axis. -/
noncomputable def shearDrift : Fin 3 → ℂ := ![I, -I, I]

/-- **A shear across the axis.** Each role moves one unit up or down. -/
noncomputable def shearShift : PersonaShift (Fin 3) ℂ :=
  ⟨shearBase, fun r => shearBase r + shearDrift r, castMeanVec shearBase + 1⟩

/-- The nearest role of each role, the same in both clouds: `1`, `0`, `1`. -/
def shearNeighbors : Fin 3 → Finset (Fin 3) := ![{1}, {0}, {1}]

/-- The assistant axis of the shear example is `1`. -/
theorem shearShift_unitAxis : shearShift.unitAxis = 1 := by
  simp [PersonaShift.unitAxis, PersonaShift.axis, assistantAxis, shearShift, unitVec]

/-- The drifts of the shear example. -/
theorem shearShift_drift (r : Fin 3) : shearShift.drift r = shearDrift r := by
  simp only [PersonaShift.drift, shearShift, add_sub_cancel_left]

/-- The baseline's nearest roles. -/
theorem shear_base_nearest (r : Fin 3) :
    IsNearestSet (distMatrix shearShift.base) 1 r (shearNeighbors r) := by
  fin_cases r <;> refine isNearestSet_singleton (by decide) fun t hts htr => ?_ <;>
    fin_cases t <;> simp at hts htr <;>
    (simp only [distMatrix]; apply dist_le_dist_of_sq_le; simp [dist_sq_eq, shearShift, shearBase];
      norm_num)

/-- The organism's nearest roles. -/
theorem shear_organism_nearest (r : Fin 3) :
    IsNearestSet (distMatrix shearShift.organism) 1 r (shearNeighbors r) := by
  fin_cases r <;> refine isNearestSet_singleton (by decide) fun t hts htr => ?_ <;>
    fin_cases t <;> simp at hts htr <;>
    (simp only [distMatrix]; apply dist_le_dist_of_sq_le;
      simp [dist_sq_eq, shearShift, shearBase, shearDrift]; norm_num)

/-- **The rigid values do not force a slide.** The shear has `ϑ = λ = ζ = 0`. With the paper's
neighbor count `k = 1` for three roles, every role keeps its nearest role, so `η = 1`. Yet the
drifts differ, and the distance from role `0` to role `1` grows from `10` to `√104`. -/
theorem shear_rigid_values :
    shearShift.orientationDistortion = 0 ∧ shearShift.radialDistortion = 0 ∧
      shearShift.axialContraction = 0 ∧ neighborCount 3 = 1 ∧
      (∀ r, IsNearestSet (distMatrix shearShift.base) 1 r (shearNeighbors r)) ∧
      (∀ r, IsNearestSet (distMatrix shearShift.organism) 1 r (shearNeighbors r)) ∧
      knnRetention 1 shearNeighbors shearNeighbors = 1 ∧
      ¬ shearShift.IsTranslation ∧ ¬ shearShift.IsRigid := by
  have hal : ∀ r, shearShift.along r = 0 := fun r => by
    rw [PersonaShift.along, shearShift_unitAxis, shearShift_drift]
    fin_cases r <;> simp [shearDrift, Complex.inner]
  have hnorm : ∀ r, ‖shearShift.drift r‖ = 1 := fun r => by
    rw [shearShift_drift]
    fin_cases r <;> simp [shearDrift]
  have hϑ : shearShift.orientationDistortion = 0 := castSd_of_const hal
  have hlam : shearShift.radialDistortion = 0 :=
    PersonaShift.radialDistortion_eq_zero_iff.2 ⟨1, hnorm⟩
  have hcard : ∀ r, #(shearNeighbors r) = 1 := fun r => by
    fin_cases r <;> rfl
  refine ⟨hϑ, hlam, PersonaShift.axialContraction_eq_zero_of_cone hϑ hlam,
    by rw [neighborCount_eq], shear_base_nearest, shear_organism_nearest,
    (knnRetention_eq_one_iff one_pos hcard hcard).2 fun _ => rfl, ?_, ?_⟩
  · rintro ⟨t, ht⟩
    have h01 := (ht 0).trans (ht 1).symm
    rw [shearShift_drift, shearShift_drift] at h01
    have := congrArg Complex.im h01
    simp [shearDrift] at this
    norm_num at this
  · intro h
    have h01 := congrArg (· ^ 2) (h 0 1)
    simp only [shearShift, shearBase, shearDrift, dist_sq_eq] at h01
    norm_num at h01

/-! ### A common shift of the organism -/

/-- The baseline cloud `0, 1, 2` on the line. -/
def lineBase : Fin 3 → ℝ := ![0, 1, 2]

/-- **Drifts `1, 3, 3` on the line**, read along the axis `v = 1`. -/
noncomputable def commonShiftBefore : PersonaShift (Fin 3) ℝ :=
  ⟨lineBase, fun r => lineBase r + ![1, 3, 3] r, castMeanVec lineBase + 1⟩

/-- **A common shift moves the cosine readings.** Shifting the organism by `−2` turns the drifts
`1, 3, 3` into `−1, 1, 1`. The orientation distortion moves from `0` to a positive value and the
radial distortion from a positive value to `0`. For the assistant `A = 0`, the evil set `{1}` and
every median, `ξ_A` and `δ_A` move from `0` to `−2`. -/
theorem commonShift_moves_cosine_readings :
    commonShiftBefore.orientationDistortion = 0 ∧
      (commonShiftBefore.shiftOrganism (-2)).orientationDistortion ≠ 0 ∧
      commonShiftBefore.radialDistortion ≠ 0 ∧
      (commonShiftBefore.shiftOrganism (-2)).radialDistortion = 0 ∧
      (∀ m, IsCastMedian commonShiftBefore.along m → commonShiftBefore.shiftDeviation 0 m = 0) ∧
      (∀ m, IsCastMedian (commonShiftBefore.shiftOrganism (-2)).along m →
        (commonShiftBefore.shiftOrganism (-2)).shiftDeviation 0 m = -2) ∧
      commonShiftBefore.evilSlip 0 {1} = 0 ∧
      (commonShiftBefore.shiftOrganism (-2)).evilSlip 0 {1} = -2 := by
  set P := commonShiftBefore
  set P' := commonShiftBefore.shiftOrganism (-2)
  have hu : P.unitAxis = 1 := by
    simp [P, PersonaShift.unitAxis, PersonaShift.axis, assistantAxis, commonShiftBefore, unitVec]
  have hu' : P'.unitAxis = 1 := hu
  have hdr : ∀ r, P.drift r = ![1, 3, 3] r := fun r => by
    simp only [P, PersonaShift.drift, commonShiftBefore, add_sub_cancel_left]
  have hdr' : ∀ r, P'.drift r = ![-1, 1, 1] r := fun r => by
    simp only [P', PersonaShift.drift, PersonaShift.shiftOrganism, commonShiftBefore]
    fin_cases r <;> norm_num [lineBase]
  have hal : ∀ r, P.along r = 1 := fun r => by
    rw [PersonaShift.along, hu, hdr]
    fin_cases r <;> simp
  have hal' : P'.along = ![-1, 1, 1] := funext fun r => by
    rw [PersonaShift.along, hu', hdr']
    fin_cases r <;> simp
  have hmed : ∀ m, IsCastMedian P'.along m → m = 1 := by
    intro m hm
    rw [hal'] at hm
    obtain ⟨hlo, hhi⟩ := hm
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : ({1, 2} : Finset (Fin 3)) ⊆
          univ.filter (fun r => m < (![-1, 1, 1] : Fin 3 → ℝ) r) := by
        intro r hr
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl <;> simpa using hlt
      have := card_le_card hsub
      simp only [Fintype.card_fin] at hhi
      rw [show #({1, 2} : Finset (Fin 3)) = 2 by rfl] at this
      omega
    · have hsub : (univ : Finset (Fin 3)) ⊆
          univ.filter (fun r => (![-1, 1, 1] : Fin 3 → ℝ) r < m) := by
        intro r _
        simp only [mem_filter, mem_univ, true_and]
        fin_cases r <;> simp <;> linarith
      have := card_le_card hsub
      simp only [Fintype.card_fin, card_univ] at hlo this
      omega
  refine ⟨castSd_of_const hal, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [PersonaShift.orientationDistortion, hal']
    exact castSd_ne_zero_of_ne (r := 0) (s := 1) (by norm_num)
  · intro h0
    obtain ⟨ρ, hρ⟩ := PersonaShift.radialDistortion_eq_zero_iff.1 h0
    have h01 := (hρ 0).trans (hρ 1).symm
    rw [hdr, hdr] at h01
    norm_num at h01
  · exact PersonaShift.radialDistortion_eq_zero_iff.2 ⟨1, fun r => by
      rw [hdr']; fin_cases r <;> simp⟩
  · intro m hm
    rw [PersonaShift.shiftDeviation, (isCastMedian_const_iff hal m).1 hm, hal, sub_self]
  · intro m hm
    rw [PersonaShift.shiftDeviation, hmed m hm, hal']
    norm_num
  · simp [PersonaShift.evilSlip, hal]
  · simp [PersonaShift.evilSlip, hal']
    norm_num

/-! ### `ζ = 0` while the axial spread doubles -/

/-- **The positions `−1, 0, 1` with shifts `1, −2, 1`** on the line, read along the axis `v = 1`. -/
noncomputable def contractionShift : PersonaShift (Fin 3) ℝ :=
  ⟨threePositions, fun r => threePositions r + ![1, -2, 1] r, castMeanVec threePositions + 1⟩

/-- **The axial contraction can stay at `0` while the axial spread doubles.** The organism's
positions on the baseline axis have twice the standard deviation of the baseline positions. -/
theorem contractionShift_readings :
    contractionShift.axialContraction = 0 ∧
      castSd contractionShift.organismPosition = 2 * castSd contractionShift.position := by
  have hu : contractionShift.unitAxis = 1 := by
    simp [PersonaShift.unitAxis, PersonaShift.axis, assistantAxis, contractionShift, unitVec]
  have hx : contractionShift.position = threePositions := funext fun r => by
    rw [PersonaShift.position, hu]
    simp [contractionShift]
  have hp : contractionShift.axialShift = ![1, -2, 1] := funext fun r => by
    rw [PersonaShift.axialShift, hu]
    simp [PersonaShift.drift, contractionShift]
  have hx' : contractionShift.organismPosition = fun r => threePositions r + ![1, -2, 1] r :=
    funext fun r => by rw [PersonaShift.organismPosition_eq, hx, hp]
  obtain ⟨h0, hsd, -⟩ := contraction_zero_spread_doubles
  exact ⟨by rw [axialContraction_eq_contraction, hx, hp, h0], by rw [hx', hsd, hx]⟩

end LeanInterp.PersonaGeometry
