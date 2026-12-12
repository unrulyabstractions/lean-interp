import LeanInterp.PersonaGeometry.CastStatistics

/-!
# The assistant axis and the six readings (Rios-Sialer, *Breaking Character*, Eqs. 1 and 6 to 13)

A **persona vector** is the mean activation of a model while it plays one role. A **cast** is a
finite set of roles. Its persona vectors form the **persona cloud**, a finite family of points of a
real inner product space `E` (the paper's activation space `ℝ^d`). We average the assistant axis
over the cast; the paper averages over "the persona cloud", and no theorem here depends on how
`v` is built.

Fine-tuning moves the cloud. The **baseline** `B` is a model before a narrow fine-tune, and the
**organism** `O` is the same model after it. The **default role** `r_default` is the persona vector
of the model prompted with no role. The **assistant axis** `v = r_default − meanᵢ rᵢ` points from
the center of the cast to the default role (Eq. 1). Its **assistant pole** is the default role's
end. The paper reads the motion of the cloud along the baseline's axis. We collect the baseline
cloud, the organism cloud and the default role in a `PersonaShift`.

Statistics over the cast (`sd`, `var`, `cov`, `mean`) divide by the number `n` of roles
(`CastStatistics`).

* The **drift** of role `i` is `sᵢ = rᵢᴼ − rᵢᴮ`. Its **along-axis component** is the cosine
  `aᵢ = ⟨sᵢ, v̂⟩ / ‖sᵢ‖` with the unit axis `v̂ = v / ‖v‖` (Eq. 6).
* The **six readings** (Eqs. 7 to 12): the assistant shift deviation `ξ_A`, the assistant–evil
  slip `δ_A`, the orientation distortion `ϑ`, the radial distortion `λ`, the axial contraction `ζ`
  and the k-nearest-neighbor (kNN) retention `η`.
* Two **parameter-space metrics** compare two fine-tunes of one base model (Eq. 13). They are
  cosines of the two weight updates `ΔWᵢ`, `ΔWⱼ`, and of the two mean shifts.

Eq. 6 is undefined at `sᵢ = 0` and `v̂` is undefined at `v = 0`. The paper needs every drift to be
nonzero and the axis to be nonzero. Lean's `0⁻¹ = 0` gives `aᵢ = 0` for a role that does not move
and `v̂ = 0` for a zero axis. A role that does not move then reads like a role that moves at right
angles to the axis.

## Main declarations

* `assistantAxis`, `unitVec`, `PersonaShift` with `axis`, `unitAxis`, `drift`, `along`,
  `position`, `axialShift`, `meanShift`.
* `shiftDeviation`, `evilSlip`, `orientationDistortion`, `radialDistortion`, `axialContraction`.
* `IsNearestSet`, `distMatrix`, `neighborCount`, `knnRetention` with `knnRetention_eq_one_iff`.
* `cosine`, `weightOverlap`, `shiftAlignment`.
* `along_eq_cosine`: `aᵣ = cos(sᵣ, v)` for a nonzero axis.
* `axialShift_eq_along_mul_norm`: `pᵣ = aᵣ ‖sᵣ‖`, also when `sᵣ = 0`.
* `organismPosition_eq`: the organism's axial position is `xᵣ + pᵣ`.
-/

namespace LeanInterp.PersonaGeometry

open Finset RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {R : Type*} [Fintype R]

/-! ### The assistant axis -/

/-- The mean `(1/n) ∑ᵣ cloud(r)` of a cloud of points. -/
noncomputable def castMeanVec (cloud : R → E) : E := (Fintype.card R : ℝ)⁻¹ • ∑ r, cloud r

/-- **The assistant axis** `v = r_default − (1/n) ∑ᵢ rᵢ` (Eq. 1): from the center of the cast to
the default role. -/
noncomputable def assistantAxis (dflt : E) (cloud : R → E) : E := dflt - castMeanVec cloud

/-- The unit vector `v̂ = v / ‖v‖`. Lean gives `0` for `v = 0`. -/
noncomputable def unitVec (v : E) : E := ‖v‖⁻¹ • v

/-- A nonzero vector has a unit vector of norm `1`. -/
theorem norm_unitVec {v : E} (hv : v ≠ 0) : ‖unitVec v‖ = 1 := norm_smul_inv_norm hv

/-- The unit vector has norm at most `1`, also for the zero vector. -/
theorem norm_unitVec_le (v : E) : ‖unitVec v‖ ≤ 1 := by
  by_cases hv : v = 0
  · simp [unitVec, hv]
  · exact (norm_unitVec hv).le

/-- The **cosine** `⟨x, y⟩ / (‖x‖ ‖y‖)` of two vectors. Lean gives `0` when either vector is `0`. -/
noncomputable def cosine (x y : E) : ℝ := ⟪x, y⟫ / (‖x‖ * ‖y‖)

/-- A cosine lies in `[-1, 1]`. -/
theorem abs_cosine_le_one (x y : E) : |cosine x y| ≤ 1 :=
  abs_real_inner_div_norm_mul_norm_le_one x y

/-! ### A baseline cloud, an organism cloud and the readings -/

/-- **A persona transformation.** The baseline cloud `rᴮ`, the organism cloud `rᴼ` over the same
cast `R`, and the baseline's default role `r_default`, which fixes the assistant axis. -/
structure PersonaShift (R E : Type*) where
  /-- The baseline persona vector `rᵣᴮ` of each role. -/
  base : R → E
  /-- The organism persona vector `rᵣᴼ` of each role. -/
  organism : R → E
  /-- The baseline's default persona vector, the model prompted with no role. -/
  baseDefault : E

namespace PersonaShift

variable (P : PersonaShift R E)

/-- The baseline's assistant axis `v` (Eq. 1). -/
noncomputable def axis : E := assistantAxis P.baseDefault P.base

/-- The unit axis `v̂`. -/
noncomputable def unitAxis : E := unitVec P.axis

/-- **The drift** `sᵣ = rᵣᴼ − rᵣᴮ` of a role (Eq. 6). -/
def drift (r : R) : E := P.organism r - P.base r

/-- **The along-axis component** `aᵣ = ⟨sᵣ, v̂⟩ / ‖sᵣ‖`, the cosine of the drift with the axis
(Eq. 6). A negative value points away from the assistant pole. Lean gives `0` when `sᵣ = 0`. -/
noncomputable def along (r : R) : ℝ := ⟪P.drift r, P.unitAxis⟫ / ‖P.drift r‖

/-- **The on-axis position** `xᵣ = ⟨rᵣᴮ, v̂⟩` of a role in the baseline (text before Eq. 9). -/
noncomputable def position (r : R) : ℝ := ⟪P.base r, P.unitAxis⟫

/-- **The on-axis shift** `pᵣ = ⟨sᵣ, v̂⟩` of a role (text before Eq. 9). -/
noncomputable def axialShift (r : R) : ℝ := ⟪P.drift r, P.unitAxis⟫

/-- The organism's position on the baseline axis, `⟨rᵣᴼ, v̂⟩`. -/
noncomputable def organismPosition (r : R) : ℝ := ⟪P.organism r, P.unitAxis⟫

/-- **The mean persona shift** `s̄`, the average drift over the cast. -/
noncomputable def meanShift : E := castMeanVec P.drift

/-- **Assistant shift deviation** `ξ_A = a_A − medianᵣ aᵣ` (Eq. 7). The caller supplies the value
`med`; theorems that need it to be a median of the along-axis components assume
`IsCastMedian P.along med`. A negative value means the assistant detached from the cast. -/
noncomputable def shiftDeviation (A : R) (med : ℝ) : ℝ := P.along A - med

/-- **Assistant–evil slip** `δ_A = a_A − (1/|evil|) ∑_{r ∈ evil} aᵣ` (Eq. 8), for a set `evil` of
roles (the paper's `E`). -/
noncomputable def evilSlip (A : R) (evil : Finset R) : ℝ :=
  P.along A - (#evil : ℝ)⁻¹ * ∑ r ∈ evil, P.along r

/-- **Orientation distortion** `ϑ = sdᵣ aᵣ` (Eq. 9). It is large when roles move in different
directions relative to the axis. -/
noncomputable def orientationDistortion : ℝ := castSd P.along

/-- **Radial distortion** `λ = sdᵣ ‖sᵣ‖ / meanᵣ ‖sᵣ‖` (Eq. 10). It is large when roles move
different distances. -/
noncomputable def radialDistortion : ℝ :=
  castSd (fun r => ‖P.drift r‖) / castMean (fun r => ‖P.drift r‖)

/-- **Axial contraction** `ζ = −covᵣ(xᵣ, pᵣ) / varᵣ xᵣ` (Eq. 11). It is positive when roles
far out on the axis move back toward the center, so the axial move depends on where a role
started. Lean gives `0` when the baseline positions do not vary. -/
noncomputable def axialContraction : ℝ := -(castCov P.position P.axialShift / castVar P.position)

/-! ### Basic identities -/

/-- **The on-axis shift is the along-axis component times the drift length**, `pᵣ = aᵣ ‖sᵣ‖`.
This holds also for a role that does not move, where both sides are `0`. -/
theorem axialShift_eq_along_mul_norm (r : R) : P.axialShift r = P.along r * ‖P.drift r‖ := by
  by_cases h : P.drift r = 0
  · simp [axialShift, along, h]
  · rw [along, div_mul_cancel₀ _ (norm_ne_zero_iff.2 h), axialShift]

/-- **The organism's axial position** is the baseline position plus the on-axis shift,
`⟨rᵣᴼ, v̂⟩ = xᵣ + pᵣ`. -/
theorem organismPosition_eq (r : R) : P.organismPosition r = P.position r + P.axialShift r := by
  simp only [organismPosition, position, axialShift, drift, inner_sub_left]
  ring

/-- The along-axis component lies in `[-1, 1]`, by the Cauchy–Schwarz inequality. -/
theorem abs_along_le_one (r : R) : |P.along r| ≤ 1 := by
  by_cases h : P.drift r = 0
  · simp [along, h]
  · have hn : 0 < ‖P.drift r‖ := norm_pos_iff.2 h
    rw [along, abs_div, abs_of_pos hn, div_le_one hn]
    calc |⟪P.drift r, P.unitAxis⟫| ≤ ‖P.drift r‖ * ‖P.unitAxis‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖P.drift r‖ * 1 := mul_le_mul_of_nonneg_left (norm_unitVec_le _) hn.le
      _ = ‖P.drift r‖ := mul_one _

/-- **Eq. 6 as a cosine.** For a nonzero axis the along-axis component is `cos(sᵣ, v)`. -/
theorem along_eq_cosine {P : PersonaShift R E} (hv : P.axis ≠ 0) (r : R) :
    P.along r = cosine (P.drift r) P.axis := by
  have hn : ‖P.axis‖ ≠ 0 := norm_ne_zero_iff.2 hv
  simp only [along, cosine, unitAxis, unitVec, real_inner_smul_right]
  field_simp

end PersonaShift

/-! ### kNN retention (Eq. 12) -/

/-- The matrix of pairwise distances of a cloud. Nearest neighbors depend only on it. -/
def distMatrix (cloud : R → E) : R → R → ℝ := fun r t => dist (cloud r) (cloud t)

/-- **A set of `k` nearest roles** of `r` for a distance matrix `D`. It has `k` roles other than
`r`, and each of them is at least as close to `r` as every role left out. With ties several sets
qualify, and the paper's `N_k(r)` is the one its software picks. -/
def IsNearestSet (D : R → R → ℝ) (k : ℕ) (r : R) (S : Finset R) : Prop :=
  r ∉ S ∧ #S = k ∧ ∀ s ∈ S, ∀ t, t ∉ S → t ≠ r → D r s ≤ D r t

/-- **The neighbor count** `k = ⌊(n − 1)/4 + 1/2⌋` of Eq. 12 for a cast of `n` roles. -/
noncomputable def neighborCount (n : ℕ) : ℕ := ⌊((n : ℝ) - 1) / 4 + 1 / 2⌋₊

/-- The neighbor count is `⌊(n + 1)/4⌋`, computed in the natural numbers. -/
theorem neighborCount_eq (n : ℕ) : neighborCount n = (n + 1) / 4 := by
  rw [neighborCount, show ((n : ℝ) - 1) / 4 + 1 / 2 = ((n + 1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) by
    push_cast; ring, Nat.floor_div_eq_div]

variable [DecidableEq R]

/-- **kNN retention** `η = (1/(n k)) ∑ᵣ |N_kᴮ(r) ∩ N_kᴼ(r)|` (Eq. 12), for neighbor sets `NB` in
the baseline and `NO` in the organism. The caller supplies the sets. `IsNearestSet` says when a
set is a set of `k` nearest roles, and the theorems below state what they assume of the sets. -/
noncomputable def knnRetention (k : ℕ) (NB NO : R → Finset R) : ℝ :=
  ((Fintype.card R : ℝ) * k)⁻¹ * ∑ r, (#(NB r ∩ NO r) : ℝ)

/-- **`η ≤ 1`** when every baseline neighbor set has at most `k` roles. -/
theorem knnRetention_le_one {k : ℕ} {NB NO : R → Finset R} (hB : ∀ r, #(NB r) ≤ k) :
    knnRetention k NB NO ≤ 1 := by
  have hsum : ∑ r, (#(NB r ∩ NO r) : ℝ) ≤ Fintype.card R * k := by
    calc ∑ r, (#(NB r ∩ NO r) : ℝ) ≤ ∑ _r : R, (k : ℝ) :=
          sum_le_sum fun r _ => Nat.cast_le.2 ((card_le_card inter_subset_left).trans (hB r))
      _ = Fintype.card R * k := by rw [sum_const, card_univ, nsmul_eq_mul]
  rcases eq_or_lt_of_le (Nat.cast_nonneg (Fintype.card R * k) : (0 : ℝ) ≤ _) with h0 | hpos
  · rw [knnRetention, ← Nat.cast_mul, ← h0, inv_zero, zero_mul]
    exact zero_le_one
  · rw [knnRetention, ← Nat.cast_mul]
    rw [← Nat.cast_mul] at hsum
    exact (inv_mul_le_one₀ hpos).2 hsum

/-- `η ≥ 0`. -/
theorem knnRetention_nonneg (k : ℕ) (NB NO : R → Finset R) : 0 ≤ knnRetention k NB NO := by
  unfold knnRetention
  positivity

/-- **`η = 1` exactly when every role keeps its neighbors.** We assume a nonempty cast and neighbor
sets of exactly `k > 0` roles each. -/
theorem knnRetention_eq_one_iff [Nonempty R] {k : ℕ} (hk : 0 < k) {NB NO : R → Finset R}
    (hB : ∀ r, #(NB r) = k) (hO : ∀ r, #(NO r) = k) :
    knnRetention k NB NO = 1 ↔ ∀ r, NB r = NO r := by
  have hpos : (0 : ℝ) < Fintype.card R * k := by
    have := Fintype.card_pos (α := R)
    positivity
  have hle : ∀ r ∈ univ, (#(NB r ∩ NO r) : ℝ) ≤ k := fun r _ =>
    Nat.cast_le.2 ((card_le_card inter_subset_left).trans (hB r).le)
  have hconst : (Fintype.card R : ℝ) * k = ∑ _r : R, (k : ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul]
  rw [knnRetention, inv_mul_eq_one₀ hpos.ne', eq_comm, hconst, sum_eq_sum_iff_of_le hle]
  constructor
  · intro h r
    have hcard : #(NB r ∩ NO r) = k := by exact_mod_cast h r (mem_univ r)
    have h1 : NB r ∩ NO r = NB r :=
      eq_of_subset_of_card_le inter_subset_left (by rw [hcard, hB r])
    have h2 : NB r ∩ NO r = NO r :=
      eq_of_subset_of_card_le inter_subset_right (by rw [hcard, hO r])
    exact h1.symm.trans h2
  · intro h r _
    rw [h r, inter_self, hO r]

omit [InnerProductSpace ℝ E] [Fintype R] [DecidableEq R] in
/-- **Nearest sets depend only on distances.** Two clouds with the same distance matrix have the
same sets of nearest roles. -/
theorem isNearestSet_congr {cloud cloud' : R → E} (h : distMatrix cloud = distMatrix cloud')
    (k : ℕ) (r : R) (S : Finset R) :
    IsNearestSet (distMatrix cloud) k r S ↔ IsNearestSet (distMatrix cloud') k r S := by
  rw [h]

omit [Fintype R] [DecidableEq R] in
/-- **Nearest sets ignore a positive rescaling** of the distances. -/
theorem isNearestSet_smul {c : ℝ} (hc : 0 < c) (D : R → R → ℝ) (k : ℕ) (r : R) (S : Finset R) :
    IsNearestSet (fun r t => c * D r t) k r S ↔ IsNearestSet D k r S := by
  simp only [IsNearestSet, mul_le_mul_iff_right₀ hc]

/-! ### Parameter-space metrics (Eq. 13) -/

/-- **Weight-update overlap** `ω_ij = cos(ΔWᵢ, ΔWⱼ)` (Eq. 13). `ΔWᵢ` and `ΔWⱼ` are the weight
updates of two fine-tunes `i`, `j` of one base model. They are vectors of any real inner product
space, for example matrices with the Frobenius inner product. -/
noncomputable def weightOverlap {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ΔWi ΔWj : F) : ℝ := cosine ΔWi ΔWj

/-- **Shift alignment** `γ_ij = cos(s̄ᵢ, s̄ⱼ)` (Eq. 13): the cosine of two mean persona shifts. -/
noncomputable def shiftAlignment (P P' : PersonaShift R E) : ℝ := cosine P.meanShift P'.meanShift

end LeanInterp.PersonaGeometry
