import LeanInterp.Bridges.HomogenizationAnchored

/-!
# Bridge: the anchored multiplier exists (a variant of Rios-Sialer, Appendix A)

Fix a base distribution `P₀`, a reward `r`, a feature map `φ : Y → ℝⁿ` and a target `μ ∈ ℝⁿ`.
The **anchored problem** maximizes `E_Q[r] − (1/β) KL(Q ‖ P₀)` over the distributions `Q` with
`E_Q[φ] = μ`. **Anchored xeno-reproduction** is the case where `r` is the stray reward
`localDeviance` (the deviance from the base default, Eq. A.7), `φ` is the behavior score `B` and
`μ` is the base default `E_{P₀}[B]`.

`HomogenizationAnchored.lean` shows that a tilt `P₀ exp(β r + ν · φ) / Z` meeting the
constraint is the unique maximizer. Here `ν ∈ ℝⁿ` is a multiplier and `Z` normalizes. This file
proves that such a multiplier always exists when `μ` is the mean of `φ` under some distribution
of full support, in particular under `P₀` itself. This settles `AnchoredTiltExists`.

The proof is the standard exponential-family argument.

* Center the features: `x(y) = φ(y) − μ`, so the target mean becomes `0`.
* The potential `F(t) = ∑ a(y) exp(t(y))` with weights `a(y) = P₀(y) exp(β r(y)) > 0` is
  minimized over the subspace of vectors `t(y) = ν · x(y)`. We minimize over `t` instead of `ν`
  because `F` is flat along the directions of `ν` orthogonal to every `x(y)`.
* Each such `t` has mean `0` under the full-support distribution `w` whose mean is the target.
  So `t` cannot be large without some entry being large and positive, and `F` grows without
  bound on the subspace (`abs_le_of_sum_mul_eq_zero`). A minimizer exists by compactness.
* At the minimizer `t = ν · x`, moving `ν` along a coordinate axis cannot lower `F`. The
  derivative `∂F/∂νᵢ = ∑ a(y) exp(t(y)) x(y)ᵢ` vanishes. It is a positive multiple of
  `E_Q[φᵢ] − μᵢ` for the tilt `Q`, so it vanishes exactly when the constraint holds
  (`exists_expSum_stationary`).

Main declarations:

* `exists_isAnchored_anchoredTilt`: for `β ≠ 0`, a base of full support and any full-support `w`,
  some `ν` makes the anchored tilt meet `E[φ] = E_w[φ]`.
* `anchoredTiltExists`: the statement `AnchoredTiltExists` holds.
* `exists_isAnchoredMaximizer`: the anchored problem with the base mean as target has a
  maximizer at every `β > 0`, and it is an anchored tilt.
* `exists_isAnchoredXeno`, `IsAnchoredXeno.unique`, `anchoredXeno`: anchored xeno-reproduction
  exists and is unique for a full-support base and `β > 0`; `anchoredXeno` names it.
* `anchoredXeno_no_overshoot`: `anchored_no_overshoot` without the hypothesis that the
  maximizers exist.
-/

namespace LeanInterp.Bridges

open Finset Real Filter Topology LeanInterp LeanInterp.Homogenization

section Coercive

variable {Y : Type*} [Fintype Y]

/-- **An upper bound on a mean-zero vector bounds its absolute values.** Let `w` be a
distribution of full support and let `t` have mean `0` under `w`. If every entry of `t` is at
most `M`, then every entry satisfies `|t(y)| ≤ M / w(y)`. Proof: the nonnegative numbers
`w(z) (M − t(z))` add up to `M`, so each is at most `M`. -/
theorem abs_le_of_sum_mul_eq_zero {w t : Y → ℝ} (hw : ∀ y, 0 < w y) (hw1 : ∑ y, w y = 1)
    (h0 : ∑ y, w y * t y = 0) {M : ℝ} (hM : ∀ y, t y ≤ M) (y : Y) : |t y| ≤ M / w y := by
  have hterm : ∀ z, 0 ≤ w z * (M - t z) := fun z => mul_nonneg (hw z).le (sub_nonneg.2 (hM z))
  have hsum : ∑ z, w z * (M - t z) = M := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw1, h0, one_mul, sub_zero]
  have hle : w y * (M - t y) ≤ M :=
    (single_le_sum (fun z _ => hterm z) (mem_univ y)).trans hsum.le
  have hM0 : 0 ≤ M := hsum ▸ sum_nonneg fun z _ => hterm z
  have hwy1 : w y ≤ 1 := (single_le_sum (fun z _ => (hw z).le) (mem_univ y)).trans hw1.le
  have hlow : M - t y ≤ M / w y := by rw [le_div_iff₀ (hw y)]; linarith
  refine abs_le.2 ⟨by linarith, (hM y).trans (le_div_self hM0 (hw y) hwy1)⟩

end Coercive

section Stationary

variable {Y : Type*} [Fintype Y] {n : ℕ}

/-- The linear map `ν ↦ (ν · x(y))_y` from multipliers to exponent vectors. Its range is the set
of exponents an exponential family with features `x` can reach. -/
noncomputable def featurePairing (x : Y → Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Y → ℝ) where
  toFun ν y := ∑ j, ν j * x y j
  map_add' ν ν' := by
    funext y
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c ν := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc]

omit [Fintype Y] in
/-- The pairing evaluated at a response. -/
theorem featurePairing_apply (x : Y → Fin n → ℝ) (ν : Fin n → ℝ) (y : Y) :
    featurePairing x ν y = ∑ j, ν j * x y j := rfl

/-- A reachable exponent has mean `0` under any distribution under which `x` has mean `0`. -/
theorem sum_mul_featurePairing {x : Y → Fin n → ℝ} {w : Y → ℝ}
    (hx : ∀ i, ∑ y, w y * x y i = 0) (ν : Fin n → ℝ) :
    ∑ y, w y * featurePairing x ν y = 0 := by
  have hterm : ∀ y j, w y * (ν j * x y j) = ν j * (w y * x y j) := fun _ _ => by ring
  simp only [featurePairing_apply, mul_sum, hterm]
  rw [sum_comm]
  simp only [← mul_sum, hx, mul_zero, sum_const_zero]

omit [Fintype Y] in
/-- Moving the multiplier along the axis `i` shifts each exponent by `s x(y)ᵢ`. -/
theorem featurePairing_add_single (x : Y → Fin n → ℝ) (ν : Fin n → ℝ) (i : Fin n) (s : ℝ)
    (y : Y) : featurePairing x (ν + s • Pi.single i 1) y = featurePairing x ν y + s * x y i := by
  rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, featurePairing_apply x
    (Pi.single i 1)]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

/-- The potential `F(t) = ∑ a(y) exp(t(y))` is continuous. -/
theorem continuous_expSum (a : Y → ℝ) : Continuous fun t : Y → ℝ => ∑ y, a y * exp (t y) :=
  continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_exp.comp (continuous_apply y))

/-- **The potential attains its minimum on the reachable exponents.** Let `a > 0` be weights and
let `x` have mean `0` under a full-support distribution `w`. Then
`F(t) = ∑ a(y) exp(t(y))` has a minimizer over the vectors `t = ν · x`. Proof: on that set
`F(t) ≤ F(0)` bounds every entry of `t` from above, so `abs_le_of_sum_mul_eq_zero` bounds `t`.
The minimum over the compact part inside that bound is the minimum over the whole set. -/
theorem exists_expSum_isMin {a : Y → ℝ} (ha : ∀ y, 0 < a y) (x : Y → Fin n → ℝ) {w : Y → ℝ}
    (hw : ∀ y, 0 < w y) (hw1 : ∑ y, w y = 1) (hx : ∀ i, ∑ y, w y * x y i = 0) :
    ∃ ν : Fin n → ℝ, ∀ ν' : Fin n → ℝ, ∑ y, a y * exp (featurePairing x ν y) ≤
      ∑ y, a y * exp (featurePairing x ν' y) := by
  set F : (Y → ℝ) → ℝ := fun t => ∑ y, a y * exp (t y) with hF
  set L := LinearMap.range (featurePairing x)
  set M : ℝ := ∑ y, |log (F 0 / a y)|
  set R : ℝ := ∑ y, M / w y
  have hM0 : 0 ≤ M := sum_nonneg fun y _ => abs_nonneg _
  have hR0 : 0 ≤ R := sum_nonneg fun y _ => div_nonneg hM0 (hw y).le
  -- `M` bounds every entry of a reachable `t` with `F t ≤ F 0`; `R` then bounds its sup norm.
  -- A reachable exponent with `F t ≤ F 0` lies in the ball of radius `R`.
  have hbound : ∀ t ∈ L, F t ≤ F 0 → t ∈ Metric.closedBall (0 : Y → ℝ) R := by
    rintro t ⟨ν, rfl⟩ hFt
    have hup : ∀ y, featurePairing x ν y ≤ M := fun y => by
      have hterm : a y * exp (featurePairing x ν y) ≤ F 0 :=
        (single_le_sum (fun z _ => (mul_pos (ha z) (exp_pos _)).le) (mem_univ y)).trans hFt
      have hle : featurePairing x ν y ≤ log (F 0 / a y) := by
        rw [le_log_iff_exp_le (div_pos ((mul_pos (ha y) (exp_pos _)).trans_le hterm) (ha y)),
          le_div_iff₀ (ha y), mul_comm]
        exact hterm
      exact hle.trans ((le_abs_self _).trans
        (single_le_sum (f := fun z => |log (F 0 / a z)|) (fun z _ => abs_nonneg _) (mem_univ y)))
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR0]
    intro y
    rw [Real.norm_eq_abs]
    exact (abs_le_of_sum_mul_eq_zero hw hw1 (sum_mul_featurePairing hx ν) hup y).trans
      (single_le_sum (f := fun z => M / w z) (fun z _ => div_nonneg hM0 (hw z).le) (mem_univ y))
  set K : Set (Y → ℝ) := (L : Set (Y → ℝ)) ∩ Metric.closedBall 0 R
  have hK : IsCompact K := (isCompact_closedBall 0 R).inter_left L.isClosed_of_finiteDimensional
  have h0K : (0 : Y → ℝ) ∈ K := ⟨L.zero_mem, Metric.mem_closedBall_self hR0⟩
  obtain ⟨t, ⟨⟨ν, rfl⟩, -⟩, hmin⟩ :=
    hK.exists_isMinOn ⟨0, h0K⟩ (continuous_expSum a).continuousOn
  refine ⟨ν, fun ν' => ?_⟩
  by_cases hle : F (featurePairing x ν') ≤ F 0
  · exact hmin ⟨⟨ν', rfl⟩, hbound _ ⟨ν', rfl⟩ hle⟩
  · exact (hmin h0K).trans (not_le.1 hle).le

/-- **The potential is stationary at a multiplier.** Under the hypotheses of
`exists_expSum_isMin`, some `ν` makes every coordinate of the gradient vanish:
`∑ a(y) exp(ν · x(y)) x(y)ᵢ = 0` for every `i`. Proof: along the axis `i` the function
`s ↦ F(ν + s eᵢ)` has a minimum at `s = 0`, so its derivative there is `0`. -/
theorem exists_expSum_stationary {a : Y → ℝ} (ha : ∀ y, 0 < a y) (x : Y → Fin n → ℝ)
    {w : Y → ℝ} (hw : ∀ y, 0 < w y) (hw1 : ∑ y, w y = 1) (hx : ∀ i, ∑ y, w y * x y i = 0) :
    ∃ ν : Fin n → ℝ, ∀ i, ∑ y, a y * exp (∑ j, ν j * x y j) * x y i = 0 := by
  obtain ⟨ν, hν⟩ := exists_expSum_isMin ha x hw hw1 hx
  refine ⟨ν, fun i => ?_⟩
  set g : ℝ → ℝ := fun s => ∑ y, a y * exp (featurePairing x ν y + s * x y i)
  have hderiv : HasDerivAt g (∑ y, a y * exp (∑ j, ν j * x y j) * x y i) 0 := by
    have hy : ∀ y, HasDerivAt (fun s => a y * exp (featurePairing x ν y + s * x y i))
        (a y * exp (∑ j, ν j * x y j) * x y i) 0 := fun y => by
      have h := (((hasDerivAt_id (0 : ℝ)).mul_const (x y i)).const_add
        (featurePairing x ν y)).exp.const_mul (a y)
      simpa only [id, zero_mul, add_zero, one_mul, featurePairing_apply, mul_assoc] using h
    exact HasDerivAt.fun_sum fun y _ => hy y
  have hmin : IsLocalMin g 0 := Eventually.of_forall fun s => by
    have h := hν (ν + s • Pi.single i 1)
    simpa only [g, featurePairing_add_single, zero_mul, add_zero] using h
  exact hmin.hasDerivAt_eq_zero hderiv

end Stationary

section Anchored

variable {Y : Type*} [Fintype Y] {n : ℕ}

/-- **The anchored multiplier exists** for every target that is the mean of `φ` under some
full-support distribution. Let the base
`P₀` be a distribution of full support, let `r` be any reward, `φ` any feature map and `β ≠ 0`.
Let `w` be any distribution of full support. Then some `ν ∈ ℝⁿ` makes the anchored tilt
`P₀ exp(β r + ν · φ) / Z` meet `E[φ] = E_w[φ]`. Proof: `exists_expSum_stationary` with weights
`P₀ exp(β r)` and centered features `φ − E_w[φ]`. -/
theorem exists_isAnchored_anchoredTilt {P : Y → ℝ} (hP : IsProbabilityVector P)
    (hpos : ∀ y, 0 < P y) (r : Y → ℝ) (φ : Y → Fin n → ℝ) {β : ℝ} (hβ : β ≠ 0)
    {w : Y → ℝ} (hw : IsProbabilityVector w) (hwpos : ∀ y, 0 < w y) :
    ∃ ν : Fin n → ℝ, IsAnchored φ (fun i => ∑ y, w y * φ y i) (anchoredTilt P r φ β ν) := by
  set μ : Fin n → ℝ := fun i => ∑ y, w y * φ y i
  set x : Y → Fin n → ℝ := fun y i => φ y i - μ i
  have hx : ∀ i, ∑ y, w y * x y i = 0 := fun i => by
    simp only [x, mul_sub, sum_sub_distrib, ← sum_mul, hw.2, one_mul, μ, sub_self]
  obtain ⟨ν, hν⟩ := exists_expSum_stationary (a := fun y => P y * exp (β * r y))
    (fun y => mul_pos (hpos y) (exp_pos _)) x hwpos hw.2 hx
  refine ⟨ν, fun i => ?_⟩
  -- The unnormalized tilt is a constant multiple of `a(y) exp(ν · x(y))`.
  set C : ℝ := exp (∑ j, ν j * μ j)
  set E : Y → ℝ := fun y => P y * exp (β * r y + ∑ j, ν j * φ y j)
  have hE : ∀ y, E y = C * (P y * exp (β * r y) * exp (∑ j, ν j * x y j)) := fun y => by
    have hsplit : ∑ j, ν j * φ y j = ∑ j, ν j * x y j + ∑ j, ν j * μ j := by
      simp only [x, mul_sub, sum_sub_distrib, sub_add_cancel]
    simp only [E, C, hsplit, exp_add]
    ring
  have hZ : 0 < ∑ y, E y := by
    have := hP.nonempty
    exact sum_pos (fun y _ => mul_pos (hpos y) (exp_pos _)) univ_nonempty
  have hcenter : ∑ y, E y * x y i = 0 := by
    simp only [hE, mul_assoc, ← mul_sum]
    simp only [← mul_assoc] at hν ⊢
    rw [hν i, mul_zero]
  have hmean : ∑ y, E y * φ y i = μ i * ∑ y, E y := by
    have h := hcenter
    simp only [x, mul_sub, sum_sub_distrib, ← sum_mul] at h
    linarith
  have htilt : ∀ y, anchoredTilt P r φ β ν y = E y / ∑ z, E z := anchoredTilt_eq P r φ hβ ν
  simp only [htilt, div_mul_eq_mul_div, ← sum_div, hmean]
  exact mul_div_cancel_right₀ _ hZ.ne'

/-- **`AnchoredTiltExists` holds.** For every base of full support, reward, feature map and
`β > 0`, some multiplier makes the anchored tilt meet the base mean of the features. This is
`exists_isAnchored_anchoredTilt` with `w = P₀`. -/
theorem anchoredTiltExists : AnchoredTiltExists :=
  fun _ _ _ _ r φ _ hP hpos hβ => exists_isAnchored_anchoredTilt hP hpos r φ hβ.ne' hP hpos

/-- **The anchored problem has a maximizer, and it is an anchored tilt.** For a base of full
support, the target `E_{P₀}[φ]` and `β > 0`, some multiplier `ν` makes the anchored tilt the
anchored maximizer. Uniqueness is the separate theorem `IsAnchoredMaximizer.eq_anchoredTilt`. -/
theorem exists_isAnchoredMaximizer {P : Y → ℝ} (hP : IsProbabilityVector P)
    (hpos : ∀ y, 0 < P y) (r : Y → ℝ) (φ : Y → Fin n → ℝ) {β : ℝ} (hβ : 0 < β) :
    ∃ ν : Fin n → ℝ, IsAnchored φ (fun i => ∑ y, P y * φ y i) (anchoredTilt P r φ β ν) ∧
      IsAnchoredMaximizer P r φ (fun i => ∑ y, P y * φ y i) β (anchoredTilt P r φ β ν) := by
  obtain ⟨ν, hν⟩ := exists_isAnchored_anchoredTilt hP hpos r φ hβ.ne' hP hpos
  exact ⟨ν, hν, anchoredTilt_isAnchoredMaximizer hP hpos r φ _ hβ ν hν⟩

end Anchored

section Xeno

variable {Y : Type*} [Fintype Y] {n : ℕ}

omit [Fintype Y] in
/-- The real probabilities of a full-support `PMF` are positive. -/
theorem toReal_pos_of_ne_zero {P : PMF Y} (hP : ∀ y, P y ≠ 0) (y : Y) : 0 < (P y).toReal :=
  ENNReal.toReal_pos (hP y) (P.apply_ne_top y)

/-- **Some multiplier anchors xeno-reproduction.** For a full-support base and `β > 0`, some
`ν` makes the anchored tilt by the stray reward keep the base default. -/
theorem exists_isAnchored_xenoTilt (P : PMF Y) (hP : ∀ y, P y ≠ 0)
    (B : BehaviorCharacterization Y n) {β : ℝ} (hβ : 0 < β) :
    ∃ ν : Fin n → ℝ, IsAnchored B.score (defaultBehavior P B)
      (anchoredTilt (fun y => (P y).toReal) (localDeviance P B) B.score β ν) := by
  rw [defaultBehavior_eq_sum]
  exact exists_isAnchored_anchoredTilt (isProbabilityVector_pmf P) (toReal_pos_of_ne_zero hP) _
    B.score hβ.ne' (isProbabilityVector_pmf P) (toReal_pos_of_ne_zero hP)

/-- **Every anchored xeno-reproduction model is an anchored tilt.** For a full-support base,
`β > 0` and a model `Q` of anchored xeno-reproduction, the probabilities of `Q` are those of the
anchored tilt for some multiplier `ν` that keeps the base default. -/
theorem IsAnchoredXeno.exists_eq_anchoredTilt {P Q : PMF Y} (hP : ∀ y, P y ≠ 0)
    {B : BehaviorCharacterization Y n} {β : ℝ} (hβ : 0 < β) (hQ : IsAnchoredXeno P B β Q) :
    ∃ ν : Fin n → ℝ, IsAnchored B.score (defaultBehavior P B)
      (anchoredTilt (fun y => (P y).toReal) (localDeviance P B) B.score β ν) ∧
      (fun y => (Q y).toReal) =
        anchoredTilt (fun y => (P y).toReal) (localDeviance P B) B.score β ν := by
  obtain ⟨ν, hν⟩ := exists_isAnchored_xenoTilt P hP B hβ
  exact ⟨ν, hν, IsAnchoredMaximizer.eq_anchoredTilt hQ (isProbabilityVector_pmf P)
    (toReal_pos_of_ne_zero hP) hβ ν hν⟩

/-- **Anchored xeno-reproduction exists.** For a full-support base and every `β > 0`, some model
maximizes `E_Q[r] − (1/β) KL(Q ‖ P₀)` among the models that keep the base default: the `PMF` of
the anchored tilt with the multiplier of `exists_isAnchored_xenoTilt`. -/
theorem exists_isAnchoredXeno (P : PMF Y) (hP : ∀ y, P y ≠ 0)
    (B : BehaviorCharacterization Y n) {β : ℝ} (hβ : 0 < β) :
    ∃ Q : PMF Y, IsAnchoredXeno P B β Q := by
  obtain ⟨ν, hν⟩ := exists_isAnchored_xenoTilt P hP B hβ
  have hPv := isProbabilityVector_pmf P
  have hprob := anchoredTilt_isProbabilityVector hPv (localDeviance P B) B.score β ν
  refine ⟨hprob.toPMF, ?_⟩
  have hQ : (fun y => (hprob.toPMF y).toReal) =
      anchoredTilt (fun y => (P y).toReal) (localDeviance P B) B.score β ν :=
    funext hprob.toPMF_toReal
  unfold IsAnchoredXeno
  rw [hQ]
  exact anchoredTilt_isAnchoredMaximizer hPv (toReal_pos_of_ne_zero hP) _ _ _ hβ ν hν

/-- **Anchored xeno-reproduction is unique.** For a full-support base and `β > 0`, two models of
anchored xeno-reproduction are equal: both are the same anchored tilt. -/
theorem IsAnchoredXeno.unique {P Q₁ Q₂ : PMF Y} (hP : ∀ y, P y ≠ 0)
    {B : BehaviorCharacterization Y n} {β : ℝ} (hβ : 0 < β) (h₁ : IsAnchoredXeno P B β Q₁)
    (h₂ : IsAnchoredXeno P B β Q₂) : Q₁ = Q₂ := by
  obtain ⟨ν, hν, hQ₁⟩ := h₁.exists_eq_anchoredTilt hP hβ
  have hQ₂ := IsAnchoredMaximizer.eq_anchoredTilt h₂ (isProbabilityVector_pmf P)
    (toReal_pos_of_ne_zero hP) hβ ν hν
  refine PMF.ext fun y => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (Q₁.apply_ne_top y) (Q₂.apply_ne_top y)]
  exact (congrFun hQ₁ y).trans (congrFun hQ₂ y).symm

open Classical in
/-- **The anchored xeno-reproduction model** at strength `β`: the unique maximizer of
`E_Q[r] − (1/β) KL(Q ‖ P₀)` among the models that keep the base default, with `r` the stray
reward of Eq. A.7. It exists for a full-support base and `β > 0`
(`anchoredXeno_isAnchoredXeno`). Where no maximizer exists the definition returns the base. -/
noncomputable def anchoredXeno (P : PMF Y) (B : BehaviorCharacterization Y n) (β : ℝ) : PMF Y :=
  if h : ∃ Q : PMF Y, IsAnchoredXeno P B β Q then h.choose else P

/-- `anchoredXeno` is anchored xeno-reproduction, for a full-support base and `β > 0`. -/
theorem anchoredXeno_isAnchoredXeno (P : PMF Y) (hP : ∀ y, P y ≠ 0)
    (B : BehaviorCharacterization Y n) {β : ℝ} (hβ : 0 < β) :
    IsAnchoredXeno P B β (anchoredXeno P B β) := by
  have h := exists_isAnchoredXeno P hP B hβ
  rw [anchoredXeno, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- Every model of anchored xeno-reproduction is `anchoredXeno`. -/
theorem IsAnchoredXeno.eq_anchoredXeno {P Q : PMF Y} (hP : ∀ y, P y ≠ 0)
    {B : BehaviorCharacterization Y n} {β : ℝ} (hβ : 0 < β) (hQ : IsAnchoredXeno P B β Q) :
    Q = anchoredXeno P B β :=
  hQ.unique hP hβ (anchoredXeno_isAnchoredXeno P hP B hβ)

/-- **No overshoot without assuming that a maximizer exists.** Let the base have full support
and let `B` be any behavior characterization. At every `β > 0` the model `anchoredXeno` keeps
the base default, so its disruption `ρ_s` (Eq. A.2) is `0`. Its expected deviance `E_β[∂_β]`,
the mean deviance of a response from the model's own default, is at least the base value and
nondecreasing in `β`. This is `anchored_no_overshoot` without the hypothesis that the maximizers
exist; `anchoredXeno_isAnchoredXeno` supplies them. -/
theorem anchoredXeno_no_overshoot (P : PMF Y) (hP : ∀ y, P y ≠ 0)
    (B : BehaviorCharacterization Y n) :
    (∀ β, 0 < β → disruptionScore P (anchoredXeno P B β) B = 0) ∧
    (∀ β, 0 < β → expectedDeviance P B ≤ expectedDeviance (anchoredXeno P B β) B) ∧
    MonotoneOn (fun β => expectedDeviance (anchoredXeno P B β) B) (Set.Ioi 0) :=
  anchored_no_overshoot P hP B fun _ hβ => anchoredXeno_isAnchoredXeno P hP B hβ

end Xeno

end LeanInterp.Bridges
