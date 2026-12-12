import LeanInterp.Bridges.HomogenizationOvershootMoments

/-!
# Bridge: anchored xeno-reproduction (Rios-Sialer, Appendix A, Eqs. A.2, A.7, A.8)

Notation. `B : Y → [0,1]ⁿ` is the behavior characterization and `⟨B⟩_Q = E_Q[B]` the default
behavior of a model `Q`. `E_β` is the mean under the model at strength `β`, and `∂_β(y)` is the
deviance of `y` from that model's default. An **overshoot** is a fall of the expected deviance
`E_β[∂_β]` as `β` rises.

Plain xeno-reproduction (Eq. A.8) maximizes `E_Q[r] − (1/β) KL(Q ‖ P₀)` over all distributions
`Q`, where `r` is the stray reward of Eq. A.7, the deviance from the base default. Its maximizer
is the tilt `P₀ exp(β r) / Z`. The tilt can move the default behavior, and then the expected
deviance from the moving default can fall: the overshoot of `HomogenizationOvershoot.lean`.

**Anchored xeno-reproduction** adds a constraint. It maximizes the same objective over the
distributions `Q` whose default behavior is the base default, `E_Q[B] = E_{P₀}[B]`. The default
cannot move, so the disruption `ρ_s` (Eq. A.2) is `0`.

We work with general constraint features `φ : Y → ℝⁿ` and a target `μ ∈ ℝⁿ`. A distribution is
**anchored** when `E_Q[φ] = μ`. Lagrange multipliers suggest that the maximizer is an
exponential tilt `P₀ exp(β r + ν · φ) / Z` for some `ν ∈ ℝⁿ`.

* `anchoredTilt_isUniqueMaximizer`: if a tilt of that form is anchored, it is the unique
  anchored maximizer. The proof adds `(1/β) ν · φ` to the score: on anchored distributions this
  shifts the objective by a constant, and the plain variational principle
  `tilt_isUniqueMaximizer` applies.
* `anchoredMean_le_of_lt`, `anchoredMean_monotoneOn`: along any family of anchored maximizers the
  mean reward `E_β[r]` is nondecreasing in `β`. The proof compares the two optimality
  inequalities and needs no formula for the maximizer.
* `tendsto_anchoredMean`: as `β → ∞` the mean reward tends to the value of the linear program
  `max E_q[r]` over anchored distributions.
* `anchored_no_overshoot`: for the stray reward anchored at the base default, the disruption is
  `0`, the expected deviance `E_β[∂_β]` is nondecreasing in `β` and never below its base value.
* `anchored_meanSqDeviance_eq`: the mean square deviance is `E_β[r²]`. It is not monotone in
  general: `HomogenizationAnchoredCross.lean` gives two axes and four responses where it falls
  at every `β`.

Two statements are stated here and proved in later files. The multiplier `ν` always exists
(`AnchoredTiltExists`, proved as `anchoredTiltExists` in `HomogenizationAnchoredExists.lean`).
With one axis `E_β[∂_β²]` never falls (`OneAxisAnchoredMeanSqMonotone`, proved as
`oneAxisAnchoredMeanSqMonotone` in `HomogenizationAnchoredOneAxis.lean`).
-/

namespace LeanInterp.Bridges

open Finset Real Filter Topology LeanInterp LeanInterp.Homogenization LeanInterp.RLForLLM

/-! ### The anchored problem and its exponential-family maximizer -/

section Anchored

variable {Y : Type*} [Fintype Y] {n : ℕ}

/-- **The anchor constraint** `E_q[φ] = μ`. The vector `q` gives each response `y` a weight, the
features `φ y ∈ ℝⁿ` are the constrained quantities, and `μ` is their target mean. For
xeno-reproduction `φ` is the behavior score `B` and `μ` is the base default `⟨B⟩(x_p)`. -/
def IsAnchored (φ : Y → Fin n → ℝ) (μ : Fin n → ℝ) (q : Y → ℝ) : Prop :=
  ∀ i, ∑ y, q y * φ y i = μ i

/-- **The anchored score** `r + (1/β) ν · φ`. Tilting by it at strength `β` gives the exponential
family `P₀ exp(β r + ν · φ) / Z`. The vector `ν` plays the role of the Lagrange multiplier of
the anchor constraint. The formula holds for `β ≠ 0`; at `β = 0` Lean's `0⁻¹ = 0` drops the
multiplier term. -/
noncomputable def anchoredScore (r : Y → ℝ) (φ : Y → Fin n → ℝ) (β : ℝ) (ν : Fin n → ℝ)
    (y : Y) : ℝ :=
  r y + β⁻¹ * ∑ i, ν i * φ y i

/-- **The anchored tilt** `P₀(y) exp(β r(y) + ν · φ(y)) / Z`: the candidate maximizer of the
anchored problem, for a multiplier `ν` and `β ≠ 0` (`anchoredTilt_eq`). -/
noncomputable def anchoredTilt (P r : Y → ℝ) (φ : Y → Fin n → ℝ) (β : ℝ) (ν : Fin n → ℝ) :
    Y → ℝ :=
  tilt P (anchoredScore r φ β ν) β

/-- The anchored tilt written out, for `β ≠ 0`. -/
theorem anchoredTilt_eq (P r : Y → ℝ) (φ : Y → Fin n → ℝ) {β : ℝ} (hβ : β ≠ 0)
    (ν : Fin n → ℝ) (y : Y) :
    anchoredTilt P r φ β ν y = P y * exp (β * r y + ∑ i, ν i * φ y i) /
      ∑ z, P z * exp (β * r z + ∑ i, ν i * φ z i) := by
  have h : ∀ z, β * anchoredScore r φ β ν z = β * r z + ∑ i, ν i * φ z i := fun z => by
    rw [anchoredScore, mul_add, ← mul_assoc, mul_inv_cancel₀ hβ, one_mul]
  rw [anchoredTilt, tilt_eq, tiltNorm]
  simp only [h]

/-- The anchored tilt of a distribution is a distribution. -/
theorem anchoredTilt_isProbabilityVector {P : Y → ℝ} (hP : IsProbabilityVector P) (r : Y → ℝ)
    (φ : Y → Fin n → ℝ) (β : ℝ) (ν : Fin n → ℝ) :
    IsProbabilityVector (anchoredTilt P r φ β ν) :=
  tilt_isProbabilityVector hP _ β

omit [Fintype Y] in
/-- **A constant exponent leaves the base unchanged.** If `β r + ν · φ` takes one value on every
response, the anchored tilt is the base distribution itself. -/
theorem anchoredTilt_eq_self_of_const {P : Y → ℝ} [Fintype Y] (hP : IsProbabilityVector P)
    (r : Y → ℝ) (φ : Y → Fin n → ℝ) {β : ℝ} (hβ : β ≠ 0) (ν : Fin n → ℝ) {c : ℝ}
    (hc : ∀ y, β * r y + ∑ i, ν i * φ y i = c) : anchoredTilt P r φ β ν = P := by
  funext y
  rw [anchoredTilt_eq P r φ hβ, hc]
  simp only [hc, ← sum_mul, hP.2, one_mul]
  exact mul_div_cancel_right₀ _ (exp_pos c).ne'

/-- On an anchored vector the mean of the anchored score is the mean reward plus the constant
`(1/β) ν · μ`. -/
theorem sum_mul_anchoredScore {φ : Y → Fin n → ℝ} {μ : Fin n → ℝ} {q : Y → ℝ}
    (hq : IsAnchored φ μ q) (r : Y → ℝ) (β : ℝ) (ν : Fin n → ℝ) :
    ∑ y, q y * anchoredScore r φ β ν y = ∑ y, q y * r y + β⁻¹ * ∑ i, ν i * μ i := by
  have hswap : ∑ y, q y * (β⁻¹ * ∑ i, ν i * φ y i) = β⁻¹ * ∑ i, ν i * ∑ y, q y * φ y i := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => by ring
  simp only [anchoredScore, mul_add, sum_add_distrib, hswap,
    show ∀ i, ∑ y, q y * φ y i = μ i from hq]

/-- **On anchored vectors the two objectives differ by a constant.** The objective with the
anchored score is the objective with the reward plus `(1/β) ν · μ`. -/
theorem xenoObjective_anchoredScore {P : Y → ℝ} {φ : Y → Fin n → ℝ} {μ : Fin n → ℝ}
    {q : Y → ℝ} (hq : IsAnchored φ μ q) (r : Y → ℝ) (β : ℝ) (ν : Fin n → ℝ) :
    xenoObjective P (anchoredScore r φ β ν) β q =
      xenoObjective P r β q + β⁻¹ * ∑ i, ν i * μ i := by
  rw [xenoObjective_eq, xenoObjective_eq, sum_mul_anchoredScore hq]
  ring

/-- **The anchored tilt is the unique anchored maximizer.** Let the base `P₀` be a
distribution with full support, let `β > 0`, and let `ν` be a multiplier whose tilt
`P₀ exp(β r + ν · φ) / Z` meets the anchor constraint `E[φ] = μ`. Then this tilt maximizes
`E_q[r] − (1/β) KL(q ‖ P₀)` over all anchored distributions `q`, and it is the only anchored
maximizer. The proof is the Gibbs inequality of `tilt_isUniqueMaximizer`, applied to the
anchored score. -/
theorem anchoredTilt_isUniqueMaximizer {P : Y → ℝ} (hP : IsProbabilityVector P)
    (hpos : ∀ y, 0 < P y) (r : Y → ℝ) (φ : Y → Fin n → ℝ) (μ : Fin n → ℝ) {β : ℝ}
    (hβ : 0 < β) (ν : Fin n → ℝ) (hfeas : IsAnchored φ μ (anchoredTilt P r φ β ν)) :
    IsProbabilityVector (anchoredTilt P r φ β ν) ∧
    (∀ q, IsProbabilityVector q → IsAnchored φ μ q →
      xenoObjective P r β q ≤ xenoObjective P r β (anchoredTilt P r φ β ν)) ∧
    ∀ q, IsProbabilityVector q → IsAnchored φ μ q →
      (xenoObjective P r β q = xenoObjective P r β (anchoredTilt P r φ β ν) ↔
        q = anchoredTilt P r φ β ν) := by
  unfold anchoredTilt at hfeas ⊢
  obtain ⟨hprob, hle, hiff⟩ := tilt_isUniqueMaximizer hP hpos (anchoredScore r φ β ν) hβ
  have hshift : ∀ q, IsAnchored φ μ q →
      xenoObjective P r β q = xenoObjective P (anchoredScore r φ β ν) β q -
        β⁻¹ * ∑ i, ν i * μ i := fun q hq => by
    rw [xenoObjective_anchoredScore hq]
    ring
  refine ⟨hprob, fun q hq hqa => ?_, fun q hq hqa => ?_⟩
  · rw [hshift q hqa, hshift _ hfeas]
    linarith [hle q hq]
  · rw [hshift q hqa, hshift _ hfeas, sub_left_inj]
    exact hiff q hq

/-- **An anchored maximizer.** `Q` is a distribution, it meets the anchor constraint, and no
anchored distribution has a larger objective `E_q[r] − (1/β) KL(q ‖ P₀)`. -/
def IsAnchoredMaximizer (P r : Y → ℝ) (φ : Y → Fin n → ℝ) (μ : Fin n → ℝ) (β : ℝ)
    (Q : Y → ℝ) : Prop :=
  IsProbabilityVector Q ∧ IsAnchored φ μ Q ∧
    ∀ q, IsProbabilityVector q → IsAnchored φ μ q → xenoObjective P r β q ≤ xenoObjective P r β Q

/-- An anchored tilt that meets the constraint is an anchored maximizer. -/
theorem anchoredTilt_isAnchoredMaximizer {P : Y → ℝ} (hP : IsProbabilityVector P)
    (hpos : ∀ y, 0 < P y) (r : Y → ℝ) (φ : Y → Fin n → ℝ) (μ : Fin n → ℝ) {β : ℝ}
    (hβ : 0 < β) (ν : Fin n → ℝ) (hfeas : IsAnchored φ μ (anchoredTilt P r φ β ν)) :
    IsAnchoredMaximizer P r φ μ β (anchoredTilt P r φ β ν) :=
  ⟨anchoredTilt_isProbabilityVector hP r φ β ν, hfeas,
    (anchoredTilt_isUniqueMaximizer hP hpos r φ μ hβ ν hfeas).2.1⟩

/-- **Every anchored maximizer is the anchored tilt**, once an anchored tilt meets the
constraint. -/
theorem IsAnchoredMaximizer.eq_anchoredTilt {P r : Y → ℝ} {φ : Y → Fin n → ℝ}
    {μ : Fin n → ℝ} {β : ℝ} {Q : Y → ℝ} (hQ : IsAnchoredMaximizer P r φ μ β Q)
    (hP : IsProbabilityVector P) (hpos : ∀ y, 0 < P y) (hβ : 0 < β) (ν : Fin n → ℝ)
    (hfeas : IsAnchored φ μ (anchoredTilt P r φ β ν)) : Q = anchoredTilt P r φ β ν := by
  obtain ⟨hprob, hle, hiff⟩ := anchoredTilt_isUniqueMaximizer hP hpos r φ μ hβ ν hfeas
  refine (hiff Q hQ.1 hQ.2.1).1 (le_antisymm (hle Q hQ.1 hQ.2.1) ?_)
  exact hQ.2.2 _ hprob hfeas

/-- **The multiplier exists** (the statement; proved as `anchoredTiltExists`). For every base
`P₀` with full support, every reward `r`, every feature map `φ` and every `β > 0`, some
multiplier `ν` makes the anchored tilt meet the constraint `E[φ] = E_{P₀}[φ]`. This is the
standard exponential-family fact: `ν` minimizes the convex function `log Z(ν) − ν · μ`, which
grows without bound on the directions that `φ` separates because the target is the mean of a
full-support distribution. The proof is in `HomogenizationAnchoredExists.lean`. The binary
case, the rigid case and a symmetric case have explicit multipliers in
`HomogenizationAnchoredRigid.lean`. -/
def AnchoredTiltExists : Prop :=
  ∀ (Y : Type) [Fintype Y] (n : ℕ) (P r : Y → ℝ) (φ : Y → Fin n → ℝ) (β : ℝ),
    IsProbabilityVector P → (∀ y, 0 < P y) → 0 < β →
      ∃ ν : Fin n → ℝ, IsAnchored φ (fun i => ∑ y, P y * φ y i) (anchoredTilt P r φ β ν)

end Anchored

/-! ### Along anchored maximizers the mean reward rises -/

section Monotone

variable {Y : Type*} [Fintype Y] {n : ℕ}

/-- The base distribution meets the constraint whose target is its own mean. -/
theorem isAnchored_base (P : Y → ℝ) (φ : Y → Fin n → ℝ) :
    IsAnchored φ (fun i => ∑ y, P y * φ y i) P :=
  fun _ => rfl

/-- **The mean reward rises with `β`**. Let `Q₁` and `Q₂` be
anchored maximizers at strengths `0 < β₁ < β₂`. Then `E_{Q₁}[r] ≤ E_{Q₂}[r]`. Proof: each
maximizer beats the other in its own objective. Adding the two inequalities shows that the KL
divergence from the base rises, and then the second inequality makes the mean reward rise. -/
theorem anchoredMean_le_of_lt {P r : Y → ℝ} {φ : Y → Fin n → ℝ} {μ : Fin n → ℝ} {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ < β₂)
    {Q₁ Q₂ : Y → ℝ} (h₁ : IsAnchoredMaximizer P r φ μ β₁ Q₁)
    (h₂ : IsAnchoredMaximizer P r φ μ β₂ Q₂) :
    ∑ y, Q₁ y * r y ≤ ∑ y, Q₂ y * r y := by
  have hJ₁ := h₁.2.2 Q₂ h₂.1 h₂.2.1
  have hJ₂ := h₂.2.2 Q₁ h₁.1 h₁.2.1
  simp only [xenoObjective_eq] at hJ₁ hJ₂
  have hab : β₂⁻¹ < β₁⁻¹ := inv_strictAnti₀ hβ₁ hβ
  have hb : 0 < β₂⁻¹ := inv_pos.2 (hβ₁.trans hβ)
  -- Adding the two optimality inequalities: the KL divergence rises from `Q₁` to `Q₂`.
  have hadd : 0 ≤ (β₁⁻¹ - β₂⁻¹) * (klDiv Q₂ P - klDiv Q₁ P) := by nlinarith
  have hK : 0 ≤ klDiv Q₂ P - klDiv Q₁ P := (mul_nonneg_iff_of_pos_left (sub_pos.2 hab)).1 hadd
  -- The second inequality: the mean reward rises by at least `(1/β₂)` times that KL increase.
  have hgap : 0 ≤ β₂⁻¹ * (klDiv Q₂ P - klDiv Q₁ P) := mul_nonneg hb.le hK
  nlinarith

/-- **The mean reward is nondecreasing along a family of anchored maximizers.** If `Q β` is an
anchored maximizer at every `β > 0`, then `β ↦ E_{Q β}[r]` is monotone on `(0, ∞)`. No formula
for `Q β` is needed. -/
theorem anchoredMean_monotoneOn {P r : Y → ℝ} {φ : Y → Fin n → ℝ} {μ : Fin n → ℝ} {Q : ℝ → Y → ℝ}
    (hQ : ∀ β, 0 < β → IsAnchoredMaximizer P r φ μ β (Q β)) :
    MonotoneOn (fun β => ∑ y, Q β y * r y) (Set.Ioi 0) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_refl _
  · exact anchoredMean_le_of_lt ha hlt (hQ a ha) (hQ b hb)

/-- **The anchored mean reward never falls below the base.** When the target is the base mean,
the base is anchored. So an anchored maximizer at `β > 0` scores at least the base objective
`E_{P₀}[r]`, and its mean reward is at least `E_{P₀}[r]` plus `(1/β) KL(Q ‖ P₀) ≥ 0`. -/
theorem base_le_anchoredMean {P r : Y → ℝ} (hpos : ∀ y, 0 < P y)
    {φ : Y → Fin n → ℝ} {β : ℝ} (hβ : 0 < β) {Q : Y → ℝ}
    (hQ : IsAnchoredMaximizer P r φ (fun i => ∑ y, P y * φ y i) β Q)
    (hP : IsProbabilityVector P) :
    ∑ y, P y * r y ≤ ∑ y, Q y * r y := by
  have hJ := hQ.2.2 P hP (isAnchored_base P φ)
  simp only [xenoObjective_eq, klDiv_self, mul_zero, sub_zero] at hJ
  have hK := klDiv_nonneg hQ.1.1 hpos (hQ.1.2.trans hP.2.symm)
  nlinarith [mul_nonneg (inv_pos.2 hβ).le hK]

/-- **The large-`β` limit is the linear program**. Let `Q β` be an anchored
maximizer at every `β > 0`, and let `q₀` be an anchored distribution of largest mean reward:
an optimum of the linear program `max E_q[r]` subject to the anchor. Then `E_{Q β}[r]` tends to
`E_{q₀}[r]` as `β → ∞`. Proof: `Q β` is anchored, so its mean is at most the optimum; it beats
`q₀` in the objective, so its mean is at least `E_{q₀}[r] − (1/β) KL(q₀ ‖ P₀)`. -/
theorem tendsto_anchoredMean {P r : Y → ℝ} (hP : IsProbabilityVector P)
    (hpos : ∀ y, 0 < P y) {φ : Y → Fin n → ℝ} {μ : Fin n → ℝ} {Q : ℝ → Y → ℝ}
    (hQ : ∀ β, 0 < β → IsAnchoredMaximizer P r φ μ β (Q β))
    {q₀ : Y → ℝ} (hq₀ : IsProbabilityVector q₀) (hq₀a : IsAnchored φ μ q₀)
    (hopt : ∀ q, IsProbabilityVector q → IsAnchored φ μ q →
      ∑ y, q y * r y ≤ ∑ y, q₀ y * r y) :
    Tendsto (fun β => ∑ y, Q β y * r y) atTop (𝓝 (∑ y, q₀ y * r y)) := by
  have hlow : Tendsto (fun β : ℝ => ∑ y, q₀ y * r y - β⁻¹ * klDiv q₀ P) atTop
      (𝓝 (∑ y, q₀ y * r y)) := by
    have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (klDiv q₀ P)
    simpa only [zero_mul, sub_zero] using tendsto_const_nhds.sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with β hβ
    have hJ := (hQ β hβ).2.2 q₀ hq₀ hq₀a
    simp only [xenoObjective_eq] at hJ
    have hQβ := (hQ β hβ).1
    have hK := klDiv_nonneg hQβ.1 hpos (hQβ.2.trans hP.2.symm)
    nlinarith [mul_nonneg (inv_pos.2 hβ).le hK]
  · filter_upwards [eventually_gt_atTop 0] with β hβ
    exact hopt _ (hQ β hβ).1 (hQ β hβ).2.1

end Monotone

/-! ### The stray reward anchored at the base default -/

section Deviance

variable {Y : Type*} [Fintype Y] {n : ℕ}

/-- **Anchored xeno-reproduction at strength `β`.** The model `Q` maximizes
`E_Q[r] − (1/β) KL(Q ‖ P₀)` with `r` the stray reward of Eq. A.7, among all models whose default
behavior is the base default `⟨B⟩_{P₀}`. -/
def IsAnchoredXeno (P : PMF Y) (B : BehaviorCharacterization Y n) (β : ℝ) (Q : PMF Y) : Prop :=
  IsAnchoredMaximizer (fun y => (P y).toReal) (localDeviance P B) B.score (defaultBehavior P B) β
    (fun y => (Q y).toReal)

/-- The default behavior is the mean of the score vector under the real probabilities. -/
theorem defaultBehavior_eq_sum (P : PMF Y) (B : BehaviorCharacterization Y n) :
    defaultBehavior P B = fun i => ∑ y, (P y).toReal * B.score y i := by
  funext i
  rw [defaultBehavior, expectation_eq_sum]

/-- **An anchored model keeps the base default.** -/
theorem defaultBehavior_eq_of_isAnchored {P Q : PMF Y} {B : BehaviorCharacterization Y n}
    (h : IsAnchored B.score (defaultBehavior P B) (fun y => (Q y).toReal)) :
    defaultBehavior Q B = defaultBehavior P B := by
  rw [defaultBehavior_eq_sum Q B]
  exact funext h

/-- **An anchored model has zero disruption** (Eq. A.2): its default does not move. -/
theorem disruptionScore_eq_zero_of_isAnchored {P Q : PMF Y} {B : BehaviorCharacterization Y n}
    (h : IsAnchored B.score (defaultBehavior P B) (fun y => (Q y).toReal)) :
    disruptionScore P Q B = 0 := by
  simp [disruptionScore, defaultBehavior_eq_of_isAnchored h, rms]

/-- Under an anchored model the deviance from its own default is the stray reward. -/
theorem localDeviance_eq_of_isAnchored {P Q : PMF Y} {B : BehaviorCharacterization Y n}
    (h : IsAnchored B.score (defaultBehavior P B) (fun y => (Q y).toReal)) :
    localDeviance Q B = localDeviance P B := by
  funext y
  rw [localDeviance, localDeviance, defaultBehavior_eq_of_isAnchored h]

/-- Under an anchored model the expected deviance is the mean stray reward. -/
theorem expectedDeviance_eq_of_isAnchored {P Q : PMF Y} {B : BehaviorCharacterization Y n}
    (h : IsAnchored B.score (defaultBehavior P B) (fun y => (Q y).toReal)) :
    expectedDeviance Q B = ∑ y, (Q y).toReal * localDeviance P B y := by
  rw [expectedDeviance, localDeviance_eq_of_isAnchored h, expectation_eq_sum]

/-- **The mean square deviance of an anchored model is the mean square stray reward**,
`E_Q[∂_Q²] = E_Q[r²]`: the parallel-axis identity `meanSq_reoriented_eq` with zero disruption.
This quantity need not be monotone in `β` (`crossFour_meanSq_strictAnti`). -/
theorem anchored_meanSqDeviance_eq {P Q : PMF Y} {B : BehaviorCharacterization Y n}
    (h : IsAnchored B.score (defaultBehavior P B) (fun y => (Q y).toReal)) :
    meanSqDeviance Q B = ∑ y, (Q y).toReal * localDeviance P B y ^ 2 := by
  rw [meanSqDeviance, localDeviance_eq_of_isAnchored h, expectation_eq_sum]

/-- **Anchored xeno-reproduction never overshoots**. Let the base `P₀` have full
support and let `Q β` be anchored xeno-reproduction at every `β > 0`. Then the disruption is `0`
at every `β`, the expected deviance `E_β[∂_β]` from the (unmoved) default is at least its base
value, and it is nondecreasing in `β`. Proof: under an anchored model `∂_β` is the stray reward,
and the mean reward rises along anchored maximizers (`anchoredMean_monotoneOn`). The maximizers
always exist: `anchoredXeno_no_overshoot` states the result without that hypothesis. -/
theorem anchored_no_overshoot (P : PMF Y) (hP : ∀ y, P y ≠ 0)
    (B : BehaviorCharacterization Y n) {Q : ℝ → PMF Y}
    (hQ : ∀ β, 0 < β → IsAnchoredXeno P B β (Q β)) :
    (∀ β, 0 < β → disruptionScore P (Q β) B = 0) ∧
    (∀ β, 0 < β → expectedDeviance P B ≤ expectedDeviance (Q β) B) ∧
    MonotoneOn (fun β => expectedDeviance (Q β) B) (Set.Ioi 0) := by
  have hpos : ∀ y, 0 < (P y).toReal := fun y => ENNReal.toReal_pos (hP y) (P.apply_ne_top y)
  have hPv := isProbabilityVector_pmf P
  have hdev : ∀ β, 0 < β → expectedDeviance (Q β) B =
      ∑ y, (Q β y).toReal * localDeviance P B y := fun β hβ =>
    expectedDeviance_eq_of_isAnchored (hQ β hβ).2.1
  refine ⟨fun β hβ => disruptionScore_eq_zero_of_isAnchored (hQ β hβ).2.1,
    fun β hβ => ?_, fun a ha b hb hab => ?_⟩
  · have hQβ := hQ β hβ
    unfold IsAnchoredXeno at hQβ
    rw [defaultBehavior_eq_sum P B] at hQβ
    rw [hdev β hβ, expectedDeviance, expectation_eq_sum]
    exact base_le_anchoredMean hpos hβ hQβ hPv
  · simp only [hdev a ha, hdev b hb]
    exact anchoredMean_monotoneOn (Q := fun β y => (Q β y).toReal) hQ ha hb hab

/-- **One axis, no fall of the mean square deviance** (the statement; proved as
`oneAxisAnchoredMeanSqMonotone` in `HomogenizationAnchoredOneAxis.lean`). With a single behavior
axis, the mean square deviance `E_β[∂_β²]` along anchored xeno-reproduction is nondecreasing in
`β`. With two axes this fails (`crossFour_meanSq_strictAnti`). -/
def OneAxisAnchoredMeanSqMonotone : Prop :=
  ∀ (Y : Type) [Fintype Y] (P : PMF Y) (B : BehaviorCharacterization Y 1) (Q : ℝ → PMF Y),
    (∀ y, P y ≠ 0) → (∀ β, 0 < β → IsAnchoredXeno P B β (Q β)) →
      MonotoneOn (fun β => meanSqDeviance (Q β) B) (Set.Ioi 0)

end Deviance

end LeanInterp.Bridges
