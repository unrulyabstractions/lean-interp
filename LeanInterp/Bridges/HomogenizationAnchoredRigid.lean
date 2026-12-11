import LeanInterp.Bridges.HomogenizationAnchored

/-!
# Bridge: rigid anchors and the existence of the multiplier (Rios-Sialer, Appendix A)

Anchored xeno-reproduction (`HomogenizationAnchored.lean`) maximizes
`E_Q[r] − (1/β) KL(Q ‖ P₀)` over the models `Q` that keep the base default, `E_Q[φ] = E_{P₀}[φ]`.
This file asks when that constraint leaves any room to move, and proves that the multiplier of
the exponential-family maximizer exists in two cases.

* **Rigid features.** Write `(1, φ(y)) ∈ ℝⁿ⁺¹` for the augmented feature of a response. If these
  vectors are linearly independent, the anchor constraint has a single solution, the base
  itself (`eq_of_isAnchored_of_linearIndependent`). The anchored model is then `P₀` at every `β`
  (`anchoredMaximizer_eq_base`, `base_isAnchoredMaximizer`). Linear independence needs at most
  `n + 1` responses for `n` axes.
* **More responses than axes plus one.** If there are more than `n + 1` responses, the augmented
  features are dependent (`not_linearIndependent_of_card_lt`) and some anchored distribution
  differs from the base (`exists_anchored_ne_base`). So anchoring always leaves room to move with
  more than `n + 1` responses. With at most `n + 1` responses it freezes the model whenever the
  augmented features are independent.
* **Binary existence.** On the two responses `false` and `true` with different scores on one
  axis, the multiplier `ν = β (r(false) − r(true)) / (φ(true) − φ(false))` makes the exponent
  constant. The anchored tilt is the base, it is an anchored maximizer, and every anchored
  maximizer equals it (`binary_anchoredTilt_eq_self`,
  `binary_anchored_frozen`). In the binary example `baseTenth` (base share `1/10` on the axis
  `evenSplit`, where response `true` scores `1` and `false` scores `0`) the expected deviance
  stays at `9/50` for every `β` (`tenth_anchored_frozen`).
* **Symmetric existence.** If a permutation of the responses preserves the base and the reward
  and reflects the features about the target, the plain tilt (`ν = 0`) is already anchored
  (`tilt_isAnchored_of_symmetric`). The three-response example `symThree` (scores `0, 1/2, 1`
  under the uniform base `uniformResponses`) is an instance (`symThree_anchored`).
-/

namespace LeanInterp.Bridges

open Finset Real LeanInterp LeanInterp.Homogenization LeanInterp.RLForLLM

/-! ### Rigid features freeze the model -/

section Rigid

variable {Y : Type*} [Fintype Y] {n : ℕ}

/-- **The augmented feature** `(1, φ(y)) ∈ ℝⁿ⁺¹`. Its first entry records total mass, the others
record the constrained features. A vector `q` is a normalized anchored vector exactly when
`∑ q(y) (1, φ(y)) = (1, μ)`. -/
def augmentedFeature (φ : Y → Fin n → ℝ) (y : Y) : Fin (n + 1) → ℝ :=
  Fin.cons 1 (φ y)

/-- A weighted sum of augmented features is the total weight followed by the weighted features. -/
theorem sum_smul_augmentedFeature (φ : Y → Fin n → ℝ) (g : Y → ℝ) :
    ∑ y, g y • augmentedFeature φ y = Fin.cons (∑ y, g y) fun i => ∑ y, g y * φ y i := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [augmentedFeature, Finset.sum_apply]
  · simp [augmentedFeature, Finset.sum_apply]

/-- **Independent augmented features pin the distribution.** If the vectors `(1, φ(y))` are
linearly independent, two vectors of total mass `1` with the same feature means are equal. -/
theorem eq_of_isAnchored_of_linearIndependent {φ : Y → Fin n → ℝ}
    (hli : LinearIndependent ℝ (augmentedFeature φ)) {p q : Y → ℝ} (hp : ∑ y, p y = 1)
    (hq : ∑ y, q y = 1) {μ : Fin n → ℝ} (hpa : IsAnchored φ μ p) (hqa : IsAnchored φ μ q) :
    p = q := by
  have hzero : ∑ y, (p y - q y) • augmentedFeature φ y = 0 := by
    rw [sum_smul_augmentedFeature]
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [sum_sub_distrib, hp, hq]
    · simp [sub_mul, sum_sub_distrib, hpa i, hqa i]
  funext y
  linarith [Fintype.linearIndependent_iff.1 hli _ hzero y]

/-- **Rigid features freeze the model**. If the augmented features are
linearly independent, every maximizer anchored to the base mean of `φ` is the base `P₀`, at
every `β`. -/
theorem anchoredMaximizer_eq_base {P r : Y → ℝ} {φ : Y → Fin n → ℝ}
    (hli : LinearIndependent ℝ (augmentedFeature φ)) (hP : IsProbabilityVector P) {β : ℝ}
    {Q : Y → ℝ} (hQ : IsAnchoredMaximizer P r φ (fun i => ∑ y, P y * φ y i) β Q) : Q = P :=
  eq_of_isAnchored_of_linearIndependent hli hQ.1.2 hP.2 hQ.2.1 (isAnchored_base P φ)

/-- With rigid features the base is an anchored maximizer at every `β`: it is the only anchored
distribution. -/
theorem base_isAnchoredMaximizer {P : Y → ℝ} (r : Y → ℝ) {φ : Y → Fin n → ℝ}
    (hli : LinearIndependent ℝ (augmentedFeature φ)) (hP : IsProbabilityVector P) (β : ℝ) :
    IsAnchoredMaximizer P r φ (fun i => ∑ y, P y * φ y i) β P :=
  ⟨hP, isAnchored_base P φ, fun q hq hqa => by
    rw [eq_of_isAnchored_of_linearIndependent hli hq.2 hP.2 hqa (isAnchored_base P φ)]⟩

/-- **Independence needs few responses.** With more than `n + 1` responses the augmented
features in `ℝⁿ⁺¹` are linearly dependent. -/
theorem not_linearIndependent_of_card_lt (φ : Y → Fin n → ℝ) (hcard : n + 1 < Fintype.card Y) :
    ¬ LinearIndependent ℝ (augmentedFeature φ) := by
  intro hli
  have h := hli.fintype_card_le_finrank
  rw [Module.finrank_fin_fun] at h
  omega

/-- **More responses than axes plus one leave room to move**. Let the base have full
support on more than `n + 1` responses. Then some distribution other than the base keeps the
base mean of every feature. Proof: take a nonzero dependence `g` among the augmented features
and move the base along `g` by a step small enough to keep every mass nonnegative. -/
theorem exists_anchored_ne_base {P : Y → ℝ} (hP : IsProbabilityVector P) (hpos : ∀ y, 0 < P y)
    (φ : Y → Fin n → ℝ) (hcard : n + 1 < Fintype.card Y) :
    ∃ q, IsProbabilityVector q ∧ IsAnchored φ (fun i => ∑ y, P y * φ y i) q ∧ q ≠ P := by
  obtain ⟨g, hg, y₀, hy₀⟩ :=
    Fintype.not_linearIndependent_iff.1 (not_linearIndependent_of_card_lt φ hcard)
  rw [sum_smul_augmentedFeature] at hg
  have hg0 : ∑ y, g y = 0 := by simpa using congrFun hg 0
  have hgi : ∀ i, ∑ y, g y * φ y i = 0 := fun i => by simpa using congrFun hg i.succ
  have : Nonempty Y := hP.nonempty
  obtain ⟨ym, hym⟩ := Finite.exists_min P
  set S := ∑ y, |g y|
  have habs : ∀ y, |g y| ≤ S := fun y =>
    single_le_sum (f := fun y => |g y|) (fun y _ => abs_nonneg _) (mem_univ y)
  have hS : 0 < S := lt_of_lt_of_le (abs_pos.2 hy₀) (habs y₀)
  set ε := P ym / S
  have hε : 0 < ε := div_pos (hpos ym) hS
  refine ⟨fun y => P y + ε * g y, ⟨fun y => ?_, ?_⟩, fun i => ?_, fun h => ?_⟩
  · have h1 : ε * |g y| ≤ P ym := by
      calc ε * |g y| ≤ ε * S := mul_le_mul_of_nonneg_left (habs y) hε.le
        _ = P ym := div_mul_cancel₀ _ hS.ne'
    have h2 := neg_abs_le (g y)
    nlinarith [hym y]
  · rw [sum_add_distrib, ← mul_sum, hg0, mul_zero, add_zero, hP.2]
  · simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, hgi i, mul_zero, add_zero]
  · have := congrFun h y₀
    simp only [add_eq_left, mul_eq_zero] at this
    rcases this with h | h
    · exact hε.ne' h
    · exact hy₀ h

end Rigid

/-! ### Existence of the multiplier: the binary case -/

section Binary

/-- **The binary multiplier exists.** On two responses with different scores on
one axis, the multiplier `ν = β (r(false) − r(true)) / (φ(true) − φ(false))` makes the exponent
`β r + ν φ` constant, so the anchored tilt is the base itself. -/
theorem binary_anchoredTilt_eq_self {P : Bool → ℝ} (hP : IsProbabilityVector P) (r : Bool → ℝ)
    (φ : Bool → Fin 1 → ℝ) (hφ : φ true 0 ≠ φ false 0) {β : ℝ} (hβ : β ≠ 0) :
    anchoredTilt P r φ β (fun _ => β * (r false - r true) / (φ true 0 - φ false 0)) = P := by
  have hd : φ true 0 - φ false 0 ≠ 0 := sub_ne_zero.2 hφ
  refine anchoredTilt_eq_self_of_const hP r φ hβ _
    (c := β * r false + β * (r false - r true) / (φ true 0 - φ false 0) * φ false 0) ?_
  intro y
  cases y
  · simp
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, sum_singleton]
    field_simp
    ring

/-- **A binary anchor freezes the model.** Let the base have full support
on two responses with different scores on one axis. For every reward `r` and every `β > 0`, the
base is an anchored maximizer, and every anchored maximizer is the base. -/
theorem binary_anchored_frozen {P : Bool → ℝ} (hP : IsProbabilityVector P)
    (hpos : ∀ y, 0 < P y) (r : Bool → ℝ) (φ : Bool → Fin 1 → ℝ) (hφ : φ true 0 ≠ φ false 0)
    {β : ℝ} (hβ : 0 < β) :
    IsAnchoredMaximizer P r φ (fun i => ∑ y, P y * φ y i) β P ∧
      ∀ Q, IsAnchoredMaximizer P r φ (fun i => ∑ y, P y * φ y i) β Q → Q = P := by
  have hself := binary_anchoredTilt_eq_self hP r φ hφ hβ.ne'
  have hfeas : IsAnchored φ (fun i => ∑ y, P y * φ y i)
      (anchoredTilt P r φ β (fun _ => β * (r false - r true) / (φ true 0 - φ false 0))) := by
    rw [hself]
    exact isAnchored_base P φ
  have hmax := anchoredTilt_isAnchoredMaximizer hP hpos r φ _ hβ _ hfeas
  rw [hself] at hmax
  refine ⟨hmax, fun Q hQ => ?_⟩
  rw [hQ.eq_anchoredTilt hP hpos hβ _ hfeas, hself]

/-- **Sanity check for `eq_of_isAnchored_of_linearIndependent`.** The augmented features
`(1, 1)` and `(1, 0)` of the binary axis `evenSplit` are linearly independent. -/
theorem evenSplit_augmented_linearIndependent :
    LinearIndependent ℝ (augmentedFeature evenSplit.score) := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  rw [sum_smul_augmentedFeature] at hg
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  simp only [Fintype.sum_bool, Fin.cons_zero, Pi.zero_apply] at h0
  simp only [Fintype.sum_bool, evenSplit, Pi.zero_apply] at h1
  have h1' : g true = 0 := by simpa using h1
  intro y
  cases y
  · linarith
  · exact h1'

/-- **The binary example is frozen**. With base share `1/10` on the binary axis
`evenSplit`, every anchored xeno-reproduction `Q` at `β > 0` is the base model: its share stays
`1/10` and its expected deviance stays `9/50`. Plain xeno-reproduction moves the share to
`81/82` at `strongTilt` (`reoriented_deviance_not_mono`). -/
theorem tenth_anchored_frozen {β : ℝ} (hβ : 0 < β) {Q : PMF Bool}
    (hQ : IsAnchoredXeno baseTenth evenSplit β Q) :
    (∀ y, (Q y).toReal = (baseTenth y).toReal) ∧ expectedDeviance Q evenSplit = 9 / 50 := by
  have hpos : ∀ y, 0 < (baseTenth y).toReal := fun y =>
    ENNReal.toReal_pos (baseTenth_ne_zero y) (baseTenth.apply_ne_top y)
  unfold IsAnchoredXeno at hQ
  rw [defaultBehavior_eq_sum] at hQ
  have hφ : evenSplit.score true 0 ≠ evenSplit.score false 0 := by simp [evenSplit]
  have hEq := (binary_anchored_frozen (isProbabilityVector_pmf baseTenth) hpos _ _ hφ hβ).2 _ hQ
  refine ⟨fun y => congrFun hEq y, ?_⟩
  have hdef : IsAnchored evenSplit.score (defaultBehavior baseTenth evenSplit)
      (fun y => (Q y).toReal) := by
    rw [hEq, defaultBehavior_eq_sum]
    exact isAnchored_base _ _
  have hQy : ∀ y, (Q y).toReal = (baseTenth y).toReal := fun y => congrFun hEq y
  rw [expectedDeviance_eq_of_isAnchored hdef, Fintype.sum_bool]
  simp only [hQy, baseTenth_toReal, baseTenth_localDeviance, ↓reduceIte, Bool.false_eq_true]
  norm_num

/-- **Sanity check for `tenth_anchored_frozen`.** Its hypothesis holds: the base model is
anchored xeno-reproduction of `baseTenth` at every `β`, because it is the only anchored model. -/
theorem tenth_base_isAnchoredXeno (β : ℝ) : IsAnchoredXeno baseTenth evenSplit β baseTenth := by
  unfold IsAnchoredXeno
  rw [defaultBehavior_eq_sum]
  exact base_isAnchoredMaximizer _ evenSplit_augmented_linearIndependent
    (isProbabilityVector_pmf baseTenth) β

/-- **Sanity check for `anchoredMaximizer_eq_base`.** Its hypotheses hold for the binary
example: the augmented features of `evenSplit` are independent, and any anchored maximizer of
`baseTenth` is the base. -/
theorem tenth_anchoredMaximizer_eq_base {β : ℝ} {Q : PMF Bool}
    (hQ : IsAnchoredXeno baseTenth evenSplit β Q) :
    (fun y => (Q y).toReal) = fun y => (baseTenth y).toReal := by
  unfold IsAnchoredXeno at hQ
  rw [defaultBehavior_eq_sum] at hQ
  exact anchoredMaximizer_eq_base evenSplit_augmented_linearIndependent
    (isProbabilityVector_pmf baseTenth) hQ

end Binary

/-! ### Existence of the multiplier: a symmetric case -/

section Symmetric

variable {Y : Type*} [Fintype Y] {n : ℕ}

/-- **Symmetry anchors the plain tilt.** Let a permutation `σ` of the responses
preserve the base and the reward, and reflect each feature about its target:
`φ(σ y) = 2 μ − φ(y)`. Then the plain tilt `P₀ exp(β r) / Z` has feature mean `μ`, so the
multiplier `ν = 0` works. -/
theorem tilt_isAnchored_of_symmetric {P r : Y → ℝ} (hP : IsProbabilityVector P)
    {φ : Y → Fin n → ℝ} {μ : Fin n → ℝ} (σ : Y ≃ Y) (hPσ : ∀ y, P (σ y) = P y)
    (hrσ : ∀ y, r (σ y) = r y) (hφσ : ∀ y i, φ (σ y) i = 2 * μ i - φ y i) (β : ℝ) :
    IsAnchored φ μ (tilt P r β) := by
  have htσ : ∀ y, tilt P r β (σ y) = tilt P r β y := fun y => by
    rw [tilt_eq, tilt_eq, hPσ, hrσ]
  intro i
  have hsum := (tilt_isProbabilityVector hP r β).2
  have hre : ∑ y, tilt P r β y * φ y i = ∑ y, tilt P r β y * (2 * μ i - φ y i) := by
    rw [← Equiv.sum_comp σ]
    exact sum_congr rfl fun y _ => by rw [htσ, hφσ]
  have h2 : ∑ y, tilt P r β y * (2 * μ i - φ y i) =
      2 * μ i - ∑ y, tilt P r β y * φ y i := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum]
    ring
  linarith

/-- With `ν = 0` the anchored tilt is the plain tilt. -/
theorem anchoredTilt_zero (P r : Y → ℝ) (φ : Y → Fin n → ℝ) (β : ℝ) :
    anchoredTilt P r φ β 0 = tilt P r β := by
  rw [anchoredTilt]
  congr 1
  funext y
  simp [anchoredScore]

/-- **Sanity check for `tilt_isAnchored_of_symmetric`.** In the symmetric example `symThree`
(scores `0, 1/2, 1`, uniform base, default `1/2`), the reversal of the three responses meets
every hypothesis. So for every `β > 0` the plain tilt `symTilt β` (the `PMF` of
`P₀ exp(β r) / Z`) is anchored xeno-reproduction. -/
theorem symThree_anchored {β : ℝ} (hβ : 0 < β) :
    IsAnchoredXeno (uniformResponses (Fin 3)) symThree β (symTilt β) := by
  have hpos : ∀ y, 0 < (uniformResponses (Fin 3) y).toReal := fun y => by
    rw [uniformThree_toReal]; norm_num
  have hfeas : IsAnchored symThree.score (defaultBehavior (uniformResponses (Fin 3)) symThree)
      (anchoredTilt (fun y => (uniformResponses (Fin 3) y).toReal)
        (localDeviance (uniformResponses (Fin 3)) symThree) symThree.score β 0) := by
    rw [anchoredTilt_zero]
    refine tilt_isAnchored_of_symmetric (isProbabilityVector_pmf _) Fin.revPerm
      (fun y => by simp only [uniformThree_toReal]) (fun y => ?_) (fun y i => ?_) β
    · rw [symThree_stray, symThree_stray]
      fin_cases y <;> simp
    · have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [symThree_default]
      fin_cases y <;> norm_num [symThree]
  have h := anchoredTilt_isAnchoredMaximizer (isProbabilityVector_pmf _) hpos
    (localDeviance (uniformResponses (Fin 3)) symThree) symThree.score _ hβ 0 hfeas
  rw [anchoredTilt_zero] at h
  unfold IsAnchoredXeno
  have hsym : (fun y => (symTilt β y).toReal) =
      tilt (fun y => (uniformResponses (Fin 3) y).toReal)
        (localDeviance (uniformResponses (Fin 3)) symThree) β := funext fun y =>
    tiltPMF_toReal _ _ _ y
  rw [hsym]
  exact h

/-- **Sanity check for `exists_anchored_ne_base`.** The symmetric example has three responses
and one axis, so `n + 1 = 2 < 3`. Some distribution other than the uniform base keeps the
default at `1/2`. -/
theorem symThree_exists_anchored_ne_base :
    ∃ q, IsProbabilityVector q ∧
      IsAnchored symThree.score
        (fun i => ∑ y, (uniformResponses (Fin 3) y).toReal * symThree.score y i) q ∧
      q ≠ fun y => (uniformResponses (Fin 3) y).toReal :=
  exists_anchored_ne_base (isProbabilityVector_pmf _)
    (fun y => by rw [uniformThree_toReal]; norm_num) _ (by simp)

end Symmetric

end LeanInterp.Bridges
