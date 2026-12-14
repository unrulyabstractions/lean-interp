import LeanInterp.QueerSpectral.OperatorNorm
import LeanInterp.QueerSpectral.Coalitions
import LeanInterp.QueerSpectral.ObliqueRecord
import LeanInterp.SwarmCollusion.AppropriatenessReadings

/-!
# Coupled closed-loop dynamics and concrete `LeanInterp` operator instances

`OperatorNorm.lean` defines `IsAttractingSelfConsistent T p` as convergence of the **frozen-data**
(inner-loop) iterates `q_{n+1} = T p q_n` with `p` held fixed. This file separates frozen-data
attraction from stability of the **coupled closed-loop** dynamics `p_{n+1} = T p_n p_n` and
instantiates the operator framework directly on concrete operators from across `LeanInterp`.

## Main results

1. **Two-way separation of frozen-`p` vs. coupled `p ↦ T p p` dynamics.**
   * `dampedCoupledModeOp_frozen_attracting_coupled_repelling` and
     `dampedCoupledModeOp_simplex_continuous_and_repelling`: for the `1/2`-contractive,
     simplex-preserving operator `dampedPull (1 / 2) (fun r => modeTilt 1 r r)` (continuous on
     `Δ(Fin 2) × ℝ²`), `uniformVec 2` is globally frozen-`p` attracting and satisfies
     `IsAttractingSelfConsistent`, yet is strictly **repelling** in one step under `coupledStep`.
   * `swapDampedOp_coupled_attracting_frozen_nonattracting` and
     `swapDampedOp_globallyAsymptoticallyStable`: for the continuous, simplex-preserving operator
     `T p q = (1 - |p 0 - 1/2|) swap(q) + |p 0 - 1/2| uniformVec 2`, `uniformVec 2` **fails**
     `IsAttractingSelfConsistent` (frozen map is a period-2 swap), yet is **coupled globally
     asymptotically stable** (both Lyapunov stable and globally attracting) from every probability
     vector on `Fin 2`.
   * `modeTilt_neg_no_attractingSelfConsistent` and `visibilityMap_eq_modeTilt_coupledStep`: for
     `0 < β` (so `-β < 0`) on `|Y| ≥ 2`, `modeTilt (-β)` has an **empty** frozen-`p` attracting
     self-consistent set, yet its coupled step `p ↦ modeTilt (-β) p p` is identically
     `Coalitions.visibilityMap β p`, whose derivative at `uniformVec k` is `(1 - β/k)` (linearly
     attracting for `0 < β < 2k`, `k ≥ 2`).

2. **Concrete `LeanInterp` operator bridges.**
   * `readingMap_fixedSet_eq_range`, `readingMap_fixedSet_eq_band`: `ObliqueRecord.readingMap` is
     an idempotent linear operator whose fixed set equals its range, the band `B`.
   * `tiltOp_eq_gibbsPolicy`: `tiltOp r β p q` is definitionally (`rfl`)
     `RLForLLM.gibbsPolicy q (r p) β⁻¹` (temperature correspondence for `β ≠ 0`).
   * `visibilityMap_fixed_uniform_and_dirac`: `Coalitions.visibilityMap β` fixes `uniformVec k` and
     every vertex `dirac i`.
   * `readingLaw_isSimplexGlobalAttractingNorm`, `allowedLaw_idempotent`,
     `readingLaw_iter_not_idempotent`: `readingLaw_isSimplexGlobalAttractingNorm` records the
     constant one-step readout `fun _ _ => readingLaw P R q`; genuinely iterating single-reading
     conditioning `Q ↦ allowedLaw Q Ri` is an idempotent projection (`allowedLaw_idempotent`),
     whereas iterating `Q ↦ readingLaw Q R q` over `|ι| ≥ 2` readings is **not** idempotent and
     drifts toward the cautious complement `Y \ ⋃ R` (`readingLaw_iter_not_idempotent`).
-/

namespace LeanInterp.QueerSpectral

open Finset Real Filter Topology LeanInterp LeanInterp.RLForLLM LeanInterp.Bridges
  LeanInterp.SwarmCollusion.Appropriateness

/-! ### Coupled closed-loop dynamics -/

section CoupledDynamics

variable {Y : Type*} [Fintype Y]

/-- One step of the **coupled closed-loop** dynamics `p ↦ T p p` where the dataset distribution
updates together with its induced operator. -/
def coupledStep (T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)) (p : Y → ℝ) : Y → ℝ :=
  T p p

/-- `p` is **coupled locally attracting** under `T` when `p` is a self-consistent probability
vector and all probability vectors sufficiently close to `p` converge to `p` under iterates of
`coupledStep T`. Note: this is **attractivity** only (it neither implies Lyapunov stability nor
forces intermediate iterates to stay in `Δ(Y)`; see `IsCoupledLyapunovStable` and
`IsCoupledGloballyAsymptoticallyStable`). -/
def IsCoupledLocallyAttracting (T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)) (p : Y → ℝ) : Prop :=
  IsSelfConsistent T p ∧
    ∃ δ : ℝ, 0 < δ ∧
      ∀ p₀, IsProbabilityVector p₀ → dist p₀ p < δ →
        Tendsto (fun n => (coupledStep T)^[n] p₀) atTop (𝓝 p)

/-- `p` is **coupled globally attracting** under `T` when `p` is a self-consistent probability
vector and iterates of `coupledStep T` converge to `p` from every probability vector. Note: this is
**global attractivity** only (not Lyapunov stability and not simplex invariance). -/
def IsCoupledGlobalAttracting (T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)) (p : Y → ℝ) : Prop :=
  IsSelfConsistent T p ∧
    ∀ p₀, IsProbabilityVector p₀ → Tendsto (fun n => (coupledStep T)^[n] p₀) atTop (𝓝 p)

/-- `p` is **coupled Lyapunov stable** under `T` when `p` is self-consistent and every
`ε`-neighborhood of `p` traps the entire coupled orbit from all probability vectors in some
`δ`-neighborhood of `p`. -/
def IsCoupledLyapunovStable (T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)) (p : Y → ℝ) : Prop :=
  IsSelfConsistent T p ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ p₀, IsProbabilityVector p₀ → dist p₀ p < δ →
        ∀ n : ℕ, dist ((coupledStep T)^[n] p₀) p < ε

/-- `p` is **coupled globally asymptotically stable** under `T` when `T r` preserves the simplex
for every `r ∈ Δ(Y)`, and `p` is both coupled Lyapunov stable and coupled globally attracting. -/
def IsCoupledGloballyAsymptoticallyStable (T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ))
    (p : Y → ℝ) : Prop :=
  (∀ r, IsProbabilityVector r → PreservesSimplex (T r)) ∧
    IsCoupledLyapunovStable T p ∧ IsCoupledGlobalAttracting T p

/-- Every coupled globally attracting fixed point is coupled locally attracting. -/
theorem IsCoupledGlobalAttracting.toLocal {T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)} {p : Y → ℝ}
    (h : IsCoupledGlobalAttracting T p) : IsCoupledLocallyAttracting T p :=
  ⟨h.1, 1, one_pos, fun p₀ hp₀ _ => h.2 p₀ hp₀⟩

end CoupledDynamics

/-! ### Direction 1: Frozen-`p` globally attracting, coupled repelling -/

section FrozenVsCoupledDir1

/-- Simplex-preserving, `1/2`-contractive operator `T p q = (1/2) q + (1/2) modeTilt 1 p p`
on `Fin 2`, smooth on a neighborhood of `Δ(Fin 2) × ℝ²` (singular only where `tiltNorm p p 1 = 0`).
-/
noncomputable def dampedCoupledModeOp : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  dampedPull (1 / 2) (fun r => modeTilt 1 r r)

private theorem modeTilt_one_step_gt {p : Fin 2 → ℝ} (hp : IsProbabilityVector p)
    (hpos : ∀ i, 0 < p i) (hgt : (1 / 2 : ℝ) < p 0) :
    p 0 < modeTilt 1 p p 0 := by
  have hsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.2
  have hp1_lt : p 1 < p 0 := by linarith
  have hexp_lt : exp (p 1) < exp (p 0) := exp_lt_exp.mpr hp1_lt
  have hZ : tiltNorm p p 1 = p 0 * exp (p 0) + p 1 * exp (p 1) := by
    simp [tiltNorm, Fin.sum_univ_two]
  have hZpos : 0 < p 0 * exp (p 0) + p 1 * exp (p 1) := by
    have := hpos 0; have := hpos 1; positivity
  have hlt : p 0 * (p 0 * exp (p 0) + p 1 * exp (p 1)) < p 0 * exp (p 0) := by
    have h1 : p 0 * exp (p 0) + p 1 * exp (p 1) < (p 0 + p 1) * exp (p 0) := by
      nlinarith [hpos 1]
    rw [hsum, one_mul] at h1
    nlinarith [hpos 0]
  change p 0 < tilt p p 1 0
  rw [tilt_eq, one_mul, hZ, lt_div_iff₀ hZpos]
  exact hlt

/-- **Separation direction 1**: `dampedCoupledModeOp` is `1/2`-contractive in `q`, preserves the
simplex, and has `uniformVec 2` as a globally attracting frozen-`p` norm
(`IsAttractingSelfConsistent`), yet `uniformVec 2` is strictly **repelling** under the coupled
loop `p ↦ T p p` (`¬ IsCoupledLocallyAttracting`). -/
theorem dampedCoupledModeOp_frozen_attracting_coupled_repelling :
    (∀ p, ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) (dampedCoupledModeOp p)) ∧
    IsSimplexGlobalAttractingNorm dampedCoupledModeOp (uniformVec 2) (uniformVec 2) ∧
    IsAttractingSelfConsistent dampedCoupledModeOp (uniformVec 2) ∧
    ¬ IsCoupledLocallyAttracting dampedCoupledModeOp (uniformVec 2) := by
  have hunif : IsProbabilityVector (uniformVec 2) := uniformVec_isProbabilityVector (by norm_num)
  have hfix : modeTilt 1 (uniformVec 2) (uniformVec 2) = uniformVec 2 :=
    ((isSelfConsistent_modeTilt_iff one_ne_zero hunif).mpr fun _ _ _ _ => rfl).2
  have hsimp : ∀ p, IsProbabilityVector p → PreservesSimplex (dampedCoupledModeOp p) := by
    intro p hp q hq
    have hmt : IsProbabilityVector (modeTilt 1 p p) := tilt_isProbabilityVector hp p 1
    refine ⟨fun i => add_nonneg (mul_nonneg (by norm_num) (hq.1 i))
        (mul_nonneg (by norm_num) (hmt.1 i)), ?_⟩
    simp only [dampedCoupledModeOp, dampedPull, sum_add_distrib, ← mul_sum, hq.2, hmt.2]
    ring
  have hglob : IsGlobalAttractingNorm dampedCoupledModeOp (uniformVec 2) (uniformVec 2) := by
    have h := dampedPull_isGlobalAttractingNorm (α := 1 / 2)
      (Φ := fun r => modeTilt 1 r r) (p := uniformVec 2) (by norm_num) (by norm_num)
      (by rw [hfix]; exact hunif)
    simpa [dampedCoupledModeOp, hfix] using h
  have hcont : ∀ p, ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) (dampedCoupledModeOp p) := by
    intro p
    refine ⟨by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1),
      LipschitzWith.of_dist_le_mul fun q₁ q₂ => ?_⟩
    change dist (dampedCoupledModeOp p q₁) (dampedCoupledModeOp p q₂) ≤ (1 / 2 : ℝ) * dist q₁ q₂
    rw [dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)]
    intro i
    rw [Real.dist_eq]
    have hsub : dampedCoupledModeOp p q₁ i - dampedCoupledModeOp p q₂ i =
        (1 / 2 : ℝ) * (q₁ i - q₂ i) := by
      unfold dampedCoupledModeOp dampedPull; ring
    rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hi : |q₁ i - q₂ i| ≤ dist q₁ q₂ := by
      simpa [Real.dist_eq] using dist_le_pi_dist q₁ q₂ i
    exact mul_le_mul_of_nonneg_left hi (by norm_num)
  refine ⟨hcont, ⟨hsimp _ hunif, hglob⟩, hglob.toFullSupport, ?_⟩
  rintro ⟨_, δ, hδ, hattr⟩
  let ε : ℝ := min (1 / 4) (δ / 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_lt_half : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let p₀ : Fin 2 → ℝ := ![1 / 2 + ε, 1 / 2 - ε]
  have hp₀ : IsProbabilityVector p₀ := by
    refine ⟨fun i => by fin_cases i <;> simp [p₀] <;> linarith, ?_⟩
    simp [Fin.sum_univ_two, p₀]; norm_num
  have hdist : dist p₀ (uniformVec 2) < δ := by
    have hle : dist p₀ (uniformVec 2) ≤ ε := by
      rw [dist_pi_le_iff hε0.le]
      intro i
      rw [Real.dist_eq]
      fin_cases i <;> simp [p₀, uniformVec] <;> norm_num [abs_of_pos hε0]
    exact lt_of_le_of_lt hle hε_lt_δ
  have hinv : ∀ n : ℕ,
      IsProbabilityVector ((coupledStep dampedCoupledModeOp)^[n] p₀) ∧
      (∀ i, 0 < (coupledStep dampedCoupledModeOp)^[n] p₀ i) ∧
      1 / 2 + ε ≤ (coupledStep dampedCoupledModeOp)^[n] p₀ 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨hp₀, fun i => by fin_cases i <;> simp [p₀] <;> linarith, by simp [p₀]⟩
    | succ k ih =>
      obtain ⟨hpk, hposk, hgek⟩ := ih
      set pk := (coupledStep dampedCoupledModeOp)^[k] p₀
      rw [Function.iterate_succ_apply']
      have hprob' : IsProbabilityVector (coupledStep dampedCoupledModeOp pk) :=
        hsimp pk hpk pk hpk
      have hmt_pos : ∀ i, 0 < modeTilt 1 pk pk i := fun i => by
        change 0 < tilt pk pk 1 i
        rw [tilt_eq]
        exact div_pos (mul_pos (hposk i) (exp_pos _)) (tiltNorm_pos hpk pk 1)
      have hpos' : ∀ i, 0 < coupledStep dampedCoupledModeOp pk i := fun i => by
        unfold coupledStep dampedCoupledModeOp dampedPull
        have := hposk i; have := hmt_pos i; linarith
      have hstep : pk 0 < modeTilt 1 pk pk 0 := modeTilt_one_step_gt hpk hposk (by linarith)
      have hge' : 1 / 2 + ε ≤ coupledStep dampedCoupledModeOp pk 0 := by
        unfold coupledStep dampedCoupledModeOp dampedPull
        linarith
      exact ⟨hprob', hpos', hge'⟩
  have hlim0 := tendsto_pi_nhds.mp (hattr p₀ hp₀ hdist) 0
  have hge := ge_of_tendsto hlim0 (Eventually.of_forall fun n => (hinv n).2.2)
  simp [uniformVec] at hge
  linarith

private theorem modeTilt_one_step_lt {p : Fin 2 → ℝ} (hp : IsProbabilityVector p)
    (hpos : ∀ i, 0 < p i) (hlt : p 0 < 1 / 2) :
    modeTilt 1 p p 0 < p 0 := by
  have hsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.2
  have hp0_lt : p 0 < p 1 := by linarith
  have hexp_lt : exp (p 0) < exp (p 1) := exp_lt_exp.mpr hp0_lt
  have hZ : tiltNorm p p 1 = p 0 * exp (p 0) + p 1 * exp (p 1) := by
    simp [tiltNorm, Fin.sum_univ_two]
  have hZpos : 0 < p 0 * exp (p 0) + p 1 * exp (p 1) := by
    have := hpos 0; have := hpos 1; positivity
  have hlt' : p 0 * exp (p 0) < p 0 * (p 0 * exp (p 0) + p 1 * exp (p 1)) := by
    have h1 : (p 0 + p 1) * exp (p 0) < p 0 * exp (p 0) + p 1 * exp (p 1) := by
      nlinarith [hpos 1]
    rw [hsum, one_mul] at h1
    nlinarith [hpos 0]
  change tilt p p 1 0 < p 0
  rw [tilt_eq, one_mul, hZ, div_lt_iff₀ hZpos]
  exact hlt'

private theorem dist_uniformVec_two_eq {p : Fin 2 → ℝ} (hp : IsProbabilityVector p) :
    dist p (uniformVec 2) = |p 0 - 1 / 2| := by
  have hsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.2
  apply le_antisymm
  · rw [dist_pi_le_iff (abs_nonneg _)]
    intro i
    rw [Real.dist_eq]
    fin_cases i
    · change |p 0 - uniformVec 2 0| ≤ |p 0 - 1 / 2|
      simp [uniformVec]
    · change |p 1 - uniformVec 2 1| ≤ |p 0 - 1 / 2|
      have : p 1 - uniformVec 2 1 = -(p 0 - 1 / 2) := by simp [uniformVec]; linarith
      rw [this, abs_neg]
  · simpa [Real.dist_eq, uniformVec] using dist_le_pi_dist p (uniformVec 2) 0

/-- **Global simplex preservation, continuity on `Δ(Fin 2) × ℝ²`, and strict 1-step repulsion** for
`dampedCoupledModeOp`: `dampedCoupledModeOp p` preserves the probability simplex for every
`p ∈ Δ(Fin 2)`, `Function.uncurry dampedCoupledModeOp` is jointly continuous on
`{p | IsProbabilityVector p} ×ˢ Set.univ`, and every full-support `p ≠ uniformVec 2` moves strictly
farther from `uniformVec 2` in one coupled step. -/
theorem dampedCoupledModeOp_simplex_continuous_and_repelling :
    (∀ p, IsProbabilityVector p → PreservesSimplex (dampedCoupledModeOp p)) ∧
    ContinuousOn (Function.uncurry dampedCoupledModeOp)
      ({p : Fin 2 → ℝ | IsProbabilityVector p} ×ˢ Set.univ) ∧
    ∀ p, IsProbabilityVector p → (∀ i, 0 < p i) → p ≠ uniformVec 2 →
      dist p (uniformVec 2) < dist (coupledStep dampedCoupledModeOp p) (uniformVec 2) := by
  have hsimp : ∀ p, IsProbabilityVector p → PreservesSimplex (dampedCoupledModeOp p) := by
    intro p hp q hq
    have hmt : IsProbabilityVector (modeTilt 1 p p) := tilt_isProbabilityVector hp p 1
    refine ⟨fun i => add_nonneg (mul_nonneg (by norm_num) (hq.1 i))
        (mul_nonneg (by norm_num) (hmt.1 i)), ?_⟩
    simp only [dampedCoupledModeOp, dampedPull, sum_add_distrib, ← mul_sum, hq.2, hmt.2]
    ring
  have hcont : ContinuousOn (Function.uncurry dampedCoupledModeOp)
      ({p : Fin 2 → ℝ | IsProbabilityVector p} ×ˢ Set.univ) := by
    rw [continuousOn_pi]
    intro i
    have h1 : Continuous fun pq : (Fin 2 → ℝ) × (Fin 2 → ℝ) => pq.2 i :=
      (continuous_apply i).comp continuous_snd
    have hnum : Continuous fun pq : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        pq.1 i * exp (1 * pq.1 i) := by
      have hp : Continuous fun pq : (Fin 2 → ℝ) × (Fin 2 → ℝ) => pq.1 i :=
        (continuous_apply i).comp continuous_fst
      fun_prop
    have hden : Continuous fun pq : (Fin 2 → ℝ) × (Fin 2 → ℝ) => tiltNorm pq.1 pq.1 1 := by
      have hp0 : Continuous fun pq : (Fin 2 → ℝ) × (Fin 2 → ℝ) => pq.1 0 :=
        (continuous_apply 0).comp continuous_fst
      have hp1 : Continuous fun pq : (Fin 2 → ℝ) × (Fin 2 → ℝ) => pq.1 1 :=
        (continuous_apply 1).comp continuous_fst
      have heq : (fun pq : (Fin 2 → ℝ) × (Fin 2 → ℝ) => tiltNorm pq.1 pq.1 1) =
          fun pq => pq.1 0 * exp (1 * pq.1 0) + pq.1 1 * exp (1 * pq.1 1) := by
        funext pq; simp [tiltNorm, Fin.sum_univ_two]
      rw [heq]
      fun_prop
    have hdiv : ContinuousOn
        (fun pq : (Fin 2 → ℝ) × (Fin 2 → ℝ) => pq.1 i * exp (1 * pq.1 i) / tiltNorm pq.1 pq.1 1)
        ({p : Fin 2 → ℝ | IsProbabilityVector p} ×ˢ Set.univ) :=
      hnum.continuousOn.div hden.continuousOn fun pq hpq =>
        (tiltNorm_pos hpq.1 pq.1 1).ne'
    have hcomb : ContinuousOn (fun pq : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        (1 - (1 / 2 : ℝ)) * pq.2 i +
          (1 / 2 : ℝ) * (pq.1 i * exp (1 * pq.1 i) / tiltNorm pq.1 pq.1 1))
        ({p : Fin 2 → ℝ | IsProbabilityVector p} ×ˢ Set.univ) :=
      (continuousOn_const.mul h1.continuousOn).add (continuousOn_const.mul hdiv)
    refine hcomb.congr fun pq _ => ?_
    change (1 - (1 / 2 : ℝ)) * pq.2 i + (1 / 2 : ℝ) * tilt pq.1 pq.1 1 i = _
    rw [tilt_eq]
  refine ⟨hsimp, hcont, ?_⟩
  intro p hp hpos hne
  have hstep_prob : IsProbabilityVector (coupledStep dampedCoupledModeOp p) := hsimp p hp p hp
  rw [dist_uniformVec_two_eq hp, dist_uniformVec_two_eq hstep_prob]
  have hsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.2
  have hne0 : p 0 ≠ 1 / 2 := by
    intro h0
    apply hne
    funext i
    fin_cases i <;> simp [uniformVec] <;> linarith
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · have hmt : modeTilt 1 p p 0 < p 0 := modeTilt_one_step_lt hp hpos hlt
    have hcs : coupledStep dampedCoupledModeOp p 0 < p 0 := by
      unfold coupledStep dampedCoupledModeOp dampedPull; linarith
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    linarith
  · have hmt : p 0 < modeTilt 1 p p 0 := modeTilt_one_step_gt hp hpos hgt
    have hcs : p 0 < coupledStep dampedCoupledModeOp p 0 := by
      unfold coupledStep dampedCoupledModeOp dampedPull; linarith
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith

end FrozenVsCoupledDir1

/-! ### Direction 2: Coupled globally attracting, frozen-`p` non-attracting -/

section FrozenVsCoupledDir2

/-- Continuous, simplex-preserving operator on `Fin 2`:
`T p q = (1 - |p 0 - 1/2|) swap(q) + |p 0 - 1/2| uniformVec 2`.
At `p = uniformVec 2`, the frozen map `q ↦ T p q` is the period-2 swap (non-attracting), yet the
coupled recursion `p_{n+1} = T p_n p_n` drives `|p_n 0 - 1/2|` to `0` from every probability
vector on `Fin 2`. -/
noncomputable def swapDampedOp (p q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => (1 - |p 0 - 1 / 2|) * q (1 - i) + |p 0 - 1 / 2| * uniformVec 2 i

private theorem abs_sub_half_le_half {p : Fin 2 → ℝ} (hp : IsProbabilityVector p) :
    |p 0 - 1 / 2| ≤ 1 / 2 := by
  have hsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.2
  have h0 : 0 ≤ p 0 := hp.1 0
  have h1 : p 0 ≤ 1 := by linarith [hp.1 1]
  rw [abs_le]
  constructor <;> linarith

/-- **Separation direction 2**: `swapDampedOp` is jointly continuous and simplex-preserving; at
`uniformVec 2` it **fails** frozen-`p` `IsAttractingSelfConsistent`, yet `uniformVec 2` is
**coupled globally attracting** (`IsCoupledGlobalAttracting`). -/
theorem swapDampedOp_coupled_attracting_frozen_nonattracting :
    Continuous (Function.uncurry swapDampedOp) ∧
    (∀ p, IsProbabilityVector p → PreservesSimplex (swapDampedOp p)) ∧
    ¬ IsAttractingSelfConsistent swapDampedOp (uniformVec 2) ∧
    IsCoupledGlobalAttracting swapDampedOp (uniformVec 2) := by
  have hunif : IsProbabilityVector (uniformVec 2) := uniformVec_isProbabilityVector (by norm_num)
  have hcont : Continuous (Function.uncurry swapDampedOp) := by
    refine continuous_pi fun i => ?_
    change Continuous fun pq : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      (1 - |pq.1 0 - 1 / 2|) * pq.2 (1 - i) + |pq.1 0 - 1 / 2| * uniformVec 2 i
    have h1 : Continuous fun pq : (Fin 2 → ℝ) × (Fin 2 → ℝ) => pq.1 0 :=
      (continuous_apply 0).comp continuous_fst
    have h2 : Continuous fun pq : (Fin 2 → ℝ) × (Fin 2 → ℝ) => pq.2 (1 - i) :=
      (continuous_apply (1 - i)).comp continuous_snd
    fun_prop
  have hsimp : ∀ p, IsProbabilityVector p → PreservesSimplex (swapDampedOp p) := by
    intro p hp q hq
    have hd_le : |p 0 - 1 / 2| ≤ 1 / 2 := abs_sub_half_le_half hp
    have hd_nonneg : 0 ≤ |p 0 - 1 / 2| := abs_nonneg _
    refine ⟨fun i => add_nonneg (mul_nonneg (by linarith) (hq.1 (1 - i)))
        (mul_nonneg hd_nonneg (hunif.1 i)), ?_⟩
    have hqsum : q 1 + q 0 = 1 := by
      have := hq.2; simp only [Fin.sum_univ_two] at this; linarith
    simp only [swapDampedOp, Fin.sum_univ_two, uniformVec]
    have h10 : (1 : Fin 2) - 0 = 1 := by decide
    have h11 : (1 : Fin 2) - 1 = 0 := by decide
    rw [h10, h11]
    norm_num
    nlinarith [hqsum]
  have hfix : swapDampedOp (uniformVec 2) (uniformVec 2) = uniformVec 2 := by
    funext i
    simp [swapDampedOp, uniformVec]
  have hnot_frozen : ¬ IsAttractingSelfConsistent swapDampedOp (uniformVec 2) := by
    intro hatt
    let q₀ : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    have hq₀ : IsProbabilityVector q₀ :=
      ⟨fun i => by fin_cases i <;> norm_num [q₀], by simp [Fin.sum_univ_two, q₀]; norm_num⟩
    have hpos₀ : ∀ i, 0 < q₀ i := fun i => by fin_cases i <;> norm_num [q₀]
    have hswap : ∀ q : Fin 2 → ℝ, swapDampedOp (uniformVec 2) q = ![q 1, q 0] := fun q => by
      funext i; fin_cases i <;> simp [swapDampedOp, uniformVec]
    have heven : ∀ k : ℕ, (swapDampedOp (uniformVec 2))^[2 * k] q₀ = q₀ := fun k => by
      induction k with
      | zero => rfl
      | succ m ih =>
        have hstep2 : (swapDampedOp (uniformVec 2))^[2] q₀ = q₀ := by
          simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hswap]
          funext i; fin_cases i <;> simp [q₀]
        rw [Nat.mul_succ, Function.iterate_add_apply, hstep2, ih]
    have hlim0 := tendsto_pi_nhds.mp (hatt.2.2 q₀ hq₀ hpos₀) 0
    have h2 : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩
    have hsub := hlim0.comp h2
    have hconst : (fun k : ℕ => (swapDampedOp (uniformVec 2))^[2 * k] q₀ 0) = fun _ => 3 / 4 := by
      funext k; rw [heven k]; simp [q₀]
    have hsub' : Tendsto (fun _ : ℕ => (3 / 4 : ℝ)) atTop (𝓝 (uniformVec 2 0)) := by
      simpa only [Function.comp_def, hconst] using hsub
    have heq : (3 / 4 : ℝ) = uniformVec 2 0 := tendsto_nhds_unique tendsto_const_nhds hsub'
    norm_num [uniformVec] at heq
  refine ⟨hcont, hsimp, hnot_frozen, ⟨hunif, hfix⟩, fun p₀ hp₀ => ?_⟩
  let seq : ℕ → Fin 2 → ℝ := fun n => (coupledStep swapDampedOp)^[n] p₀
  have hseq_prob : ∀ n, IsProbabilityVector (seq n) := fun n => by
    induction n with
    | zero => exact hp₀
    | succ k ih => rw [show seq (k + 1) = coupledStep swapDampedOp (seq k) by
        simp [seq, Function.iterate_succ_apply']]; exact hsimp _ ih _ ih
  let d : ℕ → ℝ := fun n => |seq n 0 - 1 / 2|
  have hd_step : ∀ n, d (n + 1) = d n * (1 - d n) := fun n => by
    have hsum : seq n 0 + seq n 1 = 1 := by simpa [Fin.sum_univ_two] using (hseq_prob n).2
    have hstep_n : seq (n + 1) = swapDampedOp (seq n) (seq n) :=
      Function.iterate_succ_apply' (coupledStep swapDampedOp) n p₀
    have h1 : seq (n + 1) 0 - 1 / 2 = -(1 - d n) * (seq n 0 - 1 / 2) := by
      rw [hstep_n]
      change (1 - d n) * seq n 1 + d n * (1 / 2 : ℝ) - 1 / 2 = -(1 - d n) * (seq n 0 - 1 / 2)
      have : seq n 1 = 1 - seq n 0 := by linarith
      rw [this]; ring
    have hd_le : d n ≤ 1 / 2 := abs_sub_half_le_half (hseq_prob n)
    change |seq (n + 1) 0 - 1 / 2| = d n * (1 - d n)
    rw [h1, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
    ring
  have hd_nonneg : ∀ n, 0 ≤ d n := fun _ => abs_nonneg _
  have hd_le_half : ∀ n, d n ≤ 1 / 2 := fun n => abs_sub_half_le_half (hseq_prob n)
  have hd_anti : Antitone d := antitone_nat_of_succ_le fun n => by
    rw [hd_step n]; nlinarith [hd_nonneg n]
  have hd_bdd : BddBelow (Set.range d) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hd_nonneg n⟩
  have hd_conv : Tendsto d atTop (𝓝 (⨅ n, d n)) := tendsto_atTop_ciInf hd_anti hd_bdd
  set L := ⨅ n, d n
  have hL_eq : L = L * (1 - L) := by
    have h1 : Tendsto (fun n => d (n + 1)) atTop (𝓝 L) :=
      hd_conv.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => d n * (1 - d n)) atTop (𝓝 (L * (1 - L))) :=
      hd_conv.mul (tendsto_const_nhds.sub hd_conv)
    exact tendsto_nhds_unique (h1.congr fun n => hd_step n) h2
  have hL0 : L = 0 := by
    have : L ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp this
  rw [hL0] at hd_conv
  rw [tendsto_pi_nhds]
  intro i
  rw [Metric.tendsto_atTop] at hd_conv ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hd_conv ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hdn : d n < ε := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nonneg n)] at this
  have hsum : seq n 0 + seq n 1 = 1 := by simpa [Fin.sum_univ_two] using (hseq_prob n).2
  rw [Real.dist_eq]
  fin_cases i
  · change |seq n 0 - uniformVec 2 0| < ε
    simpa [d, uniformVec] using hdn
  · change |seq n 1 - uniformVec 2 1| < ε
    have : seq n 1 - uniformVec 2 1 = -(seq n 0 - 1 / 2) := by
      simp [uniformVec]; linarith
    rw [this, abs_neg]
    exact hdn

/-- **Full coupled global asymptotic stability** for `swapDampedOp` at `uniformVec 2`:
`swapDampedOp` preserves the probability simplex globally, and `uniformVec 2` is both coupled
Lyapunov stable (distances to `uniformVec 2` are antitone along every orbit) and coupled globally
attracting, even though `uniformVec 2` fails frozen-`p` `IsAttractingSelfConsistent`. -/
theorem swapDampedOp_globallyAsymptoticallyStable :
    IsCoupledGloballyAsymptoticallyStable swapDampedOp (uniformVec 2) := by
  obtain ⟨_, hsimp, _, hglob⟩ := swapDampedOp_coupled_attracting_frozen_nonattracting
  refine ⟨hsimp, ⟨hglob.1, fun ε hε => ⟨ε, hε, fun p₀ hp₀ hdist n => ?_⟩⟩, hglob⟩
  let seq : ℕ → Fin 2 → ℝ := fun k => (coupledStep swapDampedOp)^[k] p₀
  have hseq_prob : ∀ k, IsProbabilityVector (seq k) := fun k => by
    induction k with
    | zero => exact hp₀
    | succ m ih =>
      rw [show seq (m + 1) = coupledStep swapDampedOp (seq m) by
        simp [seq, Function.iterate_succ_apply']]
      exact hsimp _ ih _ ih
  let d : ℕ → ℝ := fun k => |seq k 0 - 1 / 2|
  have hd_step : ∀ k, d (k + 1) = d k * (1 - d k) := fun k => by
    have hsum : seq k 0 + seq k 1 = 1 := by simpa [Fin.sum_univ_two] using (hseq_prob k).2
    have hstep_k : seq (k + 1) = swapDampedOp (seq k) (seq k) :=
      Function.iterate_succ_apply' (coupledStep swapDampedOp) k p₀
    have h1 : seq (k + 1) 0 - 1 / 2 = -(1 - d k) * (seq k 0 - 1 / 2) := by
      rw [hstep_k]
      change (1 - d k) * seq k 1 + d k * (1 / 2 : ℝ) - 1 / 2 = -(1 - d k) * (seq k 0 - 1 / 2)
      have : seq k 1 = 1 - seq k 0 := by linarith
      rw [this]; ring
    have hd_le : d k ≤ 1 / 2 := abs_sub_half_le_half (hseq_prob k)
    change |seq (k + 1) 0 - 1 / 2| = d k * (1 - d k)
    rw [h1, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
    ring
  have hd_anti : Antitone d := antitone_nat_of_succ_le fun k => by
    rw [hd_step k]; nlinarith [abs_nonneg (seq k 0 - 1 / 2)]
  have hle : d n ≤ d 0 := hd_anti (Nat.zero_le n)
  have hdist_n : dist (seq n) (uniformVec 2) = d n := dist_uniformVec_two_eq (hseq_prob n)
  have hdist_0 : dist p₀ (uniformVec 2) = d 0 := dist_uniformVec_two_eq hp₀
  change dist (seq n) (uniformVec 2) < ε
  linarith

end FrozenVsCoupledDir2

/-! ### `modeTilt (-β)` vs. `Coalitions.visibilityMap β` -/

section ModeTiltVisibility

/-- **Opposite frozen-`p` vs. coupled behavior of negative `modeTilt`**: for every `β < 0` on a
state space with `|Y| ≥ 2`, `modeTilt β` has an **empty** frozen-`p` attracting self-consistent
set. -/
theorem modeTilt_neg_no_attractingSelfConsistent {Y : Type*} [Fintype Y]
    (hcard : 2 ≤ Fintype.card Y) {β : ℝ} (hβ : β < 0) (p : Y → ℝ) :
    ¬ IsAttractingSelfConsistent (modeTilt β) p := by
  classical
  intro hatt
  have hp : IsProbabilityVector p := hatt.1
  have hconst : ∀ i j, p i ≠ 0 → p j ≠ 0 → p i = p j :=
    (isSelfConsistent_modeTilt_iff hβ.ne hp).mp hatt.toSelfConsistent
  have hexists : ∃ k, p k ≠ 0 := by
    by_contra h
    push Not at h
    have hsum : ∑ y, p y = 0 := sum_eq_zero fun y _ => h y
    linarith [hp.2]
  obtain ⟨k, hk⟩ := hexists
  by_cases hother : ∃ j, j ≠ k ∧ p j ≠ 0
  · obtain ⟨j, hjk, hj⟩ := hother
    have hpk_eq : p k = p j := hconst k j hk hj
    let w : Y → ℝ := fun y => if y = k then 2 else 1
    let W : ℝ := ∑ y, w y
    have hWpos : 0 < W :=
      sum_pos (fun y _ => by dsimp [w]; split_ifs <;> norm_num) ⟨k, mem_univ k⟩
    let q₀ : Y → ℝ := fun y => w y / W
    have hq₀ : IsProbabilityVector q₀ := by
      refine ⟨fun y => div_nonneg (by dsimp [w]; split_ifs <;> norm_num) hWpos.le, ?_⟩
      simp only [q₀, ← sum_div]
      exact div_self hWpos.ne'
    have hq₀pos : ∀ y, 0 < q₀ y := fun y =>
      div_pos (by dsimp [w]; split_ifs <;> norm_num) hWpos
    have hratio : ∀ n : ℕ, (modeTilt β p)^[n] q₀ k = 2 * (modeTilt β p)^[n] q₀ j := by
      intro n
      have hiter := iterate_tiltOp (Y := Y) id β p hq₀ n
      change (tiltOp id β p)^[n] q₀ k = 2 * (tiltOp id β p)^[n] q₀ j
      rw [hiter, tilt_eq, tilt_eq]
      dsimp only [id_eq]
      rw [hpk_eq]
      have hqk : q₀ k = 2 / W := by simp [q₀, w]
      have hqj : q₀ j = 1 / W := by simp [q₀, w, hjk]
      rw [hqk, hqj]
      ring
    have hlimk := tendsto_pi_nhds.mp (hatt.2.2 q₀ hq₀ hq₀pos) k
    have hlimj := (tendsto_pi_nhds.mp (hatt.2.2 q₀ hq₀ hq₀pos) j).const_mul (2 : ℝ)
    have hlimk' : Tendsto (fun n => 2 * (modeTilt β p)^[n] q₀ j) atTop (𝓝 (p k)) :=
      hlimk.congr fun n => hratio n
    have h2eq : p k = 2 * p j := tendsto_nhds_unique hlimk' hlimj
    have hpkpos : 0 < p k := lt_of_le_of_ne (hp.1 k) (Ne.symm hk)
    linarith
  · push Not at hother
    have hpk1 : p k = 1 := by
      have hsum := hp.2
      rw [sum_eq_single k (fun z _ hz => hother z hz) (fun h => absurd (mem_univ k) h)] at hsum
      exact hsum
    have hne_exists : ∃ j : Y, j ≠ k := by
      have : 1 < Fintype.card Y := by omega
      obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card this
      by_cases hak : a = k
      · exact ⟨b, fun h => hab (hak.trans h.symm)⟩
      · exact ⟨a, hak⟩
    obtain ⟨j, hjk⟩ := hne_exists
    have hpj0 : p j = 0 := hother j hjk
    have hcardR : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr (by omega)
    let u : Y → ℝ := fun _ => 1 / Fintype.card Y
    have hu : IsProbabilityVector u :=
      ⟨fun _ => div_nonneg zero_le_one hcardR.le, by simp [u, hcardR.ne']⟩
    have hupos : ∀ y, 0 < u y := fun _ => div_pos one_pos hcardR
    have hrel : ∀ n : ℕ, (modeTilt β p)^[n] u k = (modeTilt β p)^[n] u j * exp ((n : ℝ) * β) := by
      intro n
      have hiter := iterate_tiltOp (Y := Y) id β p hu n
      change (tiltOp id β p)^[n] u k = (tiltOp id β p)^[n] u j * exp ((n : ℝ) * β)
      rw [hiter, tilt_eq, tilt_eq]
      dsimp only [id_eq, u]
      rw [hpk1, hpj0, mul_one, mul_zero, exp_zero, mul_one]
      ring
    have hlimk := tendsto_pi_nhds.mp (hatt.2.2 u hu hupos) k
    have hlimj := tendsto_pi_nhds.mp (hatt.2.2 u hu hupos) j
    have hexp : Tendsto (fun n : ℕ => exp ((n : ℝ) * β)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun n : ℕ => (n : ℝ) * β) atTop atBot :=
        Tendsto.atTop_mul_const_of_neg hβ tendsto_natCast_atTop_atTop
      exact tendsto_exp_atBot.comp hneg
    have hprod : Tendsto (fun n : ℕ => (modeTilt β p)^[n] u j * exp ((n : ℝ) * β)) atTop
        (𝓝 (p j * 0)) := hlimj.mul hexp
    rw [mul_zero] at hprod
    have h10 : p k = 0 := tendsto_nhds_unique (hlimk.congr hrel) hprod
    linarith

/-- **Bridge to `Coalitions.visibilityMap`**: the coupled step of `modeTilt (-β)` is identically
`visibilityMap β`, whose derivative at `uniformVec k` is `(1 - β/k)` (`0 < β < 2k` linearly
attracting, even though `modeTilt (-β)` has an empty frozen-`p` attracting self-consistent set). -/
theorem visibilityMap_eq_modeTilt_coupledStep {k : ℕ} (β : ℝ) (p : Fin k → ℝ) :
    visibilityMap β p = coupledStep (modeTilt (-β)) p := by
  funext i
  simp [visibilityMap, coupledStep, modeTilt, tiltOp, tilt_eq, tiltNorm]

/-- `visibilityMap β` fixes `uniformVec k` and every point mass `dirac i`. -/
theorem visibilityMap_fixed_uniform_and_dirac {k : ℕ} (hk : 0 < k) (β : ℝ) (i : Fin k) :
    visibilityMap β (uniformVec k) = uniformVec k ∧
    visibilityMap β (dirac i) = dirac i := by
  refine ⟨visibilityMap_uniform_fixed hk β, ?_⟩
  rw [visibilityMap_eq_modeTilt_coupledStep]
  change modeTilt (-β) (dirac i) (dirac i) = dirac i
  by_cases hβ : β = 0
  · subst hβ; simp [modeTilt, tiltOp, tilt_zero, dirac_isProbabilityVector]
  · exact ((isSelfConsistent_modeTilt_iff (neg_ne_zero.mpr hβ) (dirac_isProbabilityVector i)).mpr
      fun a b ha hb => by
        have ha' : a = i := by by_contra h; exact ha (by simp [dirac, h])
        have hb' : b = i := by by_contra h; exact hb (by simp [dirac, h])
        rw [ha', hb']).2

end ModeTiltVisibility

/-! ### Concrete `LeanInterp` operator instances -/

section ConcreteBridges

/-- **Bridge 1 (`ObliqueRecord.readingMap`)**: viewing `readingMap A B hbij` as a constant-in-`p`
linear operator, `fixedSet_eq_range_of_idempotent` identifies its fixed set with its range. -/
theorem readingMap_fixedSet_eq_range {𝕜 V W : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W] {A : V →ₗ[𝕜] W} {B : Submodule 𝕜 V}
    (hbij : Function.Bijective (bandRecord A B)) (p : V) :
    {v : V | (fun (_ : V) q => readingMap A B hbij q) p v = v} =
      Set.range (readingMap A B hbij) :=
  fixedSet_eq_range_of_idempotent (T := fun _ q => readingMap A B hbij q) (p := p)
    fun q => LinearMap.congr_fun (readingMap_idem hbij) q

/-- Rewriting `readingMap_fixedSet_eq_range` via `range_readingMap`: the fixed set of
`readingMap A B hbij` is literally the band `(B : Set V)`. -/
theorem readingMap_fixedSet_eq_band {𝕜 V W : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W] {A : V →ₗ[𝕜] W} {B : Submodule 𝕜 V}
    (hbij : Function.Bijective (bandRecord A B)) (p : V) :
    {v : V | (fun (_ : V) q => readingMap A B hbij q) p v = v} = (B : Set V) := by
  rw [readingMap_fixedSet_eq_range hbij p]
  ext v
  change (∃ q, readingMap A B hbij q = v) ↔ v ∈ B
  rw [← LinearMap.mem_range, range_readingMap hbij]

/-- **Bridge 2 (`RLForLLM.gibbsPolicy`)**: `tiltOp r β p q` is definitionally (`rfl`)
`RLForLLM.gibbsPolicy q (r p) β⁻¹`. As a temperature correspondence `T = β⁻¹`, this is meaningful
for `β ≠ 0` (at `β = 0`, equality holds via Lean's `0⁻¹ = 0`, `x / 0 = 0` convention). -/
theorem tiltOp_eq_gibbsPolicy {Y : Type*} [Fintype Y] (r : (Y → ℝ) → Y → ℝ) (β : ℝ)
    (p q : Y → ℝ) : tiltOp r β p q = gibbsPolicy q (r p) β⁻¹ :=
  rfl

/-- **Bridge 3a (constant one-step readout of `readingLaw`)**: wrapping the fixed probability law
`readingLaw P R q` as the **constant** operator `fun _ _ => readingLaw P R q` (ignoring both `p`
and `q₀`) makes `readingLaw P R q` its trivial one-step globally attracting fixed point. For the
genuine state-dependent iteration `Q ↦ allowedLaw Q Ri` vs. `Q ↦ readingLaw Q R q`, see
`allowedLaw_idempotent` and `readingLaw_iter_not_idempotent` below. -/
theorem readingLaw_isSimplexGlobalAttractingNorm {ι Y : Type*} [Fintype ι] [Fintype Y]
    {P : Y → ℝ} {R : ι → Y → Prop} [∀ i y, Decidable (R i y)] {q : ι → ℝ}
    (hPpos : ∀ y, 0 < P y) (hq : IsProbabilityVector q)
    (hallow : ∀ i, ∃ y, ¬ R i y) (p : Y → ℝ) :
    IsSimplexGlobalAttractingNorm (fun _ _ => readingLaw P R q) p (readingLaw P R q) := by
  have hprob : IsProbabilityVector (readingLaw P R q) :=
    readingLaw_isProbabilityVector hPpos hq hallow
  refine ⟨fun _ _ => hprob, hprob, rfl, fun q₀ _ => ?_⟩
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn => ?_
  cases n with
  | zero => omega
  | succ k => rw [Function.iterate_succ_apply']

/-- **Bridge 3b (genuine single-reading projection)**: for a single reading `Ri`, conditioning a
distribution `Q` on `¬ Ri` (`Q ↦ allowedLaw Q Ri`) is genuinely **idempotent** whenever `Q` puts
positive mass on the allowed actions. -/
theorem allowedLaw_idempotent {Y : Type*} [Fintype Y] {Q : Y → ℝ} {Ri : Y → Prop}
    [DecidablePred Ri] (hden : 0 < ∑ z ∈ univ.filter (fun z => ¬ Ri z), Q z) :
    allowedLaw (allowedLaw Q Ri) Ri = allowedLaw Q Ri := by
  have hsum : ∑ z ∈ univ.filter (fun z => ¬ Ri z), allowedLaw Q Ri z = 1 := by
    have h1 := sum_allowedLaw (P := Q) (Ri := Ri) hden
    rw [← sum_filter_add_sum_filter_not univ Ri] at h1
    have hin : ∑ z ∈ univ.filter Ri, allowedLaw Q Ri z = 0 :=
      sum_eq_zero fun z hz => by simp [allowedLaw, (mem_filter.1 hz).2]
    linarith
  funext y
  change (if Ri y then 0 else
      allowedLaw Q Ri y / ∑ z ∈ univ.filter (fun z => ¬ Ri z), allowedLaw Q Ri z) =
    allowedLaw Q Ri y
  rw [hsum]
  split_ifs with hy
  · simp [allowedLaw, hy]
  · exact div_one _

/-- **Bridge 3c (iterated multi-reading `readingLaw` is NOT idempotent)**: on `Fin 3` with two
readings `R 0 = {2}`, `R 1 = {0}` and weights `q = (1/2, 1/2)` (empty prohibition core, cautious
complement `{1}`), starting from `P = (1/3, 1/3, 1/3)` gives step 1 `Q₁ = (1/4, 1/2, 1/4)` and
step 2 `Q₂ = (1/6, 2/3, 1/6) ≠ Q₁`, strictly concentrating mass on the cautious complement `{1}`.
-/
theorem readingLaw_iter_not_idempotent :
    let R : Fin 2 → Fin 3 → Prop := fun i y => if i = 0 then y = 2 else y = 0
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let P : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let Q₁ := readingLaw P R q
    let Q₂ := readingLaw Q₁ R q
    Q₁ = ![1 / 4, 1 / 2, 1 / 4] ∧ Q₂ = ![1 / 6, 2 / 3, 1 / 6] ∧ Q₂ ≠ Q₁ ∧ P 1 < Q₁ 1 ∧
      Q₁ 1 < Q₂ 1 := by
  intro R q P Q₁ Q₂
  have hQ₁ : Q₁ = ![1 / 4, 1 / 2, 1 / 4] := by
    funext y
    fin_cases y <;>
      simp only [Q₁, readingLaw, allowedLaw, R, q, P, Fin.sum_univ_two, Fin.sum_univ_three,
        Finset.sum_filter] <;>
      norm_num
  have hQ₂ : Q₂ = ![1 / 6, 2 / 3, 1 / 6] := by
    change readingLaw Q₁ R q = ![1 / 6, 2 / 3, 1 / 6]
    rw [hQ₁]
    funext y
    fin_cases y <;>
      simp only [readingLaw, allowedLaw, R, q, Fin.sum_univ_two, Fin.sum_univ_three,
        Finset.sum_filter] <;>
      norm_num
  refine ⟨hQ₁, hQ₂, ?_, ?_, ?_⟩
  · intro h
    rw [hQ₁, hQ₂] at h
    have h1 := congr_fun h 1
    norm_num at h1
  · rw [hQ₁]; norm_num [P]
  · rw [hQ₁, hQ₂]; norm_num

end ConcreteBridges

end LeanInterp.QueerSpectral
