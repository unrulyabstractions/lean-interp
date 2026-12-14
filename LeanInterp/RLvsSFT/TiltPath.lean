import LeanInterp.RLvsSFT.Support
import LeanInterp.Homogenization.AxisPartitionRank
import LeanInterp.Homogenization.AxisEffectiveExamples
import LeanInterp.Bridges.HomogenizationXenoConnection

/-!
# Along the tilt path: what a finite tilt keeps and what it can raise

The KL-regularized RL optimum at KL weight `β` is the tilt of the base model at strength `1 / β`.
This file records three facts about the whole path of tilts.

* **Return to the base.** As `β → ∞` the RL optimum tends to the base model
  (`tendsto_gibbsPolicy_atTop`).
* **Support preservation implies rank preservation.** A finite tilt has the support of the base,
  and the covariance rank of a behavior characterization depends only on the support, so the rank
  is unchanged (`covarianceRank_tiltPMF`). Rank is a support invariant and is discontinuous, so it
  does not count behavior axes in any graded sense. The contrast is between regularized and
  unregularized objectives: a data law that is a point mass has rank `0` where the uniform base
  has rank `2` (`sft_changes_covarianceRank`), while unregularized RL also drops rank and SFT on
  full-support data keeps it.
* **Entropy can rise.** Tilting `(9/10, 1/10)` toward the second output with a binary reward and
  strength `ln 9` gives `(1/2, 1/2)`, whose entropy `ln 2` exceeds that of the base
  (`tilt_raises_entropy`). This refutes Theorem 2.8(a) of arXiv 2507.14843v1 (Wu et al., *The
  Invisible Leash*), which states that every RLVR update satisfies `H[π_θ] ≤ H[q]`. Its proof
  assumes the exponential tilt `π_θ ∝ q exp(βR)` with a binary reward `R`, and our example meets
  that assumption. The theorem no longer appears in version 5 of the paper.

## Main declarations

* `tendsto_gibbsPolicy_atTop`.
* `tilt_eq_zero_iff`, `support_tiltPMF`, `covarianceRank_tiltPMF`, `sft_changes_covarianceRank`.
* `skewedTenth`, `tilt_skewedTenth`, `tilt_raises_entropy`.
-/

namespace LeanInterp.RLvsSFT

open Finset Real Filter Topology LeanInterp LeanInterp.RLForLLM LeanInterp.Bridges
  LeanInterp.Homogenization

variable {Y : Type*} [Fintype Y]

/-! ### Return to the base -/

/-- **As the KL weight grows, the RL optimum returns to the base model.** For every output `y`,
`π*_β(y) → π₀(y)` as `β → ∞`. -/
theorem tendsto_gibbsPolicy_atTop {ref : Y → ℝ} (href : IsProbabilityVector ref) (r : Y → ℝ)
    (y : Y) : Tendsto (fun β : ℝ => gibbsPolicy ref r β y) atTop (𝓝 (ref y)) := by
  have hexp : ∀ z, Tendsto (fun β : ℝ => exp (r z / β)) atTop (𝓝 1) := fun z => by
    have h := (continuous_exp.tendsto 0).comp ((tendsto_const_nhds (x := r z)).div_atTop tendsto_id)
    simpa only [Function.comp_def, id, exp_zero] using h
  have hnum := (hexp y).const_mul (ref y)
  have hden : Tendsto (fun β : ℝ => partitionFunction ref r β) atTop (𝓝 1) := by
    have h := tendsto_finsetSum univ fun z _ => (hexp z).const_mul (ref z)
    simp only [mul_one, href.2] at h
    exact h
  rw [mul_one] at hnum
  have h := hnum.div hden one_ne_zero
  rw [div_one] at h
  exact h.congr fun β => rfl

/-! ### Support and covariance rank -/

/-- A tilt vanishes exactly where the base does. -/
theorem tilt_eq_zero_iff {P : Y → ℝ} (hP : IsProbabilityVector P) (r : Y → ℝ) (t : ℝ) (y : Y) :
    tilt P r t y = 0 ↔ P y = 0 := by
  rw [tilt]
  exact gibbsPolicy_eq_zero_iff hP r t⁻¹ y

/-- **A finite tilt keeps the support of the base model.** -/
theorem support_tiltPMF (P : PMF Y) (r : Y → ℝ) (t : ℝ) :
    (tiltPMF P r t).support = P.support := by
  have key : ∀ x : ENNReal, x ≠ ⊤ → (x = 0 ↔ x.toReal = 0) := fun x hx => by
    rw [ENNReal.toReal_eq_zero_iff]
    simp [hx]
  ext y
  simp only [PMF.mem_support_iff, ne_eq]
  rw [key _ (PMF.apply_ne_top _ y), key _ (P.apply_ne_top y), tiltPMF_toReal,
    tilt_eq_zero_iff (isProbabilityVector_pmf P)]

/-- **A finite tilt keeps the covariance rank.** For every behavior characterization `B`, the
covariance rank under any tilt of `P` equals the covariance rank under `P`. This is support
preservation restated: the rank is the number of axes minus the dimension of the affine relations
on the support (`covarianceRank_add_finrank_affineRelations`), and the tilt keeps the support. -/
theorem covarianceRank_tiltPMF {n : ℕ} (P : PMF Y) (r : Y → ℝ) (t : ℝ)
    (B : BehaviorCharacterization Y n) : covarianceRank (tiltPMF P r t) B = covarianceRank P B := by
  have h1 := covarianceRank_add_finrank_affineRelations (tiltPMF P r t) B
  have h2 := covarianceRank_add_finrank_affineRelations P B
  rw [support_tiltPMF] at h1
  omega

/-- **A point-mass data law changes the covariance rank.** Under the uniform base on three
outputs, and under every tilt of it, the two one-hot axes have covariance rank `2`. SFT on data
that always show output `0` reaches the point mass, where the rank is `0`. -/
theorem sft_changes_covarianceRank :
    (∀ t, covarianceRank (tiltPMF (uniformResponses (Fin 3)) towardFirst t) oneHotPair = 2) ∧
    covarianceRank (PMF.pure (0 : Fin 3)) oneHotPair = 0 := by
  refine ⟨tiltExample_covarianceRank, ?_⟩
  rw [covarianceRank, covarianceMatrix_pure, Matrix.rank_zero]

/-! ### Entropy can rise -/

/-- The base law `(9/10, 1/10)`. -/
noncomputable def skewedTenth : Fin 2 → ℝ := ![9 / 10, 1 / 10]

/-- `skewedTenth` is a probability vector. -/
theorem skewedTenth_isProbabilityVector : IsProbabilityVector skewedTenth :=
  ⟨fun y => by fin_cases y <;> norm_num [skewedTenth], by
    simp only [skewedTenth, Fin.sum_univ_two]; norm_num⟩

/-- The binary reward that marks the second output as correct. -/
noncomputable def secondCorrect : Fin 2 → ℝ := ![0, 1]

/-- **Tilting `(9/10, 1/10)` by the binary reward `(0, 1)` at strength `ln 9` gives
`(1/2, 1/2)`.** The weights are `9/10 · 1` and `1/10 · 9`. -/
theorem tilt_skewedTenth : tilt skewedTenth secondCorrect (log 9) = ![1 / 2, 1 / 2] := by
  have h9 : exp (log 9) = 9 := exp_log (by norm_num)
  funext y
  fin_cases y <;>
    simp [tilt_eq, tiltNorm, skewedTenth, secondCorrect, Fin.sum_univ_two, h9] <;> norm_num

/-- **Counterexample: an RL tilt with a binary reward can raise entropy.** The tilt of
`(9/10, 1/10)` at strength `ln 9` has entropy `ln 2`, strictly more than the entropy of the base. -/
theorem tilt_raises_entropy :
    shannonEntropy skewedTenth < shannonEntropy (tilt skewedTenth secondCorrect (log 9)) := by
  have hbase : shannonEntropy skewedTenth = binEntropy (9 / 10) := by
    rw [← shannonEntropy_two_eq_binEntropy]
    congr 1
    funext y
    fin_cases y <;> norm_num [skewedTenth]
  have htilt : shannonEntropy (tilt skewedTenth secondCorrect (log 9)) = log 2 := by
    rw [tilt_skewedTenth, show (![1 / 2, 1 / 2] : Fin 2 → ℝ) = ![2⁻¹, 1 - 2⁻¹] by
      funext y; fin_cases y <;> norm_num, shannonEntropy_two_eq_binEntropy, binEntropy_two_inv]
  rw [hbase, htilt, binEntropy_lt_log_two]
  norm_num

end LeanInterp.RLvsSFT
