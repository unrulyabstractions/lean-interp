import LeanInterp.BehaviorDynamics.RefitAbsorption
import LeanInterp.BehaviorDynamics.RefitMixing
import LeanInterp.Bridges.HomogenizationPopulationsXeno

/-!
# Can xeno-reproduction stop model collapse?

A model over `n` names is a probability vector; a name is one possible output. The model
retrains on `m` of its own samples each round, and `p̂` denotes the empirical frequencies of the
sample. Plain retraining collapses onto one name (`RetrainingFixation.lean`). A behavior
characterization `B` scores each name on `d` axes in `[0, 1]`. The default behavior of a model
is its average score, and the deviance of a name is the root mean square distance of its scores
from that average. Xeno-reproduction (Homogenization, Eq. A.8) tilts the refitted model toward
the names that stray from its own default behavior:

  `p'(i) ∝ p̂(i) exp(β ∂_{p̂}(i))`,

where `∂_{p̂}(i)` is the deviance of name `i` from the default behavior of `p̂` (`strayReward`).
We ask whether this keeps the model diverse. Xeno-reproduction cannot prevent eventual
collapse, although it can delay collapse greatly (see Numerics). The answer rests on one fact.
A tilt cannot create mass where there is none, so the point mass on a name is a fixed point. A round
that samples one name only therefore ends the run, and from every model such a round has
probability at least `n^{1-m}`. Mixing with the uniform distribution creates mass everywhere, and
it does keep the diversity at a positive level (`RefitMixing.lean`).

## Results

The first four items hold for every reward rule `R`, every strength `β`, every `m ≥ 1` and every
start `p` that is a probability vector.
* The tilt of `q` is collapsed exactly when `q` is (`tilt_isPointMass_iff`).
* One round collapses with probability exactly `∑ᵢ pᵢ^m`, as for plain retraining
  (`tiltRefit_collapse_one_round`). Whether a round collapses depends only on its sample. The
  tilt changes only the model that later rounds sample from.
* The run survives `k` rounds with probability at most `(1 - n^{1-m})^k`
  (`tiltRefit_notFixed_le`, and `xenoRefit_notFixed_le` for the stray reward). It collapses with
  probability `1` (`tendsto_tiltRefit_notFixed`), and the expected Gini-Simpson index tends to
  `0` (`tendsto_tiltRefit_giniSimpson`).
* Every partial sum of the survival probabilities is at most `n^{m-1}`, so informally the
  expected time to collapse is at most `n^{m-1}` rounds (`sum_tiltRefit_notFixed_le`).

Examples and contrasts:
* Under the one-hot characterization `twoNames`, the stray reward of a name is the share of the
  other name (`strayReward_twoNames`). At `β = 2 ln 3` the tilt sends `(1/4, 3/4)` to `(1/2, 1/2)`
  (`xenoRefit_recenter_example`).
* The bound `1 - n^{1-m}` on the one-round survival is attained: two names, two samples, the
  uniform start (`xenoRefit_survival_tight`).
* Both bounds are attained for every `k` by xeno-reproduction itself: two names, four samples,
  `β = 2 ln 3`, uniform start. The survival probability is `(7/8)^k` and the expected time is
  `8 = 2^{4-1}` (`xenoSharp_survival`, `tendsto_xenoSharp_expectedTime` in
  `XenoCollapseSharp.lean`).
* In contrast, mixing at a positive rate never produces a collapsed model
  (`mixUniform_not_isPointMass`), so the absorption theorem does not apply to it.

## Numerics

`scripts/xeno_collapse_numerics.py` computes the chain exactly on the count vectors of the
samples, from the uniform start, in floating point. It reports the expected time `E[T]` to
collapse, in rounds, and searches `β ∈ [1, 4]` for the strength `β*` that maximizes it.

| `n` | `m` | `E[T]`, `β = 0` | `β*` | `E[T]`, `β*` | `E[T]`, `β = 50` | bound `n^{m-1}` | ratio |
|---|---|---|---|---|---|---|---|
| 2 | 4 | 4.55 | 2.1972 | 8 | 2.40 | 8 | 1.0000 |
| 2 | 8 | 9.89 | 2.2864 | 123.225 | 2.37 | 128 | 0.9627 |
| 2 | 12 | 15.30 | 2.2415 | 1912.07 | 2.29 | 2048 | 0.9336 |
| 2 | 20 | 26.23 | 2.1686 | 485113 | 2.27 | 524288 | 0.9253 |
| 2 | 40 | 53.73 | 2.0900 | 5.13489e11 | 2.48 | 5.49756e11 | 0.9340 |
| 3 | 6 | 8.52 | 2.8159 | 34.561 | 2.51 | 243 | 0.1422 |
| 3 | 12 | 18.04 | 2.7475 | 1931.12 | 2.59 | 177147 | 0.0109 |

A moderate tilt delays collapse by orders of magnitude. On two names it comes within ten percent
of the bound `2^{m-1}`, near `β = 2`, where the tilt cancels a weak imbalance to first order
(`Bridges.hasDerivAt_logOddsShift`). At `m = 4` the best strength is `2 ln 3 ≈ 2.1972`, the
sharp case above. A strong tilt overshoots onto the minority name and collapses faster than plain
retraining.

## Conjectures and open questions

* The `m = 40` row comes from `scripts/xeno_collapse_delay.py`. That script's solver adds only
  nonnegative numbers. The earlier float64 solve gave `5.13452e11`, wrong in the fifth digit.
* On two names, `sup_β E[T] / 2^{m-1}` does not stay above a positive constant, numerically: it
  falls to `0.54` at `m = 1000` (`XenoTwoNamesStrict.lean`). No strength attains `2^{m-1}` once
  `m ≥ 5` (`xenoTwo_expectedTime_lt`).
* For `n ≥ 3` names every tilt has `E[T] ≤ 2^{m-1} + (n-2)(3/2)^m`
  (`sum_tiltRefit_notFixed_le_supportBudget` in `RefitSupport.lean`), so the best delay grows at
  most like `2^m`, far below `n^{m-1}`. A matching lower bound for `n ≥ 3` is open.
* We have not studied the diversity of the run conditional on survival.
-/

namespace LeanInterp.BehaviorDynamics

open Finset Real Filter Topology LeanInterp LeanInterp.Homogenization LeanInterp.Bridges

variable {n m d : ℕ}

/-! ### The stray reward of a vector model -/

/-- **The default behavior of a model given as a vector** `q` over the names `Fin n`:
`⟨B⟩ = ∑ⱼ qⱼ B(j)` (Eq. 6 of the Homogenization paper). -/
noncomputable def vecDefault (B : BehaviorCharacterization (Fin n) d) (q : Fin n → ℝ) :
    Fin d → ℝ :=
  fun a => ∑ j, q j * B.score j a

/-- **The stray reward** `r(i) = ∂_q(i)` (Eq. A.7): the deviance of name `i` from the default
behavior of the model `q` itself. -/
noncomputable def strayReward (B : BehaviorCharacterization (Fin n) d) (q : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  deviance B (vecDefault B q) i

/-- On a probability vector the stray reward is the paper's local deviance of the model. -/
theorem strayReward_eq_localDeviance (B : BehaviorCharacterization (Fin n) d) {q : Fin n → ℝ}
    (hq : IsProbabilityVector q) : strayReward B q = localDeviance hq.toPMF B := by
  have hdef : vecDefault B q = defaultBehavior hq.toPMF B := funext fun a => by
    simp [vecDefault, defaultBehavior, expectation_eq_sum, IsProbabilityVector.toPMF_toReal]
  funext i
  rw [strayReward, localDeviance, hdef]

/-- **On two names the stray reward of a name is the share of the other name**: `1 - qᵢ`. -/
theorem strayReward_twoNames {q : Fin 2 → ℝ} (hq : IsProbabilityVector q) (i : Fin 2) :
    strayReward twoNames q i = 1 - q i := by
  have hsum : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.2
  rw [strayReward_eq_localDeviance twoNames hq]
  fin_cases i
  · simp only [Fin.zero_eta, localDeviance_twoNames_zero, IsProbabilityVector.toPMF_toReal]
    linarith
  · simp only [Fin.mk_one, localDeviance_twoNames_one, IsProbabilityVector.toPMF_toReal]
    linarith

/-! ### Refitting by a tilt -/

/-- **Refit by a tilt**: tilt the refitted model `q` by the reward `R q` at strength `β`. The
reward may depend on the model in any way. -/
noncomputable def tiltRefit (R : (Fin n → ℝ) → Fin n → ℝ) (β : ℝ) (q : Fin n → ℝ) :
    Fin n → ℝ :=
  tilt q (R q) β

/-- **The xeno refit** (Eqs. A.7 and A.8): tilt the refitted model by the stray reward from its
own default behavior. -/
noncomputable def xenoRefit (B : BehaviorCharacterization (Fin n) d) (β : ℝ) :
    (Fin n → ℝ) → Fin n → ℝ :=
  tiltRefit (strayReward B) β

/-- **The tilt of `q` is collapsed exactly when `q` is.** A tilt preserves the support: a
name with no mass gets no mass, and a name with mass keeps some. -/
theorem tilt_isPointMass_iff {q : Fin n → ℝ} (hq : IsProbabilityVector q) (r : Fin n → ℝ)
    (t : ℝ) : IsPointMass (tilt q r t) ↔ IsPointMass q := by
  have ht := tilt_isProbabilityVector hq r t
  constructor
  · rintro ⟨i, hi⟩
    have hzero : ∀ j, j ≠ i → q j = 0 := fun j hj => by
      by_contra hne
      have := tilt_pos hq r t (lt_of_le_of_ne (hq.1 j) (Ne.symm hne))
      rw [eq_zero_of_share_eq_one ht hi hj] at this
      exact lt_irrefl 0 this
    refine ⟨i, ?_⟩
    rw [← hq.2, sum_eq_single i (fun j _ hj => hzero j hj) (fun h => absurd (mem_univ i) h)]
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [← ht.2, sum_eq_single i (fun j _ hj => tilt_eq_zero_of_eq_zero
      (eq_zero_of_share_eq_one hq hi hj)) (fun h => absurd (mem_univ i) h)]

/-- The tilt refit sends probability vectors to probability vectors. -/
theorem tiltRefit_isProbabilityVector (R : (Fin n → ℝ) → Fin n → ℝ) (β : ℝ) {q : Fin n → ℝ}
    (hq : IsProbabilityVector q) : IsProbabilityVector (tiltRefit R β q) :=
  tilt_isProbabilityVector hq (R q) β

/-! ### The tilt cannot stop collapse -/

/-- **One round of the tilt refit collapses with probability exactly `∑ᵢ pᵢ^m`**, the same as
plain retraining, for every reward rule and every strength. -/
theorem tiltRefit_collapse_one_round (hm : 0 < m) (R : (Fin n → ℝ) → Fin n → ℝ) (β : ℝ)
    {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    refitStep (tiltRefit R β) m notFixed p = 1 - ∑ i, p i ^ m :=
  refitStep_notFixed_eq hm (fun q hq => tilt_isPointMass_iff hq (R q) β) hp

/-- **The tilt cannot stop collapse.** For every reward rule `R` and every strength `β`, the
run survives `k` rounds with probability at most `(1 - n^{1-m})^k`. -/
theorem tiltRefit_notFixed_le (hm : 0 < m) (R : (Fin n → ℝ) → Fin n → ℝ) (β : ℝ) (k : ℕ)
    {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    refitExpect (tiltRefit R β) m k notFixed p ≤ (1 - 1 / (n : ℝ) ^ (m - 1)) ^ k :=
  (refit_notFixed_le hm (fun _ hq => tiltRefit_isProbabilityVector R β hq)
    (fun q hq => (tilt_isPointMass_iff hq (R q) β).2) k hp).trans
    (mul_le_of_le_one_right (pow_nonneg (survivalRate_mem hp m).1 k) (notFixed_mem_Icc p).2)

/-- **The run collapses with probability `1`** under the tilt refit. -/
theorem tendsto_tiltRefit_notFixed (hm : 0 < m) (R : (Fin n → ℝ) → Fin n → ℝ) (β : ℝ)
    {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    Tendsto (fun k => refitExpect (tiltRefit R β) m k notFixed p) atTop (𝓝 0) :=
  tendsto_refit_notFixed hm (fun _ hq => tiltRefit_isProbabilityVector R β hq)
    (fun q hq => (tilt_isPointMass_iff hq (R q) β).2) hp

/-- **The expected diversity tends to `0`** under the tilt refit. -/
theorem tendsto_tiltRefit_giniSimpson (hm : 0 < m) (R : (Fin n → ℝ) → Fin n → ℝ) (β : ℝ)
    {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    Tendsto (fun k => refitExpect (tiltRefit R β) m k giniSimpson p) atTop (𝓝 0) := by
  have hF := fun q (hq : IsProbabilityVector q) => tiltRefit_isProbabilityVector R β hq
  have hfix := fun q (hq : IsProbabilityVector q) => (tilt_isPointMass_iff hq (R q) β).2
  obtain ⟨hr0, hr1⟩ := survivalRate_mem hp m
  refine squeeze_zero (fun k => refitExpect_nonneg hF hm k
    (fun q hq => giniSimpson_nonneg hq) p hp)
    (fun k => refit_giniSimpson_le hm hF hfix k hp) ?_
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1

/-- **Every partial sum of the survival probabilities under the tilt refit is at most
`n^{m-1}`.** Informally, the expected time to collapse is at most `n^{m-1}` rounds. -/
theorem sum_tiltRefit_notFixed_le (hm : 0 < m) (R : (Fin n → ℝ) → Fin n → ℝ) (β : ℝ)
    (K : ℕ) {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    ∑ k ∈ range K, refitExpect (tiltRefit R β) m k notFixed p ≤ (n : ℝ) ^ (m - 1) :=
  sum_refit_notFixed_le hm (fun _ hq => tiltRefit_isProbabilityVector R β hq)
    (fun q hq => (tilt_isPointMass_iff hq (R q) β).2) K hp

/-- **Xeno-reproduction cannot stop collapse** (Eqs. A.7 and A.8 iterated with retraining). For
every behavior characterization `B` and every strength `β`, the xeno refit survives `k` rounds
with probability at most `(1 - n^{1-m})^k`. -/
theorem xenoRefit_notFixed_le (hm : 0 < m) (B : BehaviorCharacterization (Fin n) d) (β : ℝ)
    (k : ℕ) {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    refitExpect (xenoRefit B β) m k notFixed p ≤ (1 - 1 / (n : ℝ) ^ (m - 1)) ^ k :=
  tiltRefit_notFixed_le hm (strayReward B) β k hp

/-! ### Mixing escapes the theorem -/

/-- **Mixing at a positive rate never produces a collapsed model**, on at least two names.
Every share of the mixed model is below `1`. So the point masses are not absorbing, and
`refit_notFixed_le` does not apply. -/
theorem mixUniform_not_isPointMass (hn : 2 ≤ n) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    {q : Fin n → ℝ} (hq : IsProbabilityVector q) : ¬ IsPointMass (mixUniform u q) := by
  rintro ⟨i, hi⟩
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : q i ≤ 1 := by
    rw [← hq.2]; exact single_le_sum (fun j _ => hq.1 j) (mem_univ i)
  have hun : u / n < u := div_lt_self hu0 (by linarith)
  have : mixUniform u q i < 1 := by
    simp only [mixUniform]
    nlinarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.2 hu1)]
  linarith

/-! ### Examples -/

/-- The model `(1/4, 3/4)` on two names. -/
noncomputable def quarterModel : Fin 2 → ℝ := ![1 / 4, 3 / 4]

/-- The model `(1/4, 3/4)` is a probability vector. -/
theorem quarterModel_isProbabilityVector : IsProbabilityVector quarterModel :=
  ⟨fun i => by fin_cases i <;> norm_num [quarterModel], by
    norm_num [quarterModel, Fin.sum_univ_two]⟩

/-- **The xeno tilt recenters an imbalance.** At strength `β = 2 ln 3` the xeno refit sends
`(1/4, 3/4)` to `(1/2, 1/2)`. The stray rewards are `3/4` and `1/4`, and `e^{β/2} = 3` cancels the
odds `1 : 3`. The tilt changes the model. -/
theorem xenoRefit_recenter_example :
    xenoRefit twoNames (2 * log 3) quarterModel = ![1 / 2, 1 / 2] := by
  have hq0 : quarterModel 0 = 1 / 4 := rfl
  have hq1 : quarterModel 1 = 3 / 4 := rfl
  have hr0 : strayReward twoNames quarterModel 0 = 3 / 4 := by
    rw [strayReward_twoNames quarterModel_isProbabilityVector, hq0]; norm_num
  have hr1 : strayReward twoNames quarterModel 1 = 1 / 4 := by
    rw [strayReward_twoNames quarterModel_isProbabilityVector, hq1]; norm_num
  have he : exp (2 * log 3 * (3 / 4)) = 3 * exp (2 * log 3 * (1 / 4)) := by
    rw [show 2 * log 3 * (3 / 4) = log 3 + 2 * log 3 * (1 / 4) by ring, exp_add,
      exp_log (by norm_num)]
  have hE := exp_pos (2 * log 3 * (1 / 4))
  have hZ : tiltNorm quarterModel (strayReward twoNames quarterModel) (2 * log 3) =
      3 / 2 * exp (2 * log 3 * (1 / 4)) := by
    rw [tiltNorm, Fin.sum_univ_two, hr0, hr1, hq0, hq1, he]
    ring
  funext i
  rw [xenoRefit, tiltRefit, tilt_eq, hZ]
  fin_cases i
  · simp only [Fin.zero_eta, hr0, hq0, Matrix.cons_val_zero]
    rw [he]
    field_simp
    ring
  · simp only [Fin.mk_one, hr1, hq1, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
    ring

/-- **One round of xeno from `(1/4, 3/4)` with two samples survives with probability `3/8`.**
This is a sanity check that the hypotheses of `tiltRefit_collapse_one_round` hold in a
nondegenerate case: the survival probability is strictly between `0` and `1`. -/
theorem xenoRefit_collapse_example (β : ℝ) :
    refitStep (xenoRefit twoNames β) 2 notFixed quarterModel = 3 / 8 := by
  rw [xenoRefit, tiltRefit_collapse_one_round (by norm_num) _ _ quarterModel_isProbabilityVector]
  norm_num [quarterModel, Fin.sum_univ_two]

/-- **The one-round bound is attained.** From the uniform model on two names with two samples,
the xeno refit survives one round with probability exactly `1/2 = 1 - 2^{1-2}`, at every
strength. So `tiltRefit_notFixed_le` cannot be improved at `k = 1`. -/
theorem xenoRefit_survival_tight (β : ℝ) :
    refitStep (xenoRefit twoNames β) 2 notFixed ![1 / 2, 1 / 2] =
      1 - 1 / ((2 : ℕ) : ℝ) ^ (2 - 1) := by
  have hp : IsProbabilityVector (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  rw [xenoRefit, tiltRefit_collapse_one_round (by norm_num) _ _ hp]
  norm_num [Fin.sum_univ_two]

/-- **Sanity check for `mixUniform_not_isPointMass`**: its hypotheses hold for two names, rate
`1/2` and the collapsed model `(1, 0)`. -/
theorem mixUniform_not_isPointMass_example :
    ¬ IsPointMass (mixUniform (n := 2) (1 / 2) ![1, 0]) :=
  mixUniform_not_isPointMass le_rfl (by norm_num) (by norm_num)
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩

end LeanInterp.BehaviorDynamics
