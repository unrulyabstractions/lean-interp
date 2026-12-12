import LeanInterp.ModelCollapse.Discrete
import LeanInterp.BehaviorDynamics.RefitSupport
import LeanInterp.RLvsSFT.PassAtK
import LeanInterp.RLvsSFT.SFT

/-!
# Bridge: model collapse and the support limits of RL

`RLvsSFT` shows that KL-regularized RL never leaves the support of its base model, so it never
raises pass@k above the base coverage, and it keeps that coverage exactly
(`RLvsSFT.rl_passAtK_le_coverage`, `RLvsSFT.coverage_gibbsPolicy`). A **law** is a probability
distribution on a finite set. The **coverage** of a law on a set `C` of correct outputs is `1` if
the law gives some output of `C` positive probability, and `0` otherwise. **pass@k** is the chance
that one of `k` independent draws lands in `C`. We write `q ≪ p` (`AbsCont q p`) when `q` puts
no mass where `p` puts none.

`ModelCollapse` formalizes Shumailov et al., *The Curse of Recursion* (arXiv 2305.17493),
Section 4.1. A model on `n` states draws `M` samples from itself and refits to their empirical
frequencies, generation after generation. Lean writes `m` for `M`. **SFT**, supervised
fine-tuning, minimizes the cross-entropy to a data law.

The two models of training differ in kind. The RL optimum is a deterministic function of the base.
A collapse generation is random: it is exact SFT on a random sample of the model's own outputs
(`refit_isUniqueMinimizer`). The chain's mean law never moves (`BehaviorDynamics.retrain_mean`).
We therefore compare expected values over the random chain with the RL optimum.

* `sampledMessage_absCont`: a refit puts no mass outside the support of the model that produced
  the sample. Like RL, collapse cannot discover a new output.
* `refitExpect_le_coverage`: take a refit map that sends laws to laws inside their own support,
  and an observable bounded by the coverage. After any number of generations its expected value
  is at most the starting coverage. `retrain_passAtK_le_coverage` applies this to plain collapse.
  `tiltRefit_passAtK_le_coverage` applies it to collapse followed by an RL tilt, sampled
  xenoreproduction. So RL's bound on pass@k holds in expectation for SFT on self-generated
  samples.
* `tendsto_retrain_coverage`: for `M ≥ 2`, the expected coverage of an output tends to its
  starting probability. Collapse loses coverage that RL keeps.
* `collapse_loses_coverage_rl_keeps`: let `M ≥ 2`. On the fair model `(1/2, 1/2)`, every RL
  optimum covers output `0`. After one generation of `M` draws the expected coverage is
  `1 − 2^{−M}`, and in the limit it is `1/2`. The mean share of output `0` stays `1/2`.
-/

namespace LeanInterp.Bridges.RLvsSFTModelCollapse

open Finset Filter Topology LeanInterp LeanInterp.RLForLLM LeanInterp.RLvsSFT
  LeanInterp.BehaviorDynamics LeanInterp.Homogenization LeanInterp.KLChain

variable {n m : ℕ}

/-! ### One generation is SFT on the model's own samples -/

/-- **A collapse generation is exact SFT on its own sample.** The refit `p̂_z`, the empirical
frequencies of the sample `z`, is the unique minimizer of the cross-entropy `CE(p̂_z, π)` over
the laws `π` that cover the sample (`RLvsSFT.sft_isUniqueMinimizer` with data law `p̂_z`). -/
theorem refit_isUniqueMinimizer (hm : 0 < m) (z : Fin m → Fin n) (π : Fin n → ℝ)
    (hπ : IsProbabilityVector π) (hcover : AbsCont (sampledMessage z) π) :
    crossEntropy (sampledMessage z) (sampledMessage z) ≤ crossEntropy (sampledMessage z) π ∧
      (crossEntropy (sampledMessage z) π = crossEntropy (sampledMessage z) (sampledMessage z) ↔
        π = sampledMessage z) :=
  (sft_isUniqueMinimizer (sampledMessage_isProbabilityVector hm z)).2 π hπ hcover

/-- **A refit stays inside the support of its model.** A sample of positive probability under
`p` only names states that `p` produces, so its empirical frequencies are absolutely continuous
with respect to `p`. -/
theorem sampledMessage_absCont {p : Fin n → ℝ} {z : Fin m → Fin n} (hz : sampleWeight p z ≠ 0) :
    AbsCont (sampledMessage z) p := fun i hi => by
  by_contra hne
  have hmem := support_sampledMessage_subset hz (mem_filter.2 ⟨mem_univ i, hne⟩)
  exact (mem_filter.1 hmem).2 hi

/-! ### Coverage under refitting -/

section Coverage

variable {Y : Type*} [Fintype Y]

omit [Fintype Y] in
/-- **A law inside the support of another covers at most as much.** If `q ≪ p`, the coverage of
`q` on any set `C` is at most that of `p`. -/
theorem coverage_le_of_absCont {p q : Y → ℝ} (h : AbsCont q p) (C : Finset Y) :
    coverage q C ≤ coverage p C := by
  unfold coverage
  by_cases hq : ∃ y ∈ C, q y ≠ 0
  · obtain ⟨y, hy, hne⟩ := hq
    have hp : ∃ y ∈ C, p y ≠ 0 := ⟨y, hy, fun h0 => hne (h y h0)⟩
    simp only [hp, ↓reduceIte]
    split_ifs <;> norm_num
  · simp only [hq, ↓reduceIte]
    split_ifs <;> norm_num

/-- pass@k never exceeds the coverage of the law itself. -/
theorem passAtK_le_coverage {q : Y → ℝ} (hq : IsProbabilityVector q) (C : Finset Y) (k : ℕ) :
    passAtK q C k ≤ coverage q C :=
  passAtK_le_coverage_of_absCont hq (AbsCont.refl q) C k

end Coverage

/-- **Refitting keeps every coverage-bounded observable below the starting coverage.** Let
`M ≥ 1`, and let the refit map `F` send each law `q` to a law `F q ≪ q`. Let the observable `f`
be at most the coverage of `C` on every law. After `g` generations from a law `p`, the expected
value of `f` is at most the coverage of `C` under `p`. Each
generation samples only states that the current model produces, and `F` adds none. -/
theorem refitExpect_le_coverage {F : (Fin n → ℝ) → Fin n → ℝ}
    (hF : ∀ q, IsProbabilityVector q → IsProbabilityVector (F q))
    (hFabs : ∀ q, IsProbabilityVector q → AbsCont (F q) q) (hm : 0 < m) (C : Finset (Fin n))
    {f : (Fin n → ℝ) → ℝ} (hf : ∀ q, IsProbabilityVector q → f q ≤ coverage q C) (g : ℕ) :
    ∀ p, IsProbabilityVector p → refitExpect F m g f p ≤ coverage p C := by
  induction g with
  | zero => exact hf
  | succ g ih =>
    intro p hp
    have hterm : ∀ z : Fin m → Fin n, sampleWeight p z * refitExpect F m g f (F (sampledMessage z))
        ≤ sampleWeight p z * coverage p C := fun z => by
      by_cases hz : sampleWeight p z = 0
      · rw [hz, zero_mul, zero_mul]
      have hq := sampledMessage_isProbabilityVector hm z
      have habs : AbsCont (F (sampledMessage z)) p := fun i hi =>
        hFabs _ hq i (sampledMessage_absCont hz i hi)
      exact mul_le_mul_of_nonneg_left ((ih _ (hF _ hq)).trans (coverage_le_of_absCont habs C))
        (sampleWeight_nonneg hp.1 z)
    rw [refitExpect_succ]
    calc ∑ z, sampleWeight p z * refitExpect F m g f (F (sampledMessage z))
        ≤ ∑ z : Fin m → Fin n, sampleWeight p z * coverage p C := sum_le_sum fun z _ => hterm z
      _ = coverage p C := by rw [← sum_mul, sum_sampleWeight hp.2, one_mul]

/-- **Collapse cannot raise expected pass@k above the starting coverage.** For plain retraining
on `M ≥ 1` samples per generation, after any number `g` of generations and for every `k`,
`E[pass@k(p_g)] ≤ coverage(p₀)`. This is the bound `RLvsSFT.rl_passAtK_le_coverage` of RL, in
expectation. -/
theorem retrain_passAtK_le_coverage (hm : 0 < m) {p : Fin n → ℝ} (hp : IsProbabilityVector p)
    (C : Finset (Fin n)) (k g : ℕ) :
    retrainExpect m g (fun q => passAtK q C k) p ≤ coverage p C := by
  rw [← refitExpect_id]
  exact refitExpect_le_coverage (fun q hq => hq) (fun q _ => AbsCont.refl q) hm C
    (fun q hq => passAtK_le_coverage hq C k) g p hp

/-- **Sampled xenoreproduction cannot raise expected pass@k either.** Each generation refits to
`M ≥ 1` samples and then tilts by any reward rule `R` at any strength `β`, the refit map
`BehaviorDynamics.tiltRefit`. After `g` generations, `E[pass@k(p_g)] ≤ coverage(p₀)`. -/
theorem tiltRefit_passAtK_le_coverage (R : (Fin n → ℝ) → Fin n → ℝ) (β : ℝ) (hm : 0 < m)
    {p : Fin n → ℝ} (hp : IsProbabilityVector p) (C : Finset (Fin n)) (k g : ℕ) :
    refitExpect (tiltRefit R β) m g (fun q => passAtK q C k) p ≤ coverage p C :=
  refitExpect_le_coverage (fun q hq => tilt_isProbabilityVector hq (R q) β)
    (fun _ _ _ h => tilt_eq_zero_of_eq_zero h) hm C (fun _ hq => passAtK_le_coverage hq C k) g p
    hp

/-! ### Collapse loses coverage that RL keeps -/

/-- The coverage of one state is `1` minus the indicator that it is lost. -/
theorem coverage_singleton (q : Fin n → ℝ) (i : Fin n) :
    coverage q {i} = 1 - ModelCollapse.lostAt i q := by
  by_cases h : q i = 0 <;> simp [coverage, ModelCollapse.lostAt, h]

/-- The expected coverage of one state is `1` minus the probability that it is lost. -/
theorem retrain_coverage_eq (hm : 0 < m) {p : Fin n → ℝ} (hp : IsProbabilityVector p)
    (i : Fin n) (g : ℕ) :
    retrainExpect m g (fun q => coverage q {i}) p =
      1 - retrainExpect m g (ModelCollapse.lostAt i) p := by
  have hsplit : (fun q => coverage q {i}) =
      fun q => (fun _ => (1 : ℝ)) q + (-1) * ModelCollapse.lostAt i q := by
    funext q
    rw [coverage_singleton]
    ring
  rw [hsplit, retrainExpect_add, retrainExpect_const_mul,
    ModelCollapse.retrainExpect_const g 1 hp.2 hm]
  ring

/-- **The expected coverage of a state tends to its starting probability** (`M ≥ 2`). State `i`
is lost with probability tending to `1 − p₀(i)` (`ModelCollapse.tendsto_retrain_lostAt`), so the
chance that the model still produces it tends to `p₀(i)`. -/
theorem tendsto_retrain_coverage (hm : 2 ≤ m) {p : Fin n → ℝ} (hp : IsProbabilityVector p)
    (i : Fin n) :
    Tendsto (fun g => retrainExpect m g (fun q => coverage q {i}) p) atTop (𝓝 (p i)) := by
  have h := (ModelCollapse.tendsto_retrain_lostAt hm hp i).const_sub 1
  rw [sub_sub_cancel] at h
  exact h.congr fun g => (retrain_coverage_eq (by omega) hp i g).symm

/-- **Collapse loses coverage that RL keeps.** Take the fair model `(1/2, 1/2)` and `M ≥ 2` draws
per generation. Every RL optimum, for every reward and KL weight, covers state `0`. One
generation of collapse keeps the mean share of state `0` at `1/2`, yet covers state `0` only with
probability `1 − 2^{−M}`. The expected coverage tends to `1/2`. Neither RL nor collapse lets the
support grow. RL keeps it exactly, and collapse shrinks it at random. -/
theorem collapse_loses_coverage_rl_keeps (hm : 2 ≤ m) :
    (∀ r β, coverage (gibbsPolicy fairPair r β) {0} = 1) ∧
    retrainStep m (fun q => q 0) fairPair = 1 / 2 ∧
    retrainExpect m 1 (fun q => coverage q {0}) fairPair = 1 - (1 / 2) ^ m ∧
    Tendsto (fun g => retrainExpect m g (fun q => coverage q {0}) fairPair) atTop (𝓝 (1 / 2)) := by
  have hp := fairPair_isProbabilityVector
  have hm0 : 0 < m := by omega
  have h0 : fairPair 0 = 1 / 2 := rfl
  refine ⟨fun r β => ?_, ?_, ?_, ?_⟩
  · rw [coverage_gibbsPolicy hp]
    simp [coverage, fairPair]
  · rw [retrain_mean hp.2 hm0, h0]
  · rw [retrain_coverage_eq hm0 hp]
    have hlost : retrainExpect m 1 (ModelCollapse.lostAt 0) fairPair = (1 - fairPair 0) ^ m :=
      ModelCollapse.retrainStep_lostAt hp.2 hm0 0
    rw [hlost, h0]
    norm_num
  · rw [← h0]
    exact tendsto_retrain_coverage hm hp 0

/-- **Sanity check.** With `M = 2` draws from the fair model, one generation covers state `0`
with probability `3/4 < 1`, while every RL optimum covers it with probability `1`. The hypotheses
of `collapse_loses_coverage_rl_keeps` hold, and the expected coverage drops. -/
theorem modelCollapse_sanity :
    retrainExpect 2 1 (fun q => coverage q {0}) fairPair = 3 / 4 ∧
    coverage (gibbsPolicy fairPair ![0, 1] 1) {0} = 1 := by
  obtain ⟨hrl, -, hone, -⟩ := collapse_loses_coverage_rl_keeps (m := 2) le_rfl
  refine ⟨?_, hrl _ _⟩
  rw [hone]
  norm_num

end LeanInterp.Bridges.RLvsSFTModelCollapse
