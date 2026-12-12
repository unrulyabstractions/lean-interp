import LeanInterp.ModelCollapse.Discrete
import LeanInterp.BehaviorDynamics.RefitMixing
import LeanInterp.BehaviorDynamics.XenoCollapse

/-!
# Learning with generational data: the mixing step and a fit that never collapses

Shumailov et al., *The Curse of Recursion* (arXiv 2305.17493v3), Section 4 (opening) and
footnote 3, and the Nature 2024 version, section "Theoretical intuition".

**The mixing step.** Generation `i + 1` samples its data from
`p_{i+1} = αᵢ p_θ + βᵢ pᵢ + γᵢ p₀`: the new model `p_θ`, the previous data law `pᵢ` and the
original law `p₀`, with weights adding up to `1` (`generationMix`, `generationLaw`). The arXiv
text says its mathematical models take `αᵢ = γᵢ = 0`. That choice gives `p_{i+1} = pᵢ`: the
model is never used and every generation samples the original law (`arxiv_parameters_freeze`).
The expected diversity of the data then never falls (`arxiv_parameters_no_collapse`). The Nature
version takes `βᵢ = γᵢ = 0`, the choice the paper's models use. With an exact fit this is the
retraining chain of `Discrete.lean`.

**Footnote 3** says that "as long as the model parameterisation allows for delta functions, we
will get to it". Laplace smoothing is a counterexample. It fits `(cᵢ + λ)/(M + nλ)` to the
counts `cᵢ`. Its parameter space is the whole simplex, which contains every delta function. The
smoothed fit is the mixture of the empirical vector with the uniform law
(`laplaceSmooth_eq_mixUniform`), so it never returns a delta function. The chain is never
collapsed after the first generation (`smoothedRefit_never_collapses`). Its expected
Gini-Simpson index tends to a positive level (`smoothed_diversity_persists`, from
`BehaviorDynamics/RefitMixing.lean`). The footnote needs a fit that returns a delta function on
a constant sample, which is the hypothesis of `refit_notFixed_le`. Appendix A.1 of the arXiv
version states this condition ("the approximation scheme ... can converge to delta functions");
the footnote and the Nature main text omit it.
-/

namespace LeanInterp.ModelCollapse

open Finset Filter Topology LeanInterp LeanInterp.Homogenization LeanInterp.BehaviorDynamics

variable {n m : ℕ}

/-! ### The mixing step and the arXiv parameters -/

/-- **The sampling step** (Section 4): the law `α p_θ + β p_prev + γ p₀` of the next dataset,
a mixture of the new model, the previous data law and the original law. -/
def generationMix (α β γ : ℝ) (fit prev orig : Fin n → ℝ) : Fin n → ℝ :=
  fun i => α * fit i + β * prev i + γ * orig i

/-- **The data law of each generation** for a given sequence of fitted models `fits k`:
`p₀` at generation `0`, then `p_{k+1} = α fits_k + β p_k + γ p₀`. -/
def generationLaw (α β γ : ℝ) (fits : ℕ → Fin n → ℝ) (orig : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => orig
  | k + 1 => generationMix α β γ (fits k) (generationLaw α β γ fits orig k) orig

/-- **The arXiv parameters freeze the data law** (Section 4 of arXiv v3, "we consider
`αᵢ = γᵢ = 0`"). With `α = γ = 0` and so `β = 1`, every generation samples the original law,
whatever models are fitted. -/
theorem arxiv_parameters_freeze (fits : ℕ → Fin n → ℝ) (orig : Fin n → ℝ) (k : ℕ) :
    generationLaw 0 1 0 fits orig k = orig := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    simp only [generationLaw, generationMix, ih, zero_mul, one_mul, zero_add, add_zero]

/-- **Under the arXiv parameters nothing collapses.** The data of every generation are `M` draws
from `p₀`, so the expected Gini-Simpson index of their empirical vector is `(1 - 1/M) GS(p₀)` at
every generation `k`. With the Nature parameters (`β = γ = 0`) and an exact fit it is
`(1 - 1/M)^{k+1} GS(p₀)` (`retrain_giniSimpson_iterate`), which tends to `0`. -/
theorem arxiv_parameters_no_collapse (fits : ℕ → Fin n → ℝ) {p : Fin n → ℝ}
    (hp : ∑ i, p i = 1) (hm : 0 < m) (k : ℕ) :
    retrainStep m giniSimpson (generationLaw 0 1 0 fits p k) = (1 - 1 / m) * giniSimpson p := by
  rw [arxiv_parameters_freeze, retrain_giniSimpson hp hm]

/-- **Sanity check for the two parameter choices**: two draws from the fair pair. Under the
arXiv parameters the expected index of the data is `1/4` at every generation. Under the Nature
parameters with an exact fit it is `(1/2)^k/2` after `k` generations, which tends to `0`. -/
theorem parameter_choices_example (fits : ℕ → Fin 2 → ℝ) (k : ℕ) :
    retrainStep 2 giniSimpson (generationLaw 0 1 0 fits fairPair k) = 1 / 4 ∧
      retrainExpect 2 k giniSimpson fairPair = (1 / 2) ^ k * (1 / 2) := by
  have hp : ∑ i, fairPair i = 1 := fairPair_isProbabilityVector.2
  have hgs : giniSimpson fairPair = 1 / 2 := by
    simp only [giniSimpson, fairPair, Fin.sum_univ_two]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [arxiv_parameters_no_collapse fits hp (by norm_num) k, hgs]
    norm_num
  · rw [retrain_giniSimpson_iterate (by norm_num) k hp, hgs]
    norm_num

/-- **Fresh original data is the repository's mixing step.** With a uniform original law
`p₀ = 1/n`, the sampling step with `α = 1 - u`, `β = 0`, `γ = u` is `mixUniform u` of
`BehaviorDynamics/RefitMixing.lean`. Its stationary diversity `mixStationary` is then the
long-run diversity when a fraction `u` of each dataset is original data. -/
theorem generationMix_uniform (u : ℝ) (fit prev : Fin n → ℝ) :
    generationMix (1 - u) 0 u fit prev (fun _ => 1 / n) = mixUniform u fit := by
  funext i
  simp only [generationMix, mixUniform]
  ring

/-! ### Laplace smoothing never collapses -/

/-- **Laplace smoothing with strength `λ`**: from the empirical vector `q` of `M` draws, with
counts `cᵢ = M qᵢ`, fit `(cᵢ + λ)/(M + nλ)`. -/
noncomputable def laplaceSmooth (m : ℕ) (lam : ℝ) (q : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (m * q i + lam) / (m + n * lam)

/-- **Laplace smoothing is mixing with the uniform law**: it equals `(1 - u) q + u/n` with
`u = nλ/(M + nλ)`. -/
theorem laplaceSmooth_eq_mixUniform (hm : 0 < m) (hn : 0 < n) {lam : ℝ} (hlam : 0 ≤ lam)
    (q : Fin n → ℝ) :
    laplaceSmooth m lam q = mixUniform (n * lam / (m + n * lam)) q := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : (m : ℝ) + n * lam ≠ 0 := by positivity
  funext i
  simp only [laplaceSmooth, mixUniform]
  field_simp
  ring

/-- Under a refit map that keeps probability vectors, the expected value of a constant is the
constant. -/
theorem refitExpect_const {F : (Fin n → ℝ) → Fin n → ℝ}
    (hF : ∀ q, ∑ i, q i = 1 → ∑ i, F q i = 1) (hm : 0 < m) (k : ℕ) (c : ℝ) {p : Fin n → ℝ}
    (hp : ∑ i, p i = 1) : refitExpect F m k (fun _ => c) p = c := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [refitExpect_succ]
    simp only [fun z => ih (hF _ (sum_sampledMessage hm z)), ← sum_mul, sum_sampleWeight hp,
      one_mul]

/-- **The smoothed chain is never collapsed** (footnote 3). Mix at rate `0 < u ≤ 1` on `n ≥ 2`
states. After every generation the model is not a delta function, with probability `1`. -/
theorem smoothedRefit_never_collapses (hn : 2 ≤ n) (hm : 0 < m) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u ≤ 1) (k : ℕ) {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    refitExpect (mixUniform u) m (k + 1) notFixed p = 1 := by
  have hn0 : 0 < n := by omega
  have hF : ∀ q, IsProbabilityVector q → IsProbabilityVector (mixUniform u q) :=
    fun q hq => mixUniform_isProbabilityVector hn0 hu0.le hu1 hq
  have hstep : ∀ q : Fin n → ℝ, IsProbabilityVector q →
      refitStep (mixUniform u) m notFixed q = 1 := by
    intro q hq
    have hz : ∀ z : Fin m → Fin n, notFixed (mixUniform u (sampledMessage z)) = 1 := fun z =>
      notFixed_of_not_isPointMass
        (mixUniform_not_isPointMass hn hu0 hu1 (sampledMessage_isProbabilityVector hm z))
    simp only [refitStep, hz, mul_one, sum_sampleWeight hq.2]
  have hconst := refitExpect_const (F := mixUniform u) (fun q hq => sum_mixUniform hn0 u hq) hm k
    1 hp.2
  have hshift : refitExpect (mixUniform u) m (k + 1) notFixed p =
      refitExpect (mixUniform u) m k (refitStep (mixUniform u) m notFixed) p := by
    rw [refitExpect, refitExpect, Function.iterate_succ_apply]
  have hle := refitExpect_mono hF hm k (f := refitStep (mixUniform u) m notFixed)
    (g := fun _ => 1) (fun q hq => (hstep q hq).le) p hp
  have hge := refitExpect_mono hF hm k (f := fun _ => 1)
    (g := refitStep (mixUniform u) m notFixed) (fun q hq => (hstep q hq).ge) p hp
  rw [hconst] at hle hge
  rw [hshift]
  exact le_antisymm hle hge

/-- **Diversity persists under smoothing** (footnote 3). For `n ≥ 2` states and a rate
`0 < u ≤ 1`, the expected Gini-Simpson index tends to the stationary level `GS* > 0`. -/
theorem smoothed_diversity_persists (hn : 2 ≤ n) (hm : 0 < m) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u ≤ 1) {p : Fin n → ℝ} (hp : ∑ i, p i = 1) :
    Tendsto (fun k => refitExpect (mixUniform u) m k giniSimpson p) atTop
      (𝓝 (mixStationary n m u)) ∧ 0 < mixStationary n m u :=
  ⟨tendsto_mix_giniSimpson (by omega) hm hu0.le hu1 hp,
    (mixStationary_pos_iff hn hm hu0.le hu1).2 hu0⟩

/-- **Sanity check for the footnote 3 counterexample**: its hypotheses hold for two states, two
draws, rate `1/2` and the collapsed start `(1, 0)`. Laplace smoothing with `λ = 1` and two draws
is this rate. -/
theorem smoothing_hypotheses :
    2 ≤ 2 ∧ 0 < 2 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
      IsProbabilityVector (Pi.single (0 : Fin 2) (1 : ℝ)) ∧
      laplaceSmooth (n := 2) 2 1 = mixUniform (1 / 2) := by
  refine ⟨le_rfl, by norm_num, by norm_num, by norm_num, ⟨fun i => ?_, ?_⟩, ?_⟩
  · fin_cases i <;> simp
  · simp
  · funext q
    rw [laplaceSmooth_eq_mixUniform (m := 2) (n := 2) (lam := 1) (by norm_num) (by norm_num)
      (by norm_num) q]
    norm_num

end LeanInterp.ModelCollapse
