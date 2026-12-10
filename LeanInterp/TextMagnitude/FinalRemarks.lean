import LeanInterp.TextMagnitude.Magnitude
import LeanInterp.TextMagnitude.Entropy

/-!
# Final remarks: perplexity and diversity (Section 4)

Section 4 links the zeta matrix `ζ_t(x, y) = π(y | x)^t` to two familiar quantities.

**Perplexity.** A model's perplexity on a text `y = a₀a₁⋯aₙ` (with `a₀ = ⊥`) is
`PPL(y) = exp(-(1/n) ∑_{i=1}^n ln p(aᵢ | y_{<i}))`, the inverse geometric mean of the
next-symbol probabilities. The sum of logarithms is `ln π(y | ⊥)`, so `PPL(y)` is the
reciprocal of `ζ_{1/n}(⊥, y)`.

**Diversity.** The categorical diversity of Chen and Vigneaux, for a weight `q` on texts, is
`H(M, q, ζ) = -∑_y q(y) ln (∑_z ζ_t(y, z) q(z))`. When `q` lives on terminating states, no
two of them are comparable, so the inner sum is just `q(y)` and the diversity is the Shannon
entropy of `q`.

Main declarations:

* `LanguageModel.logPathProb`, `LanguageModel.perplexity`: the sum of log-probabilities and
  the perplexity of a text.
* `LanguageModel.perplexity_eq_inv_zeta`: `PPL(y) = 1 / ζ_{1/n}(⊥, y)`.
* `LanguageModel.diversity`, `LanguageModel.diversity_eq_shannonEntropy`,
  `LanguageModel.diversity_terminatingStates`: diversity on terminating states is Shannon
  entropy.

The Kolmogorov–Sinai limit at the end of Section 4 is out of scope: it is a sketch ("one can
verify") that needs ergodic theory of Markov chains. The magnitude of the copresheaf category
`M̂` is a suggestion for future work.
-/

namespace TextMagnitude

namespace LanguageModel

variable {A : Type*} [Fintype A] (p : LanguageModel A) {N : ℕ}

/-! ### Perplexity -/

/-- **The log-likelihood of appended tokens**: `∑ ln p(bᵢ | ⊥ a b₁ ⋯ b_{i-1})`, the sum of the
logarithms of the factors of `pathProb a b`. -/
noncomputable def logPathProb : List A → List A → ℝ
  | _, [] => 0
  | a, b :: rest => Real.log (p.next a (some b)) + logPathProb (a ++ [b]) rest

/-- When `pathProb a b` is not zero, its logarithm is the sum of the logarithms of its
factors. -/
theorem log_pathProb {a b : List A} (h : p.pathProb a b ≠ 0) :
    Real.log (p.pathProb a b) = p.logPathProb a b := by
  induction b generalizing a with
  | nil => simp [logPathProb]
  | cons c rest ih =>
    rw [pathProb_cons] at h ⊢
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
    rw [Real.log_mul h₁ h₂, ih h₂, logPathProb]

/-- **Perplexity** (Section 4). For a text `y = ⊥a₁⋯aₙ` (where `aₙ` may be `†`), it is
`exp(-(1/n) ∑_{i=1}^n ln p(aᵢ | y_{<i}))`, with `n = |y| - 1` generated symbols. -/
noncomputable def perplexity (y : Text A N) : ℝ :=
  Real.exp (-(1 / ((y.length : ℝ) - 1)) *
    (p.logPathProb [] y.body + if y.finished then Real.log (p.next y.body none) else 0))

/-- **Perplexity is the reciprocal of a zeta value** (Section 4). For a text `y` with
`n = |y| - 1 ≥ 1` generated symbols and `π(y | ⊥) > 0`, `PPL(y) = 1 / ζ_{1/n}(⊥, y)`. -/
theorem perplexity_eq_inv_zeta (hN : 1 ≤ N) (y : Text A N) (hy : 2 ≤ y.length)
    (hpos : 0 < p.prob y (Text.root hN)) :
    p.perplexity y = 1 / p.zeta (1 / ((y.length : ℝ) - 1)) (Text.root hN) y := by
  have hn : (0 : ℝ) < (y.length : ℝ) - 1 := by
    have : (2 : ℝ) ≤ y.length := by exact_mod_cast hy
    linarith
  rw [p.zeta_apply (one_div_pos.2 hn), p.prob_of_unfinished (Text.root_le hN y) rfl] at *
  have hroot : (Text.root hN : Text A N).body = [] := rfl
  simp only [hroot, List.length_nil, List.drop_zero] at hpos ⊢
  obtain ⟨hpath, hstop⟩ := mul_ne_zero_iff.1 hpos.ne'
  have hlog : Real.log (p.pathProb [] y.body * p.stopFactor y) =
      p.logPathProb [] y.body + if y.finished then Real.log (p.next y.body none) else 0 := by
    rw [Real.log_mul hpath hstop, p.log_pathProb hpath, stopFactor]
    split_ifs <;> simp
  rw [perplexity, ← hlog, Real.rpow_def_of_pos hpos, one_div (Real.exp _), ← Real.exp_neg]
  ring_nf

/-! ### Diversity -/

/-- **Categorical diversity** (Section 4, after Chen and Vigneaux):
`H(M, q, ζ_t) = -∑_y q(y) ln (∑_z ζ_t(y, z) q(z))` for a weight `q` on texts. -/
noncomputable def diversity (t : ℝ) (q : Text A N → ℝ) : ℝ :=
  -∑ y, q y * Real.log (∑ z, p.zeta t y z * q z)

/-- On a terminal text `y`, the zeta row vanishes away from `y`: nothing else extends `y`. -/
theorem zeta_terminal_of_ne {t : ℝ} (ht : 0 < t) {y z : Text A N} (hy : y.IsTerminal)
    (hz : z ≠ y) : p.zeta t y z = 0 := by
  have hyz : ¬ y ≤ z := fun hle => hz (le_antisymm (Text.isTerminal_iff_isMax.1 hy hle) hle)
  rw [p.zeta_apply ht, p.prob_of_not_le hyz, Real.zero_rpow ht.ne']

/-- **Diversity on terminating states is Shannon entropy** (Section 4). If the weight `q`
vanishes outside terminal texts, then `H(M, q, ζ_t) = -∑ q(y) ln q(y)` for every `t > 0`. -/
theorem diversity_eq_shannonEntropy {t : ℝ} (ht : 0 < t) (q : Text A N → ℝ)
    (hq : ∀ y, q y ≠ 0 → y.IsTerminal) :
    p.diversity t q = shannonEntropy q := by
  unfold diversity shannonEntropy
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : q y = 0
  · simp [hy]
  · have hrow : ∑ z, p.zeta t y z * q z = q y := by
      rw [Finset.sum_eq_single y (fun z _ hz => by rw [p.zeta_terminal_of_ne ht (hq y hy) hz,
        zero_mul]) (by simp), p.zeta_apply ht, p.prob_self, Real.one_rpow, one_mul]
    rw [hrow, Real.negMulLog, neg_mul]

/-- **Section 4's example.** Taking for `q` the output distribution `π(- | x)` restricted to
`T(x)` gives back its Shannon entropy `-∑_{y ∈ T(x)} π(y | x) ln π(y | x)`. -/
theorem diversity_terminatingStates {t : ℝ} (ht : 0 < t) (x : Text A N) :
    p.diversity t (Set.indicator (x.terminatingStates : Set (Text A N)) fun y => p.prob y x) =
      ∑ y ∈ x.terminatingStates, Real.negMulLog (p.prob y x) := by
  classical
  rw [p.diversity_eq_shannonEntropy ht]
  · unfold shannonEntropy
    rw [← Finset.sum_subset (Finset.subset_univ x.terminatingStates) fun y _ hy => by
      rw [Set.indicator_of_notMem (by simpa using hy), Real.negMulLog_zero]]
    exact Finset.sum_congr rfl fun y hy => by
      rw [Set.indicator_of_mem (by simpa using hy)]
  · intro y hy
    by_contra hT
    have hmem : y ∉ (x.terminatingStates : Set (Text A N)) := fun hmem =>
      hT (Text.mem_terminatingStates.1 (by simpa using hmem)).2
    exact hy (Set.indicator_of_notMem hmem _)

end LanguageModel

end TextMagnitude
