import LeanInterp.HallucinationRates.Basic
import LeanInterp.Hallucination.Setting

/-!
# Bridge: hallucination rates and the error rate of Kalai et al.

Connects `LeanInterp/HallucinationRates` (Panigrahi, Wei and Zhang, arXiv 2607.23361) to
`LeanInterp/Hallucination` (Kalai, Nachum, Vempala and Zhang, "Why Language Models Hallucinate").

**The two notions.** Kalai et al. study a base model `p̂` over finitely many responses, each
valid or an error. Their `err = p̂(E)` is the probability that one sample from the model is an
error. Panigrahi et al. study a generator that outputs one string per time step against an
adversary. Their error fraction `|W_t| / t` is the share of the first `t` steps that are wrong.

**What we prove.** The two agree on a run of the generator. Take the `t` steps of a run as the
responses of one prompt. A step is valid if it is correct and an error if it is wrong. The model
that picks a step uniformly at random has Kalai's `err` equal to the error fraction
`|W_t| / t`. So the hallucination rate of Panigrahi et al. is the limit superior of Kalai's
`err` for the empirical output distribution of the first `t` steps.

**What we do not prove.** The two papers explain hallucination differently. Kalai et al. bound
`err` from below by the misclassification rate of a validity classifier. Panigrahi et al. show
that the achievable rate depends on the collection of languages. We prove no implication between
the lower bounds.

## Main declarations

* `stepSetting`: the one-prompt setting whose responses are the first `t` time steps.
* `errRate_stepSetting`: `err` of the uniform step model equals `errorFraction`.
-/

namespace LeanInterp.Bridges

open LeanInterp.HallucinationRates LeanInterp.Hallucination Finset

variable {U : Type*}

open Classical in
/-- **The Kalai setting of a run.** One prompt. The responses are the first `t` time steps. A
step is valid when it is correct and an error when it is wrong. At least one step is wrong, as the
setting of Kalai et al. requires. -/
noncomputable def stepSetting (K : Set U) (e : ℕ → U) (G : Generator U) (t : ℕ)
    (h : 0 < errorCount K e G t) : Setting Unit (Fin t) where
  prompt := fun _ => 1
  prompt_isProb := ⟨fun _ => zero_le_one, by simp⟩
  valid := fun _ => univ.filter fun i => Correct K e G (i.val + 1)
  error := fun _ => univ.filter fun i => ¬ Correct K e G (i.val + 1)
  disjoint_valid_error := fun _ => by
    rw [Finset.disjoint_filter]
    exact fun _ _ h h' => h' h
  error_nonempty := fun _ => by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have : errorCount K e G t = 0 := by
      unfold errorCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s hs
      have hs' := Finset.mem_Icc.1 hs
      have := hne (Finset.mem_univ (⟨s - 1, by omega⟩ : Fin t))
      simpa [show s - 1 + 1 = s by omega] using this
    omega

/-- The uniform model over the first `t` steps: each step has probability `1 / t`. -/
noncomputable def uniformSteps (t : ℕ) : Unit → Fin t → ℝ := fun _ _ => 1 / t

open Classical in
/-- The number of wrong steps counted over `Fin t` equals `errorCount`. -/
theorem card_error_stepSetting (K : Set U) (e : ℕ → U) (G : Generator U) (t : ℕ) :
    ((univ : Finset (Fin t)).filter fun i => ¬ Correct K e G (i.val + 1)).card =
      errorCount K e G t := by
  unfold errorCount
  refine Finset.card_bij (fun i _ => i.val + 1) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hi⟩
  · intro i _ j _ h
    exact Fin.ext (by simpa using h)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    refine ⟨⟨s - 1, by omega⟩, ?_, by simp; omega⟩
    simpa [show s - 1 + 1 = s by omega] using hs.2

open Classical in
/-- **The error rate of Kalai et al. is the error fraction.** For the uniform model over the first
`t` steps of a run, `err = p̂(E)` equals `|W_t| / t`. -/
theorem errRate_stepSetting (K : Set U) (e : ℕ → U) (G : Generator U) (t : ℕ)
    (h : 0 < errorCount K e G t) :
    (stepSetting K e G t h).errRate (uniformSteps t) = errorFraction K e G t := by
  unfold Setting.errRate Setting.mass uniformSteps errorFraction
  simp only [stepSetting, Finset.univ_unique, Finset.sum_singleton, one_mul]
  rw [← card_error_stepSetting K e G t]
  simp [Finset.sum_ite, div_eq_mul_inv]

end LeanInterp.Bridges
