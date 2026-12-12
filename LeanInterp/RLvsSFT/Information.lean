import LeanInterp.BehaviorDynamics.Abstraction

/-!
# How much one update can tell: a reward versus a demonstration

An RL episode returns a reward. A supervised example returns a whole text. We compare how much
information each signal can carry.

* A reward with at most `K` possible values has a law of entropy at most `ln K`, whatever the
  policy and the episode (`rewardEntropy_le`). A pass/fail reward carries at most one bit.
* A demonstration is a text of length `T` over a vocabulary `V`. Its law has entropy at most
  `T ln |V|`, with equality for the uniform law on texts (`demoEntropy_le`, `demoEntropy_uniform`).

The entropy bounds turn into counting bounds on identification. A learner must find a target among
`N` candidates from feedback alone. An adaptive protocol chooses each episode from the rewards seen
so far (`transcript`). If its `n` rewards always determine the target, then `N ≤ K^n`, so
`n ≥ ln N / ln K` (`episodes_ge_of_identifies`). One demonstration of length `T` can name any of
`|V|^T` candidates (`exists_demo_code`). With pass/fail rewards and `N = |V|^T`, RL needs at least
`T log₂ |V|` episodes where SFT needs one example (`binaryReward_episodes_ge`).

## Main declarations

* `signalLaw`, `signalEntropy_le`: the law of an observed signal and its entropy bound.
* `rewardEntropy_le`, `demoEntropy_le`, `demoEntropy_uniform`.
* `transcript`, `card_le_of_identifies`, `episodes_ge_of_identifies`.
* `exists_demo_code`, `binaryReward_episodes_ge`.
-/

namespace LeanInterp.RLvsSFT

open Finset Real LeanInterp LeanInterp.BehaviorDynamics

/-! ### Entropy of an observed signal -/

section Entropy

variable {Ω S : Type*} [Fintype Ω] [Fintype S] [DecidableEq S]

/-- **The law of an observed signal.** An episode `ω` is drawn from `p`, and we observe
`signal ω`. The observation has law `p ∘ signal⁻¹`, the pushforward of `p`. -/
def signalLaw (signal : Ω → S) (p : Ω → ℝ) : S → ℝ := pushforward signal p

/-- **A signal with `|S|` possible values carries at most `ln |S|` nats.** -/
theorem signalEntropy_le (signal : Ω → S) {p : Ω → ℝ} (hp : IsProbabilityVector p) :
    shannonEntropy (signalLaw signal p) ≤ log (Fintype.card S) :=
  shannonEntropy_le_log_card (pushforward_isProbabilityVector signal hp)

/-- **A reward with at most `K` values carries at most `ln K` nats per episode.** Here `reward`
maps each episode to one of the values in `S`, and `|S| ≤ K`. -/
theorem rewardEntropy_le (reward : Ω → S) {p : Ω → ℝ} (hp : IsProbabilityVector p) {K : ℕ}
    (hK : Fintype.card S ≤ K) : shannonEntropy (signalLaw reward p) ≤ log K := by
  have hS : 0 < Fintype.card S := Fintype.card_pos_iff.2
    ⟨reward (Classical.choice (IsProbabilityVector.nonempty hp))⟩
  exact (signalEntropy_le reward hp).trans
    (log_le_log (by exact_mod_cast hS) (by exact_mod_cast hK))

end Entropy

section Demo

variable {V : Type*} [Fintype V] (T : ℕ)

/-- **A demonstration of length `T` over a vocabulary `V` carries at most `T ln |V|` nats.** -/
theorem demoEntropy_le {p : (Fin T → V) → ℝ} (hp : IsProbabilityVector p) :
    shannonEntropy p ≤ T * log (Fintype.card V) := by
  have h := shannonEntropy_le_log_card hp
  rwa [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log_pow] at h

/-- **The bound is attained**: the uniform law on texts has entropy exactly `T ln |V|`. -/
theorem demoEntropy_uniform [Nonempty V] :
    shannonEntropy (uniformVector (Fin T → V)) = T * log (Fintype.card V) := by
  have h := klDiv_uniform (uniformVector_isProbabilityVector (A := Fin T → V))
  rw [klDiv_self, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log_pow] at h
  linarith

end Demo

/-! ### Identification from feedback -/

section Identify

variable {C R Q : Type*}

/-- **The reward transcript of an adaptive protocol.** At episode `i` the protocol picks a query
`query i h` from the rewards `h` seen so far. The target `c` answers with the reward
`reward c q`. The transcript after `n` episodes is the sequence of the `n` rewards. -/
def transcript (query : (i : ℕ) → (Fin i → R) → Q) (reward : C → Q → R) (c : C) :
    (n : ℕ) → Fin n → R
  | 0 => Fin.elim0
  | n + 1 => Fin.snoc (transcript query reward c n)
      (reward c (query n (transcript query reward c n)))

variable [Fintype C] [Fintype R]

/-- **Identification needs `K^n ≥ N`.** If a decoder recovers every target `c` from the `n`
rewards of an adaptive protocol, then the number of targets is at most `|R|^n`. -/
theorem card_le_of_identifies (query : (i : ℕ) → (Fin i → R) → Q) (reward : C → Q → R)
    (n : ℕ) (decode : (Fin n → R) → C) (hdec : ∀ c, decode (transcript query reward c n) = c) :
    Fintype.card C ≤ Fintype.card R ^ n := by
  have hinj : Function.Injective fun c => transcript query reward c n :=
    Function.LeftInverse.injective hdec
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ hinj

/-- **Episodes needed: `n ≥ ln N / ln K`.** Under the hypotheses of `card_le_of_identifies`, with
at least two reward values, the number of episodes is at least the log of the number of targets
divided by the log of the number of reward values. -/
theorem episodes_ge_of_identifies [Nonempty C] (query : (i : ℕ) → (Fin i → R) → Q)
    (reward : C → Q → R) (n : ℕ) (decode : (Fin n → R) → C)
    (hdec : ∀ c, decode (transcript query reward c n) = c) (hR : 2 ≤ Fintype.card R) :
    log (Fintype.card C) / log (Fintype.card R) ≤ n := by
  have hcard := card_le_of_identifies query reward n decode hdec
  have hC : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hlogR : 0 < log (Fintype.card R) := log_pos (by exact_mod_cast hR)
  rw [div_le_iff₀ hlogR, ← log_pow]
  exact log_le_log hC (by exact_mod_cast hcard)

/-- **One demonstration can name any of `|V|^T` targets.** If `N ≤ |V|^T`, some injective code
assigns each target its own text of length `T`. -/
theorem exists_demo_code {V : Type*} [Fintype V] (T : ℕ)
    (h : Fintype.card C ≤ Fintype.card V ^ T) :
    ∃ code : C → (Fin T → V), Function.Injective code := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := C) (β := Fin T → V)
    (by simpa [Fintype.card_fun] using h)
  exact ⟨e, e.injective⟩

end Identify

/-- **Pass/fail rewards versus one demonstration.** Let the targets be all texts of length `T` over
`V`. A protocol whose `n` pass/fail rewards determine the target needs `n ≥ T log₂ |V|`, that is
`n ln 2 ≥ T ln |V|`. A single demonstration, the target text itself, determines it. -/
theorem binaryReward_episodes_ge {V Q : Type*} [Fintype V] (T : ℕ)
    (query : (i : ℕ) → (Fin i → Bool) → Q) (reward : (Fin T → V) → Q → Bool) (n : ℕ)
    (decode : (Fin n → Bool) → (Fin T → V))
    (hdec : ∀ c, decode (transcript query reward c n) = c) :
    T * log (Fintype.card V) ≤ n * log 2 := by
  have hcard := card_le_of_identifies query reward n decode hdec
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcard
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV | hV
  · rw [hV, Nat.cast_zero, log_zero, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg n) (log_nonneg (by norm_num))
  · rw [← log_pow, ← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast hcard)

/-- **Sanity check: the bound is tight for binary search.** Four targets, a pass/fail reward that
answers "is bit `i` of the target set?", and two episodes. The decoder reads the two bits back, so
the protocol identifies every target, and `ln 4 / ln 2 = 2` episodes are exactly enough. -/
theorem information_sanity :
    (∀ c : Fin 2 → Bool,
      (fun h : Fin 2 → Bool => h) (transcript (fun i _ => i) (fun c (i : ℕ) =>
        if hi : i < 2 then c ⟨i, hi⟩ else false) c 2) = c) ∧
    log (Fintype.card (Fin 2 → Bool)) / log (Fintype.card Bool) = 2 := by
  refine ⟨fun c => ?_, ?_⟩
  · funext j
    fin_cases j <;> rfl
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, log_pow]
    have : log ((2 : ℕ) : ℝ) ≠ 0 := by
      rw [Nat.cast_ofNat]; exact (log_pos (by norm_num)).ne'
    field_simp
    norm_num

end LeanInterp.RLvsSFT
