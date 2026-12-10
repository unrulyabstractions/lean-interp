import LeanInterp.TextMagnitude.MagnitudeFormula
import LeanInterp.TextMagnitude.ModelExamples
import LeanInterp.TextMagnitude.EntropyLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field

/-!
# Magnitude as a partition function (Remark 3.11)

Equation 10 writes the magnitude function of a language model as

`f(t) = Mag(tM) = #ob(M) - Z̃(t)`,   `Z̃(t) = ∑_{x ∈ ob(M) \ T(⊥)} ∑_{a ∈ A ∪ {†}} p_x(a)^t`,

for `t > 0`. The sum `Z̃(t)` is a **partition function** in the sense of statistical physics.
Its microstates are the pairs `(x, a)`: a prompt that the model still extends, and a next
symbol. The energy of `(x, a)` is `E(x, a) = -ln p_x(a)`, the distance from `x` to `xa` in
`M`. Then `p_x(a)^t = e^{-t E(x, a)}`.

This file draws the consequences that Remark 3.11 states.

* The derivative of `f` at `t = 1` is the total Shannon entropy of the model (Equation 12).
* For each `t > 0` the Gibbs state `ρ(x, a) = e^{-t E(x, a)} / Z̃(t)` is a probability, and its
  mean energy is `-d/dt ln Z̃(t) = f'(t) / Z̃(t)`.

The bounds and limits of the Introduction are in `MagnitudeBounds`.

Main declarations:

* `LanguageModel.partitionFunction`: `Z̃(t)`.
* `LanguageModel.hasDerivAt_magnitudeFunction`: `f'(t) = -∑_{x, a} p_x(a)^t ln p_x(a)`.
* `LanguageModel.hasDerivAt_magnitudeFunction_one`: Equation 12,
  `f'(1) = ∑_{x ∈ ob(M) \ T(⊥)} H(p_x)`.
* `LanguageModel.energy`, `LanguageModel.gibbsState`, `LanguageModel.meanEnergy`: the Gibbs
  state of Remark 3.11 and its mean energy `E_ρ(E)`.
* `LanguageModel.meanEnergy_eq_deriv_div`: `E_ρ(E) = f'(t) / Z̃(t)`.
* `LanguageModel.hasDerivAt_log_partitionFunction`: `E_ρ(E) = -d/dt ln Z̃(t)`.
-/

namespace TextMagnitude

open Finset Filter Topology

namespace LanguageModel

variable {A : Type*} [Fintype A] {N : ℕ} (p : LanguageModel A)

/-! ### The partition function and Equation 12 -/

/-- **The partition function** `Z̃(t) = ∑_{x ∈ ob(M) \ T(⊥)} ∑_{a ∈ A ∪ {†}} p_x(a)^t` of
Remark 3.11. Each inner sum is the partition function `Z_x(t)` of the prompt `x`. -/
noncomputable def partitionFunction (t : ℝ) : ℝ :=
  ∑ x ∈ (Text.nonterminal : Finset (Text A N)), ∑ c, p.next x.body c ^ t

/-- **Equation 10 as `f(t) = #ob(M) - Z̃(t)`** (Remark 3.11), for `t > 0`. -/
theorem magnitudeFunction_eq_card_sub_partitionFunction [DecidableEq A] {t : ℝ} (ht : 0 < t) :
    p.magnitudeFunction (N := N) t = Fintype.card (Text A N) - p.partitionFunction (N := N) t :=
  p.magnitudeFunction_eq_card_sub_sum ht

/-- Near any `t > 0`, the magnitude function agrees with `#ob(M) - Z̃`. So the two functions
have the same derivative there. -/
theorem magnitudeFunction_eventuallyEq [DecidableEq A] {t : ℝ} (ht : 0 < t) :
    p.magnitudeFunction (N := N) =ᶠ[𝓝 t]
      fun u => Fintype.card (Text A N) - p.partitionFunction (N := N) u := by
  filter_upwards [lt_mem_nhds ht] with u hu
  exact p.magnitudeFunction_eq_card_sub_partitionFunction hu

/-- **The derivative of the partition function**, for `t > 0`:
`Z̃'(t) = ∑_{x, a} p_x(a)^t ln p_x(a)`. -/
theorem hasDerivAt_partitionFunction {t : ℝ} (ht : 0 < t) :
    HasDerivAt (p.partitionFunction (N := N))
      (∑ x ∈ (Text.nonterminal : Finset (Text A N)),
        ∑ c, p.next x.body c ^ t * Real.log (p.next x.body c)) t :=
  HasDerivAt.fun_sum fun x _ => hasDerivAt_sum_rpow ht (p.next_nonneg x.body)

/-- **The derivative of the magnitude function**, for `t > 0`:
`f'(t) = -∑_{x, a} p_x(a)^t ln p_x(a)`. -/
theorem hasDerivAt_magnitudeFunction [DecidableEq A] {t : ℝ} (ht : 0 < t) :
    HasDerivAt (p.magnitudeFunction (N := N))
      (-∑ x ∈ (Text.nonterminal : Finset (Text A N)),
        ∑ c, p.next x.body c ^ t * Real.log (p.next x.body c)) t :=
  ((p.hasDerivAt_partitionFunction ht).const_sub _).congr_of_eventuallyEq
    (p.magnitudeFunction_eventuallyEq ht)

/-- **Equation 12.** The derivative of the magnitude function at `t = 1` is the sum of the
Shannon entropies of the next-symbol distributions:
`f'(1) = ∑_{x ∈ ob(M) \ T(⊥)} H(p_x)`. Each term is `H(p_x) = -Z_x'(1)`
(`shannonEntropy_eq_neg_deriv`). -/
theorem hasDerivAt_magnitudeFunction_one [DecidableEq A] :
    HasDerivAt (p.magnitudeFunction (N := N))
      (∑ x ∈ (Text.nonterminal : Finset (Text A N)), shannonEntropy (p.next x.body)) 1 := by
  have hZ : HasDerivAt (p.partitionFunction (N := N))
      (∑ x ∈ (Text.nonterminal : Finset (Text A N)), -shannonEntropy (p.next x.body)) 1 :=
    HasDerivAt.fun_sum fun x _ => hasDerivAt_sum_rpow_one (p.next_nonneg x.body)
  rw [sum_neg_distrib] at hZ
  simpa only [neg_neg] using
    (hZ.const_sub _).congr_of_eventuallyEq (p.magnitudeFunction_eventuallyEq one_pos)

/-- **Equation 12 with `deriv`.** -/
theorem deriv_magnitudeFunction_one [DecidableEq A] :
    deriv (p.magnitudeFunction (N := N)) 1 =
      ∑ x ∈ (Text.nonterminal : Finset (Text A N)), shannonEntropy (p.next x.body) :=
  p.hasDerivAt_magnitudeFunction_one.deriv

/-! ### The Gibbs state -/

/-- **The energy** `E(x, a) = -ln p_x(a)` of the microstate `(x, a)` (Remark 3.11). It is the
distance `d(x, xa)` in `M`. When `p_x(a) = 0` the true energy is `∞`; Lean's `ln 0 = 0` makes
this value `0`, so we only use it where `p_x(a) > 0`. -/
noncomputable def energy (x : Text A N) (c : Option A) : ℝ := -Real.log (p.next x.body c)

/-- **The Boltzmann factor** `e^{-t E(x, a)} = p_x(a)^t` of a microstate with `p_x(a) > 0`. -/
theorem exp_neg_mul_energy {x : Text A N} {c : Option A} (hpos : 0 < p.next x.body c)
    (t : ℝ) : Real.exp (-t * p.energy x c) = p.next x.body c ^ t := by
  rw [energy, Real.rpow_def_of_pos hpos]
  ring_nf

/-- **The Gibbs state** `ρ(x, a) = e^{-t E(x, a)} / Z̃(t) = p_x(a)^t / Z̃(t)` at inverse
temperature `t` (Remark 3.11). A microstate with `p_x(a) = 0` has infinite energy and weight
`0`. -/
noncomputable def gibbsState (t : ℝ) (x : Text A N) (c : Option A) : ℝ :=
  p.next x.body c ^ t / p.partitionFunction (N := N) t

/-- **`Z̃(t) > 0` when `N ≥ 2`.** Then `⊥` is a prompt that the model extends, and some next
symbol after `⊥` has positive probability. -/
theorem partitionFunction_pos (hN : 2 ≤ N) (t : ℝ) : 0 < p.partitionFunction (N := N) t := by
  have hroot : (Text.root (by omega) : Text A N) ∈ (Text.nonterminal : Finset (Text A N)) := by
    rw [Text.mem_nonterminal, Text.not_isTerminal_iff, Text.root_length]
    exact ⟨rfl, by omega⟩
  have hZ (x : Text A N) : 0 ≤ ∑ c, p.next x.body c ^ t :=
    sum_nonneg fun c _ => Real.rpow_nonneg (p.next_nonneg _ _) t
  refine sum_pos' (fun x _ => hZ x) ⟨_, hroot, ?_⟩
  obtain ⟨c, -, hc⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
    (g := p.next (Text.root (by omega) : Text A N).body) (by rw [p.sum_next]; simp)
  exact sum_pos' (fun c _ => Real.rpow_nonneg (p.next_nonneg _ _) t)
    ⟨c, mem_univ c, Real.rpow_pos_of_pos hc t⟩

/-- **The Gibbs state is a probability distribution** on the microstates, when `N ≥ 2`. -/
theorem sum_gibbsState (hN : 2 ≤ N) (t : ℝ) :
    ∑ x ∈ (Text.nonterminal : Finset (Text A N)), ∑ c, p.gibbsState t x c = 1 := by
  simp only [gibbsState, ← sum_div]
  exact div_self (p.partitionFunction_pos hN t).ne'

/-- **The mean energy** `E_ρ(E) = ∑_s E(s) ρ(s)` of the Gibbs state (Remark 3.11). The sum
runs over the microstates `(x, a)` with `p_x(a) > 0`. The others have infinite energy and
zero weight, and contribute `∞ · 0 = 0` in the physical convention. -/
noncomputable def meanEnergy (t : ℝ) : ℝ :=
  ∑ x ∈ (Text.nonterminal : Finset (Text A N)),
    ∑ c with 0 < p.next x.body c, p.energy x c * p.gibbsState t x c

/-- **The mean energy is `f'(t) / Z̃(t)`** (Remark 3.11), for `t > 0`. Here `f` is the
magnitude function. -/
theorem meanEnergy_eq_deriv_div [DecidableEq A] {t : ℝ} (ht : 0 < t) :
    p.meanEnergy (N := N) t =
      deriv (p.magnitudeFunction (N := N)) t / p.partitionFunction (N := N) t := by
  have hterm (x : Text A N) (c : Option A) :
      (if 0 < p.next x.body c then p.energy x c * p.gibbsState t x c else 0) =
        -(p.next x.body c ^ t * Real.log (p.next x.body c)) / p.partitionFunction (N := N) t := by
    split_ifs with hpos
    · rw [energy, gibbsState]
      ring
    · rw [le_antisymm (not_lt.1 hpos) (p.next_nonneg _ _), Real.log_zero]
      simp
  rw [(p.hasDerivAt_magnitudeFunction ht).deriv, meanEnergy]
  simp only [sum_filter, hterm, ← sum_div, sum_neg_distrib]

/-- **The mean energy is `-d/dt ln Z̃(t)`** (Remark 3.11), for `t > 0` and `N ≥ 2`. -/
theorem hasDerivAt_log_partitionFunction (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => Real.log (p.partitionFunction (N := N) u))
      (-p.meanEnergy (N := N) t) t := by
  classical
  rw [p.meanEnergy_eq_deriv_div ht, (p.hasDerivAt_magnitudeFunction ht).deriv, neg_div,
    neg_neg]
  exact (p.hasDerivAt_partitionFunction ht).log (p.partitionFunction_pos hN t).ne'

/-! ### Sanity check -/

/-- **Sanity check.** With two tokens and cutoff `3`, the uniform model has `Z̃(t) > 0`, so its
Gibbs state is a probability for every `t`, and the hypotheses `2 ≤ N`, `t > 0` of the
theorems above hold. At `t = 2` its mean energy is `ln 3`: every microstate has energy
`-ln (1/3)`. -/
theorem meanEnergy_uniform_bool :
    (uniform Bool).meanEnergy (N := 3) 2 = Real.log 3 := by
  have hZ := (uniform Bool).partitionFunction_pos (N := 3) (by norm_num) 2
  have hsum := (uniform Bool).sum_gibbsState (N := 3) (by norm_num) 2
  have hpos (c : Option Bool) (x : List Bool) : 0 < (uniform Bool).next x c := by
    rw [uniform_next]; positivity
  have henergy (x : Text Bool 3) (c : Option Bool) : (uniform Bool).energy x c = Real.log 3 := by
    rw [energy, uniform_next, Fintype.card_bool, one_div, Real.log_inv]
    norm_num
  rw [meanEnergy]
  simp only [filter_true_of_mem fun c _ => hpos c _, henergy, ← mul_sum, hsum, mul_one]

end LanguageModel

end TextMagnitude
