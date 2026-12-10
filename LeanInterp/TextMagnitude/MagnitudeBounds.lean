import LeanInterp.TextMagnitude.MagnitudeFormula
import LeanInterp.TextMagnitude.Counting
import LeanInterp.TextMagnitude.ModelExamples
import LeanInterp.TextMagnitude.TsallisBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Bounds and limits of the magnitude function (Introduction)

Notation. Fix a language model `p` with tokens `A` and a cutoff `N`. A text starts with `⊥`
and may end with the stop symbol `†`.

* `ob(M)` is the set of all texts (`Text A N`), and `#` counts elements.
* `T(⊥)` is the set of terminal texts, the possible outputs of the model.
* `ob(M) \ T(⊥)` is the set of prompts that the model still extends (`Text.nonterminal`).
  We write `K` for its size.
* `p_x` is the next-symbol distribution after the prompt `x`, a distribution on `A ∪ {†}`.
  We write `n = #A + 1` for the number of possible next symbols, as the paper does.
* `Z_x(t) = ∑_a p_x(a)^t`, and `H_t(q) = (1 - ∑_a q(a)^t) / (t - 1)` is the Tsallis entropy.
* `Mag(tM)` is the magnitude function of the model (`p.magnitudeFunction t`). Equation 10
  gives `Mag(tM) = #ob(M) - ∑_x Z_x(t)` for `t > 0`.

The Introduction draws consequences from Proposition 3.10,
`Mag(tM) = (t - 1) ∑_{x ∈ ob(M) \ T(⊥)} H_t(p_x) + #T(⊥)`,
and from the facts that `H_t` is nonnegative, vanishes on a point mass, and is largest on the
uniform distribution. For `t > 1`:

* `#T(⊥) ≤ Mag(tM)`, with equality for a deterministic model (Example 2.3);
* `Mag(tM) ≤ (1 - n^(1-t)) K + #T(⊥)`, with equality for the completely random model;
* raising the entropy `H_t(p_x')` at one prompt `x'` raises `Mag(tM)` strictly.

As `t → ∞`, the bounds become `#T(⊥) ≤ lim Mag(tM) ≤ #ob(M)`. We prove more. The limit exists
for every model, and it is `#ob(M)` minus the number of prompts that have a next symbol of
probability one.

As `t → 0`, the completely random model has `Mag(tM) → (1 - n) K + #T(⊥)`. The paper says this
value "is negative (since `n > 1`, unless `†` is the only token besides `⊥`)". **This is
wrong: the value is always `1`.** The counts of Example 3.4 give `#T(⊥) = K · #A + 1`, so
`(1 - n) K + #T(⊥) = -#A · K + K · #A + 1 = 1`. This fits a simple picture. As `t → 0`, every
positive probability raised to the power `t` tends to `1`. So the matrix whose inverse gives
`Mag(tM)` tends to the 0/1 matrix of the prefix order on texts, and that matrix has magnitude
`1` (Example 3.4). See `limit_uniform_zero_eq_one` and
`tendsto_magnitudeFunction_uniform_zero`.

Main declarations:

* `LanguageModel.card_terminal_le_magnitudeFunction`,
  `LanguageModel.magnitudeFunction_of_isDeterministic`: the lower bound and its equality case.
* `LanguageModel.magnitudeFunction_le`, `LanguageModel.magnitudeFunction_uniform`: the upper
  bound and its equality case.
* `LanguageModel.magnitudeFunction_lt_of_tsallisEntropy_lt`: strict monotonicity in one prompt.
* `LanguageModel.tendsto_magnitudeFunction_atTop` and its corollaries: the limit `t → ∞`.
* `LanguageModel.tendsto_magnitudeFunction_uniform_zero`, `limit_uniform_zero_eq_one`: the
  limit `t → 0` of the completely random model, and its value `1`.
-/

namespace TextMagnitude

open Finset Filter Topology

namespace LanguageModel

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ} (p : LanguageModel A)

omit [Fintype A] [DecidableEq A] in
/-- `#ob(M) = K + #T(⊥)` in `ℝ`, where `K = #(ob(M) \ T(⊥))`. -/
theorem card_text_eq_real [Finite A] (hN : 1 ≤ N) :
    (Fintype.card (Text A N) : ℝ) =
      (Text.nonterminal : Finset (Text A N)).card +
        (Text.root hN : Text A N).terminatingStates.card := by
  rw [Text.card_text_eq_nonterminal_add_terminal hN, Nat.cast_add]

/-! ### The lower bound -/

/-- **The lower bound** (Introduction): `#T(⊥) ≤ Mag(tM)` for `t ≥ 1`. The paper states it for
`t > 1`; at `t = 1` it is an equality. Each `Z_x(t) = ∑_a p_x(a)^t` is at most `1`, which is
the same as `(t - 1) H_t(p_x) ≥ 0`. -/
theorem card_terminal_le_magnitudeFunction (hN : 1 ≤ N) {t : ℝ} (ht : 1 ≤ t) :
    ((Text.root hN : Text A N).terminatingStates.card : ℝ) ≤ p.magnitudeFunction (N := N) t := by
  have hZ : ∑ x ∈ (Text.nonterminal : Finset (Text A N)), ∑ c, p.next x.body c ^ t ≤
      ∑ _x ∈ (Text.nonterminal : Finset (Text A N)), (1 : ℝ) :=
    sum_le_sum fun x _ => sum_rpow_le_one ht (p.next_nonneg x.body) (p.sum_next x.body)
  rw [sum_const, nsmul_one] at hZ
  rw [p.magnitudeFunction_eq_card_sub_sum (by linarith), card_text_eq_real hN]
  linarith

/-- **A deterministic model attains the lower bound** (Introduction, Example 2.3):
`Mag(tM) = #T(⊥)` for every `t > 0`. Every `Z_x(t)` equals `1`, that is, `H_t(p_x) = 0`. -/
theorem magnitudeFunction_of_isDeterministic (h : p.IsDeterministic) (hN : 1 ≤ N) {t : ℝ}
    (ht : 0 < t) :
    p.magnitudeFunction (N := N) t = (Text.root hN : Text A N).terminatingStates.card := by
  rw [p.magnitudeFunction_eq_card_sub_sum ht, card_text_eq_real hN]
  simp only [h.sum_rpow _ ht.ne', sum_const, nsmul_one]
  ring

/-! ### The upper bound -/

omit [DecidableEq A] in
/-- `Z_x(t) = n^(1-t)` for the completely random model, where `n = #A + 1`. -/
theorem sum_rpow_uniform_next (prompt : List A) (t : ℝ) :
    ∑ c, (uniform A).next prompt c ^ t = ((Fintype.card A : ℝ) + 1) ^ (1 - t) := by
  have h := sum_rpow_uniform (S := Option A) t
  simpa only [Fintype.card_option, Nat.cast_add, Nat.cast_one, uniform_next] using h

/-- **The upper bound** (Introduction): for `t ≥ 1`,
`Mag(tM) ≤ (1 - n^(1-t)) K + #T(⊥)` with `n = #A + 1`. The paper writes the coefficient as
`(t - 1)(n^(1-t) - 1)/(1 - t)`, which is the same number for `t ≠ 1`. Each `Z_x(t)` is at
least `n^(1-t)` by Jensen's inequality, which is the same as `H_t(p_x)` being at most its
uniform value. -/
theorem magnitudeFunction_le (hN : 1 ≤ N) {t : ℝ} (ht : 1 ≤ t) :
    p.magnitudeFunction (N := N) t ≤
      (1 - ((Fintype.card A : ℝ) + 1) ^ (1 - t)) * (Text.nonterminal : Finset (Text A N)).card +
        (Text.root hN : Text A N).terminatingStates.card := by
  have hjensen (x : Text A N) : ((Fintype.card A : ℝ) + 1) ^ (1 - t) ≤
      ∑ c, p.next x.body c ^ t := by
    have h := card_rpow_le_sum_rpow ht (p.next_nonneg x.body) (p.sum_next x.body)
    simpa only [Fintype.card_option, Nat.cast_add, Nat.cast_one] using h
  have hZ : ∑ _x ∈ (Text.nonterminal : Finset (Text A N)),
      ((Fintype.card A : ℝ) + 1) ^ (1 - t) ≤
      ∑ x ∈ (Text.nonterminal : Finset (Text A N)), ∑ c, p.next x.body c ^ t :=
    sum_le_sum fun x _ => hjensen x
  rw [sum_const, nsmul_eq_mul] at hZ
  rw [p.magnitudeFunction_eq_card_sub_sum (by linarith), card_text_eq_real hN]
  linarith

/-- **The completely random model attains the upper bound** (Introduction): for every
`t > 0`, `Mag(tM) = (1 - n^(1-t)) K + #T(⊥)` with `n = #A + 1`. -/
theorem magnitudeFunction_uniform (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    (uniform A).magnitudeFunction (N := N) t =
      (1 - ((Fintype.card A : ℝ) + 1) ^ (1 - t)) * (Text.nonterminal : Finset (Text A N)).card +
        (Text.root hN : Text A N).terminatingStates.card := by
  rw [(uniform A).magnitudeFunction_eq_card_sub_sum ht, card_text_eq_real hN]
  simp only [sum_rpow_uniform_next, sum_const, nsmul_eq_mul]
  ring

/-! ### Strict monotonicity in one prompt -/

/-- **More uncertainty at one prompt means more magnitude** (Introduction). Let `t > 1`. Two
models agree on every prompt `x ∈ ob(M) \ T(⊥)` except `x'`, and `H_t(p¹_x') > H_t(p²_x')`.
Then `Mag(tM₁) > Mag(tM₂)`.

We assume that `x'` is itself a prompt that the model extends (`x' ∈ ob(M) \ T(⊥)`). The
paper leaves this implicit; without it both magnitudes are equal. -/
theorem magnitudeFunction_lt_of_tsallisEntropy_lt (p₁ p₂ : LanguageModel A) (hN : 1 ≤ N)
    {t : ℝ} (ht : 1 < t) {x' : Text A N} (hx' : x' ∈ (Text.nonterminal : Finset (Text A N)))
    (hsame : ∀ x ∈ (Text.nonterminal : Finset (Text A N)), x ≠ x' →
      p₁.next x.body = p₂.next x.body)
    (hlt : tsallisEntropy t (p₂.next x'.body) < tsallisEntropy t (p₁.next x'.body)) :
    p₂.magnitudeFunction (N := N) t < p₁.magnitudeFunction (N := N) t := by
  rw [p₁.magnitudeFunction_eq_tsallis hN (by linarith),
    p₂.magnitudeFunction_eq_tsallis hN (by linarith)]
  have hsum : ∑ x ∈ (Text.nonterminal : Finset (Text A N)), tsallisEntropy t (p₂.next x.body) <
      ∑ x ∈ (Text.nonterminal : Finset (Text A N)), tsallisEntropy t (p₁.next x.body) := by
    refine sum_lt_sum (fun x hx => ?_) ⟨x', hx', hlt⟩
    by_cases hxx : x = x'
    · rw [hxx]; exact hlt.le
    · rw [hsame x hx hxx]
  have hpos : 0 < t - 1 := by linarith
  linarith [mul_lt_mul_of_pos_left hsum hpos]

/-! ### The limit `t → ∞` -/

/-- For `0 ≤ q ≤ 1`, `q^t` tends to `1` if `q = 1` and to `0` otherwise, as `t → ∞`. -/
theorem tendsto_rpow_atTop_of_mem_Icc {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Tendsto (fun t : ℝ => q ^ t) atTop (𝓝 (if q = 1 then 1 else 0)) := by
  rcases h1.eq_or_lt with rfl | hlt
  · simp only [Real.one_rpow, ↓reduceIte]
    exact tendsto_const_nhds
  · rw [ite_eq_right hlt.ne]
    exact tendsto_rpow_atTop_of_base_lt_one q (by linarith) hlt

/-- **The limit `t → ∞` for every model.** `Mag(tM)` tends to `#ob(M)` minus the number of
pairs `(x, a)` with `p_x(a) = 1`, that is, the number of prompts with a sure next symbol. -/
theorem tendsto_magnitudeFunction_atTop :
    Tendsto (p.magnitudeFunction (N := N)) atTop
      (𝓝 (Fintype.card (Text A N) - ∑ x ∈ (Text.nonterminal : Finset (Text A N)),
        (#{c | p.next x.body c = 1} : ℝ))) := by
  have hlim : Tendsto (fun t : ℝ => Fintype.card (Text A N) -
      ∑ x ∈ (Text.nonterminal : Finset (Text A N)), ∑ c, p.next x.body c ^ t) atTop
      (𝓝 (Fintype.card (Text A N) - ∑ x ∈ (Text.nonterminal : Finset (Text A N)),
        ∑ c, if p.next x.body c = 1 then (1 : ℝ) else 0)) :=
    tendsto_const_nhds.sub (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun c _ =>
      tendsto_rpow_atTop_of_mem_Icc (p.next_nonneg _ _) (p.next_le_one _ _))
  simp only [sum_boole] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (p.magnitudeFunction_eq_card_sub_sum ht).symm

omit [DecidableEq A] in
/-- At most one next symbol has probability one. -/
theorem card_filter_next_eq_one_le (prompt : List A) :
    (#{c | p.next prompt c = 1} : ℝ) ≤ 1 := by
  calc (#{c | p.next prompt c = 1} : ℝ)
      = ∑ c ∈ ({c | p.next prompt c = 1} : Finset (Option A)), p.next prompt c := by
        rw [sum_congr rfl fun c hc => (mem_filter.1 hc).2, sum_const, nsmul_one]
    _ ≤ ∑ c, p.next prompt c :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ => p.next_nonneg _ _
    _ = 1 := p.sum_next prompt

omit [DecidableEq A] in
/-- **The limit is above `#T(⊥)`** (Introduction): the lower bound survives as `t → ∞`. -/
theorem card_terminal_le_limit_atTop (hN : 1 ≤ N) :
    ((Text.root hN : Text A N).terminatingStates.card : ℝ) ≤
      Fintype.card (Text A N) - ∑ x ∈ (Text.nonterminal : Finset (Text A N)),
        (#{c | p.next x.body c = 1} : ℝ) := by
  have h : ∑ x ∈ (Text.nonterminal : Finset (Text A N)), (#{c | p.next x.body c = 1} : ℝ) ≤
      ∑ _x ∈ (Text.nonterminal : Finset (Text A N)), (1 : ℝ) :=
    sum_le_sum fun x _ => p.card_filter_next_eq_one_le x.body
  rw [sum_const, nsmul_one] at h
  rw [card_text_eq_real hN]
  linarith

omit [DecidableEq A] in
/-- **The limit is below `#ob(M)`** (Introduction): the upper bound as `t → ∞`. -/
theorem limit_atTop_le_card :
    Fintype.card (Text A N) - ∑ x ∈ (Text.nonterminal : Finset (Text A N)),
      (#{c | p.next x.body c = 1} : ℝ) ≤ Fintype.card (Text A N) :=
  sub_le_self _ (sum_nonneg fun _ _ => Nat.cast_nonneg _)

/-- **The deterministic bound as `t → ∞`**: a deterministic model has `Mag(tM) → #T(⊥)`. -/
theorem tendsto_magnitudeFunction_atTop_of_isDeterministic (h : p.IsDeterministic)
    (hN : 1 ≤ N) :
    Tendsto (p.magnitudeFunction (N := N)) atTop
      (𝓝 ((Text.root hN : Text A N).terminatingStates.card)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (p.magnitudeFunction_of_isDeterministic h hN ht).symm

/-- **The random bound as `t → ∞`**: when `A` has a token, the completely random model has
`Mag(tM) → #ob(M)`. With no token at all, the only next symbol is `†`, the random model is
deterministic, and the limit is `#T(⊥)` instead. -/
theorem tendsto_magnitudeFunction_uniform_atTop [Nonempty A] :
    Tendsto ((uniform A).magnitudeFunction (N := N)) atTop (𝓝 (Fintype.card (Text A N))) := by
  have hnot : 1 / ((Fintype.card A : ℝ) + 1) ≠ 1 := by
    have : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
    rw [ne_eq, div_eq_one_iff_eq (by linarith)]
    linarith
  have h := (uniform A).tendsto_magnitudeFunction_atTop (N := N)
  -- No symbol is sure under the uniform model, so the subtracted count is `0`.
  simpa only [uniform_next, ne_eq, hnot, not_false_eq_true, filter_false, card_empty, Nat.cast_zero,
    sum_const_zero, sub_zero] using h

/-! ### The limit `t → 0` for the completely random model -/

/-- **The limit `t → 0` of the completely random model** (Introduction):
`Mag(tM) → (1 - n) K + #T(⊥)` with `n = #A + 1`. -/
theorem tendsto_magnitudeFunction_uniform_zero (hN : 1 ≤ N) :
    Tendsto ((uniform A).magnitudeFunction (N := N)) (𝓝[>] 0)
      (𝓝 ((1 - ((Fintype.card A : ℝ) + 1)) * (Text.nonterminal : Finset (Text A N)).card +
        (Text.root hN : Text A N).terminatingStates.card)) := by
  have hn : (0 : ℝ) < Fintype.card A + 1 := by positivity
  have hcont : Continuous fun t : ℝ =>
      (1 - ((Fintype.card A : ℝ) + 1) ^ (1 - t)) * (Text.nonterminal : Finset (Text A N)).card +
        (Text.root hN : Text A N).terminatingStates.card :=
    ((continuous_const.sub (continuous_const.rpow (continuous_const.sub continuous_id)
      fun _ => Or.inl hn.ne')).mul continuous_const).add continuous_const
  -- The closed form is continuous in `t`, so its limit from the right at `0` is its value there.
  have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [sub_zero, Real.rpow_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (magnitudeFunction_uniform hN ht).symm

omit [DecidableEq A] in
/-- **The `t → 0` limit equals `1`.** For every alphabet and every cutoff `N ≥ 1`,
`(1 - n) K + #T(⊥) = 1` with `n = #A + 1`. This contradicts the paper's claim that the limit
is negative. It follows from the counts of Example 3.4: `#ob(M) = K (#A + 1) + 1` and
`#ob(M) = K + #T(⊥)`. -/
theorem limit_uniform_zero_eq_one (hN : 1 ≤ N) :
    (1 - ((Fintype.card A : ℝ) + 1)) * (Text.nonterminal : Finset (Text A N)).card +
      (Text.root hN : Text A N).terminatingStates.card = 1 := by
  have h1 := Text.card_text_eq_card_nonterminal_mul_add_one (A := A) hN
  have h2 := card_text_eq_real (A := A) hN
  rw [h1] at h2
  push_cast at h2
  linarith

/-! ### Sanity checks with two tokens and cutoff `3`

There are `10` texts, `7` terminal and `3` not (`Text.card_text_bool_three`). At `t = 2` the
deterministic model `alternating` has magnitude `7 = #T(⊥)` and the uniform model has
`(1 - 3⁻¹) · 3 + 7 = 9`. So the two bounds differ, and both are attained. -/

/-- **Sanity check of the bounds at `t = 2`.** -/
theorem magnitudeFunction_bool_three_two :
    alternating.magnitudeFunction (N := 3) 2 = 7 ∧
      (uniform Bool).magnitudeFunction (N := 3) 2 = 9 := by
  obtain ⟨-, hT, hK⟩ := Text.card_text_bool_three
  refine ⟨?_, ?_⟩
  · rw [alternating.magnitudeFunction_of_isDeterministic (isDeterministic_ofChoice _)
      (by norm_num) (by norm_num), hT]
    norm_num
  · rw [magnitudeFunction_uniform (A := Bool) (by norm_num) (by norm_num), hT, hK,
      Fintype.card_bool]
    norm_num [Real.rpow_neg_one]

/-- A model on `Bool` that stops at once after `⊥` and is uniform after every other prompt. -/
noncomputable def stopAtRoot : LanguageModel Bool where
  next a c := if a = [] then (if c = none then 1 else 0) else 1 / 3
  next_nonneg a c := by split_ifs <;> norm_num
  sum_next a := by split_ifs <;> norm_num [Fintype.sum_option]

/-- **Sanity check of strict monotonicity.** With cutoff `3` and `t = 2`, `stopAtRoot` and
the uniform model differ only at the prompt `⊥`, where `stopAtRoot` has entropy `0` and the
uniform model has `H_2 = 2/3`. So the uniform model has the larger magnitude. -/
theorem magnitudeFunction_stopAtRoot_lt :
    stopAtRoot.magnitudeFunction (N := 3) 2 < (uniform Bool).magnitudeFunction (N := 3) 2 := by
  have hroot : (Text.root (by norm_num) : Text Bool 3) ∈
      (Text.nonterminal : Finset (Text Bool 3)) := by
    rw [Text.mem_nonterminal, Text.not_isTerminal_iff, Text.root_length]
    exact ⟨rfl, by norm_num⟩
  refine magnitudeFunction_lt_of_tsallisEntropy_lt _ _ (by norm_num) (by norm_num) hroot
    (fun x hx hne => ?_) ?_
  · have hbody : x.body ≠ [] := by
      intro hnil
      have hfin := (Text.not_isTerminal_iff.1 (Text.mem_nonterminal.1 hx)).1
      exact hne (Text.ext hnil hfin)
    funext c
    simp [stopAtRoot, uniform_next, hbody]
    norm_num
  · simp only [Text.root, tsallisEntropy, stopAtRoot, uniform_next, Fintype.sum_option,
      Fintype.sum_bool, ↓reduceIte, Fintype.card_bool]
    norm_num [Real.rpow_two]

end LanguageModel

end TextMagnitude
