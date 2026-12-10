import LeanInterp.TextMagnitude.Mobius
import LeanInterp.TextMagnitude.Entropy
import LeanInterp.TextMagnitude.Counting

/-!
# The magnitude function of a language model (Proposition 3.10, Remark 3.11)

The magnitude `Mag(tM)` is the sum of all entries of `ζ_t⁻¹`. Corollary 3.9 says that each
row of `ζ_t⁻¹` has a `1` on the diagonal and `-π(y | x)^t` at each one-symbol extension
`y = xa`. So the row of `x` sums to `1 - ∑_a p_x(a)^t`, where `p_x` is the model's next-symbol
distribution after `x`. A terminal text has no extensions, so its row sums to `1`.

Adding up the rows gives the paper's main formula (Proposition 3.10):

`Mag(tM) = (t - 1) ∑_{x ∈ ob(M) \ T(⊥)} H_t(p_x) + #T(⊥)`,

where `H_t(p) = (1 - ∑_a p(a)^t) / (t - 1)` is the Tsallis entropy. Notation is explained in
the module docstring of `Mobius.lean`. At `t = 1` the first term vanishes and the magnitude is
the number `#T(⊥)` of terminating states.

Main declarations:

* `LanguageModel.sum_zetaInverse_row`: the row sums of `ζ_t⁻¹`.
* `LanguageModel.sum_rows_zetaInverse_eq_tsallis`: the row sums of `ζ_t⁻¹` added over any set
  of texts. Remark 3.12 uses it for the up-set `L_x`.
* `LanguageModel.magnitudeFunction_eq_card_sub_sum_children`: Equation 10.
* `LanguageModel.magnitudeFunction_eq_card_sub_sum`: Equation 10 with `π(xa | x) = p_x(a)`,
  which is Remark 3.11's `f(t) = #ob(M) - ∑_x Z_x(t)`.
* `LanguageModel.magnitudeFunction_eq_tsallis`: Proposition 3.10, for every `t > 0`
  including `t = 1`.
* `LanguageModel.magnitudeFunction_one`: `Mag(M) = #T(⊥)`.
-/

namespace TextMagnitude

open Finset

/-- The non-terminal texts are the texts that are not terminal. This is the definition of
`Text.nonterminal`, stated as a rewrite rule. -/
theorem Text.filter_not_isTerminal_eq_nonterminal {A : Type*} [Finite A] {N : ℕ} :
    (Finset.univ.filter fun x : Text A N => ¬ x.IsTerminal) = Text.nonterminal :=
  rfl

namespace LanguageModel

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ} (p : LanguageModel A)

/-- **A row sum of `ζ_t⁻¹`.** The entries in the row of `x` add up to
`1 - ∑_{y ∈ L_x^(1)} π(y | x)^t`. -/
theorem sum_zetaInverse_row (t : ℝ) (x : Text A N) :
    ∑ y, p.zetaInverse t x y = 1 - ∑ y ∈ x.children, p.prob y x ^ t := by
  have hcover : ∑ y, Text.coverMatrix (p.probPow t) x y = ∑ y ∈ x.children, p.prob y x ^ t := by
    rw [Text.children, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold Text.coverMatrix probPow
    split_ifs <;> rfl
  rw [p.zetaInverse_eq_one_sub, ← hcover]
  simp only [Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.one_apply, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

omit [DecidableEq A] in
/-- For a non-terminal text `x`, the one-symbol extensions are `xa` with `a ∈ A ∪ {†}` and
`π(xa | x) = p_x(a)`. So `∑_{y ∈ L_x^(1)} π(y | x)^t = ∑_a p_x(a)^t`. -/
theorem sum_children_prob_rpow (t : ℝ) {x : Text A N} (hx : ¬ x.IsTerminal) :
    ∑ y ∈ x.children, p.prob y x ^ t = ∑ c, p.next x.body c ^ t := by
  obtain ⟨hfin, hlen⟩ := Text.not_isTerminal_iff.1 hx
  rw [Text.sum_children x hfin hlen]
  simp only [p.prob_extend]

omit [DecidableEq A] in
/-- **Equation 11, one row at a time.** For a probability vector `p_x` and any real `t`,
`1 - ∑_a p_x(a)^t = (t - 1) H_t(p_x)`. For `t ≠ 1` this is the definition of the Tsallis
entropy. For `t = 1` both sides are `0`: the left because `p_x` sums to `1`, the right because
of the factor `t - 1`. -/
theorem one_sub_sum_rpow_eq_tsallis (t : ℝ) (prompt : List A) :
    1 - ∑ c, p.next prompt c ^ t = (t - 1) * tsallisEntropy t (p.next prompt) := by
  by_cases ht : t = 1
  · subst ht
    simp only [Real.rpow_one, p.sum_next, sub_self, zero_mul]
  · exact (sub_one_mul_tsallisEntropy ht _).symm

omit [DecidableEq A] in
/-- Terminal texts have no one-symbol extensions, so a sum over `L_x^(1)` added over a set `S`
only sees the non-terminal texts of `S`. -/
theorem sum_children_over_nonterminal (t : ℝ) (S : Finset (Text A N)) :
    ∑ x ∈ S, ∑ y ∈ x.children, p.prob y x ^ t =
      ∑ x ∈ S.filter fun x => ¬ x.IsTerminal, ∑ y ∈ x.children, p.prob y x ^ t := by
  refine (Finset.sum_filter_of_ne ?_).symm
  intro x _ hne hterm
  rw [Text.children_eq_empty hterm, Finset.sum_empty] at hne
  exact hne rfl

/-- **The row sums of `ζ_t⁻¹`, added over a set `S` of texts.** The result is `#S` minus the
partition functions `∑_a p_x(a)^t` of the non-terminal texts `x ∈ S`. A terminal text
contributes `1` and a non-terminal one contributes `1 - ∑_a p_x(a)^t`. -/
theorem sum_rows_zetaInverse (t : ℝ) (S : Finset (Text A N)) :
    ∑ x ∈ S, ∑ y, p.zetaInverse t x y =
      S.card - ∑ x ∈ S.filter fun x => ¬ x.IsTerminal, ∑ c, p.next x.body c ^ t := by
  simp only [p.sum_zetaInverse_row, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  rw [p.sum_children_over_nonterminal]
  congr 1
  exact Finset.sum_congr rfl fun x hx => p.sum_children_prob_rpow t (Finset.mem_filter.1 hx).2

/-- **The row sums of `ζ_t⁻¹` over a set `S`, in Tsallis form** (Equation 11). They add up to
`(t - 1) ∑ H_t(p_x)` over the non-terminal texts of `S`, plus the number of terminal texts of
`S`. This holds for every real `t`, including `t = 1`. -/
theorem sum_rows_zetaInverse_eq_tsallis (t : ℝ) (S : Finset (Text A N)) :
    ∑ x ∈ S, ∑ y, p.zetaInverse t x y =
      (t - 1) * ∑ x ∈ S.filter fun x => ¬ x.IsTerminal, tsallisEntropy t (p.next x.body) +
        (S.filter Text.IsTerminal).card := by
  rw [p.sum_rows_zetaInverse, Finset.mul_sum, ← Finset.card_filter_add_card_filter_not
    (s := S) Text.IsTerminal]
  simp only [← p.one_sub_sum_rpow_eq_tsallis, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one, Nat.cast_add]
  ring

/-- **Equation 10.** For `t > 0`,
`Mag(tM) = #ob(M) - ∑_{x ∈ ob(M) \ T(⊥)} ∑_{y ∈ L_x^(1)} π(y | x)^t`. The first term counts
the diagonal entries `ζ_t⁻¹(x, x) = 1`. -/
theorem magnitudeFunction_eq_card_sub_sum_children {t : ℝ} (ht : 0 < t) :
    p.magnitudeFunction (N := N) t = Fintype.card (Text A N) -
      ∑ x ∈ (Text.nonterminal : Finset (Text A N)), ∑ y ∈ x.children, p.prob y x ^ t := by
  rw [magnitudeFunction_eq, p.inverse_zeta_eq_zetaInverse ht]
  simp only [p.sum_zetaInverse_row, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.card_univ]
  rw [p.sum_children_over_nonterminal, Text.filter_not_isTerminal_eq_nonterminal]

/-- **Equation 10 with next-symbol probabilities, and Remark 3.11.** For `t > 0`,
`Mag(tM) = #ob(M) - ∑_{x ∈ ob(M) \ T(⊥)} ∑_{a ∈ A ∪ {†}} p_x(a)^t`. The inner sum is the
partition function `Z_x(t)` of Remark 3.11, so this is `f(t) = #ob(M) - ∑_x Z_x(t)`. -/
theorem magnitudeFunction_eq_card_sub_sum {t : ℝ} (ht : 0 < t) :
    p.magnitudeFunction (N := N) t = Fintype.card (Text A N) -
      ∑ x ∈ (Text.nonterminal : Finset (Text A N)), ∑ c, p.next x.body c ^ t := by
  rw [magnitudeFunction_eq, p.inverse_zeta_eq_zetaInverse ht, p.sum_rows_zetaInverse,
    Finset.card_univ, Text.filter_not_isTerminal_eq_nonterminal]

/-- **Proposition 3.10.** For every `t > 0`, the magnitude function of the metric space `M` of
a language model is

`Mag(tM) = (t - 1) ∑_{x ∈ ob(M) \ T(⊥)} H_t(p_x) + #T(⊥)`.

Here `p_x = p(- | x)` is the next-symbol distribution after `x` and `H_t` the Tsallis entropy.
The statement also holds at `t = 1`, where it reads `Mag(M) = #T(⊥)`. There the factor
`t - 1 = 0` hides the value of `H_1`, which Lean sets to `0`. We assume `N ≥ 1` so that the
text `⊥` exists. -/
theorem magnitudeFunction_eq_tsallis (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    p.magnitudeFunction (N := N) t =
      (t - 1) * ∑ x ∈ (Text.nonterminal : Finset (Text A N)),
        tsallisEntropy t (p.next x.body) +
        (Text.root hN : Text A N).terminatingStates.card := by
  rw [magnitudeFunction_eq, p.inverse_zeta_eq_zetaInverse ht,
    p.sum_rows_zetaInverse_eq_tsallis, Text.root_terminatingStates_eq,
    Text.filter_not_isTerminal_eq_nonterminal]

/-- **Proposition 3.10 at `t = 1`.** The magnitude of `M` itself is the number `#T(⊥)` of
terminating states of the model. -/
theorem magnitudeFunction_one (hN : 1 ≤ N) :
    p.magnitudeFunction (N := N) 1 = (Text.root hN : Text A N).terminatingStates.card := by
  rw [p.magnitudeFunction_eq_tsallis hN one_pos, sub_self, zero_mul, zero_add]

end LanguageModel

/-! ### Sanity check: the cutoff `N = 2`

With `N = 2` the texts are `⊥` and the one-symbol texts `⊥a`, `⊥†`. Only `⊥` is
non-terminal, so Proposition 3.10 has exactly one entropy term. Take the alphabet
`{true, false}` and the model that picks each of `true`, `false`, `†` with probability `1/3`.
Then that term is `H_2 = 2/3`, so the formula is not vacuous. -/

namespace Text

/-- With cutoff `N = 2`, the only non-terminal text is `⊥`. -/
theorem nonterminal_cutoff_two {A : Type*} [Finite A] :
    (Text.nonterminal : Finset (Text A 2)) = {Text.root (by norm_num)} := by
  ext x
  rw [Text.mem_nonterminal, Text.not_isTerminal_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hfin, hlen⟩
    have hbody : x.body = [] := by
      rw [Text.length_eq, hfin] at hlen
      exact List.eq_nil_of_length_eq_zero (by simpa using hlen)
    exact Text.ext hbody hfin
  · rintro rfl
    exact ⟨rfl, by rw [Text.root_length]; norm_num⟩

end Text

namespace LanguageModel

variable {A : Type*} [Fintype A] [DecidableEq A] (p : LanguageModel A)

/-- **Proposition 3.10 for `N = 2`.** Only the prompt `⊥` contributes an entropy term:
`Mag(tM) = (t - 1) H_t(p_⊥) + #T(⊥)`. -/
theorem magnitudeFunction_cutoff_two {t : ℝ} (ht : 0 < t) :
    p.magnitudeFunction (N := 2) t =
      (t - 1) * tsallisEntropy t (p.next []) +
        (Text.root (by norm_num) : Text A 2).terminatingStates.card := by
  rw [p.magnitudeFunction_eq_tsallis (by norm_num) ht, Text.nonterminal_cutoff_two,
    Finset.sum_singleton]
  -- The body of `⊥` is the empty list.
  rfl

/-- **The entropy term can be nonzero.** For the model on `{true, false}` that picks each of
`true`, `false`, `†` with probability `1/3`, the Tsallis entropy `H_2` of the first symbol is
`2/3`. With `N = 2` there are three terminal texts `⊥true`, `⊥false`, `⊥†`. So at `t = 2`
the magnitude is `2/3 + 3 = 11/3`, not `#T(⊥) = 3`. -/
theorem exists_model_magnitudeFunction_cutoff_two :
    ∃ q : LanguageModel Bool, tsallisEntropy 2 (q.next []) = 2 / 3 ∧
      q.magnitudeFunction (N := 2) 2 = 11 / 3 := by
  let q : LanguageModel Bool :=
    ⟨fun _ _ => 1 / 3, fun _ _ => by norm_num, fun _ => by simp [Fintype.card_option]⟩
  have hentropy : tsallisEntropy 2 (q.next []) = 2 / 3 := by
    simp only [q, tsallisEntropy, Real.rpow_two, Finset.sum_const, Finset.card_univ,
      Fintype.card_option, Fintype.card_bool, nsmul_eq_mul]
    norm_num
  have hterminal : #(Text.root (by norm_num) : Text Bool 2).terminatingStates = 3 := by
    rw [Text.card_terminal]
    simp
  refine ⟨q, hentropy, ?_⟩
  rw [q.magnitudeFunction_cutoff_two two_pos, hentropy, hterminal]
  norm_num

end LanguageModel

end TextMagnitude
