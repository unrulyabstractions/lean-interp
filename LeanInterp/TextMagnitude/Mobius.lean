import LeanInterp.TextMagnitude.Magnitude
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# The Möbius function of texts (Example 3.3, Proposition 3.6, Corollaries 3.8 and 3.9)

## Notation

* A text is `⊥ a₁ ⋯ aₙ`, possibly ending with the stop symbol `†`. The symbols `⊥` and `†`
  count as one symbol each. A cutoff `N` bounds the number of symbols.
* `L` is the set of texts, ordered by prefix: `x ≤ y` when `y` extends `x` on the right.
  `x ⋖ y` means that `y` adds exactly one symbol to `x`.
* `π(y | x)` is the probability that the language model extends `x` to `y`. It is `0` unless
  `x ≤ y`, and `π(x | x) = 1`.
* `M` is the generalized metric space on texts with distance `d(x, y) = -ln π(y | x)`.
* `ζ_t(x, y) = π(y | x)^t` is the zeta matrix of `M` scaled by `t > 0`. `δ` is the identity
  matrix. `[P]` is `1` if `P` holds and `0` otherwise.
* A text is terminal if it ends with `†` or has `N` symbols. `T(⊥)` is the set of terminal
  texts. `L_x^(1)` is the set of one-symbol extensions of `x`.

## The idea

The zeta matrix of the language model's metric space `M` is `ζ_t(x, y) = π(y | x)^t`. It is
zero unless `x` is a prefix of `y`. Its inverse turns out to be very sparse. The entry
`ζ_t⁻¹(x, y)` is `1` on the diagonal, `-π(y | x)^t` when `y` adds one symbol to `x`, and `0`
everywhere else (Corollary 3.9).

The reason is that the prefix order is a tree. Every text except `⊥` has one parent: the
text with its last symbol removed. So every proper prefix of `y` is a prefix of the parent of
`y`. Multiplying `ζ_w` by the matrix of one-symbol steps therefore collapses to a single
term.

We prove this once for any **chain-multiplicative weight** `w`: a function with `w x x = 1`
and `w x y * w y z = w x z` whenever `x ≤ y ≤ z`. Its weighted zeta matrix
`ζ_w(x, y) = [x ≤ y] w x y` has inverse `δ - C_w`, where `C_w(x, y) = [x ⋖ y] w x y` keeps only
the one-symbol steps. Two weights matter.

* `w = 1` gives the zeta matrix `ζ_L` of the poset `L` and its Möbius function `μ_L`
  (Example 3.3).
* `w x y = π(y | x)^t` gives `ζ_t` and its inverse (Proposition 3.6, Corollary 3.9).

Main declarations:

* `Text.IsChainMultiplicative`, `Text.weightedZeta`, `Text.strictZeta`, `Text.coverMatrix`.
* `Text.weightedZeta_mul_one_sub_coverMatrix`, `Text.inverse_weightedZeta`: the inverse.
* `Text.posetZeta`, `Text.posetMobius`, `Text.inverse_posetZeta`: Example 3.3.
* `LanguageModel.zetaInverse`: the formula of Corollary 3.9.
* `LanguageModel.isUnit_zeta`: Proposition 3.6, first claim.
* `LanguageModel.mobius_eq_zetaInverse`, `LanguageModel.inverse_zeta_apply`: Corollary 3.9.
* `LanguageModel.inverse_zeta_eq_mul_inverse_posetZeta`: Corollary 3.8.
-/

namespace TextMagnitude

open Finset

namespace Text

variable {A : Type*} {N : ℕ}

/-! ### Weighted zeta matrices on the tree of texts -/

/-- **A chain-multiplicative weight** on the prefix order. It gives each pair of texts a real
number, equal to `1` on the diagonal and multiplicative along chains `x ≤ y ≤ z`. The
probabilities `π(y | x)^t` form such a weight (Equation 6), and so does the constant `1`. -/
structure IsChainMultiplicative (w : Text A N → Text A N → ℝ) : Prop where
  /-- The weight of staying put is `1`. -/
  self_eq_one : ∀ x, w x x = 1
  /-- Weights multiply along a chain of prefixes. -/
  mul_eq : ∀ {x y z}, x ≤ y → y ≤ z → w x y * w y z = w x z

/-- **The weighted zeta matrix** `ζ_w(x, y)`: the weight `w x y` when `x` is a prefix of `y`,
and `0` otherwise. With `w = 1` it is the zeta function of the poset `L` (Section 3.2). With
`w x y = π(y | x)^t` it is the matrix `ζ_t` of Section 3.5. -/
noncomputable def weightedZeta (w : Text A N → Text A N → ℝ) : Matrix (Text A N) (Text A N) ℝ :=
  open scoped Classical in fun x y => if x ≤ y then w x y else 0

/-- **The strict part** of a weighted zeta matrix: its entries strictly above the diagonal,
that is, the weight `w x y` when `x` is a proper prefix of `y`. It equals `ζ_w - δ` when
`w x x = 1`. For `w = π^t` it is the weighted adjacency matrix of the graph `D` in
the proof of Proposition 3.6. -/
noncomputable def strictZeta (w : Text A N → Text A N → ℝ) : Matrix (Text A N) (Text A N) ℝ :=
  open scoped Classical in fun x y => if x < y then w x y else 0

/-- **The cover matrix** `C_w(x, y)`: the weight `w x y` when `y` adds exactly one symbol to
`x` (written `x ⋖ y`), and `0` otherwise. The inverse of `ζ_w` is `δ - C_w`. -/
noncomputable def coverMatrix (w : Text A N → Text A N → ℝ) : Matrix (Text A N) (Text A N) ℝ :=
  open scoped Classical in fun x y => if x ⋖ y then w x y else 0

variable {w : Text A N → Text A N → ℝ} [Finite A]

/-- **The telescoping step.** Multiplying `ζ_w` by the cover matrix gives the strict part:
`∑_y ζ_w(x, y) C_w(y, z) = [x < z] w x z`. The only `y` with `y ⋖ z` is the parent of `z`,
and every proper prefix `x` of `z` lies below that parent because `L` is a tree. -/
theorem weightedZeta_mul_coverMatrix (hw : IsChainMultiplicative w) :
    weightedZeta w * coverMatrix w = strictZeta w := by
  ext x z
  rw [Matrix.mul_apply, Finset.sum_eq_single z.parent]
  · unfold weightedZeta coverMatrix strictZeta
    by_cases hxz : x < z
    · have hcov : z.parent ⋖ z := covBy_iff_eq_parent.2 ⟨parent_lt_of_lt hxz, rfl⟩
      rw [ite_eq_left (le_parent_of_lt hxz), ite_eq_left hcov, ite_eq_left hxz]
      exact hw.mul_eq (le_parent_of_lt hxz) z.parent_le
    · have hnot : ¬ (x ≤ z.parent ∧ z.parent ⋖ z) := fun h => hxz (h.1.trans_lt h.2.lt)
      rw [ite_eq_right hxz]
      -- Both factors are nonzero only if `x ≤ z.parent ⋖ z`, which would give `x < z`.
      split_ifs with h₁ h₂
      · exact absurd ⟨h₁, h₂⟩ hnot
      · rw [mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]
  · intro y _ hy
    have hcov : ¬ y ⋖ z := fun h => hy (covBy_iff_eq_parent.1 h).2
    simp only [coverMatrix, hcov, ite_false, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

variable [DecidableEq A]

omit [Finite A] in
/-- Because `w x x = 1`, the diagonal of `ζ_w` is the identity: `ζ_w = δ + strictZeta w`. -/
theorem weightedZeta_eq_one_add (hw : IsChainMultiplicative w) :
    weightedZeta w = 1 + strictZeta w := by
  ext x y
  rw [Matrix.add_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [weightedZeta, strictZeta, hw.self_eq_one]
  rw [Matrix.one_apply_ne hxy, zero_add]
  unfold weightedZeta strictZeta
  by_cases hle : x ≤ y
  · rw [ite_eq_left hle, ite_eq_left (lt_of_le_of_ne hle hxy)]
  · rw [ite_eq_right hle, ite_eq_right fun h => hle h.le]

/-- **`δ - C_w` is a right inverse of `ζ_w`.** -/
theorem weightedZeta_mul_one_sub_coverMatrix (hw : IsChainMultiplicative w) :
    weightedZeta w * (1 - coverMatrix w) = 1 := by
  rw [Matrix.mul_sub, Matrix.mul_one, weightedZeta_mul_coverMatrix hw,
    weightedZeta_eq_one_add hw, add_sub_cancel_right]

/-- **`δ - C_w` is a left inverse of `ζ_w`.** For square matrices over `ℝ` a right inverse
is also a left inverse. -/
theorem one_sub_coverMatrix_mul_weightedZeta (hw : IsChainMultiplicative w) :
    (1 - coverMatrix w) * weightedZeta w = 1 :=
  mul_eq_one_comm.1 (weightedZeta_mul_one_sub_coverMatrix hw)

/-- The weighted zeta matrix as a unit of the matrix ring, with inverse `δ - C_w`. -/
noncomputable def weightedZetaUnit (hw : IsChainMultiplicative w) :
    (Matrix (Text A N) (Text A N) ℝ)ˣ where
  val := weightedZeta w
  inv := 1 - coverMatrix w
  val_inv := weightedZeta_mul_one_sub_coverMatrix hw
  inv_val := one_sub_coverMatrix_mul_weightedZeta hw

/-- **The inverse of a weighted zeta matrix is `δ - C_w`.** Here `Ring.inverse` is the
matrix inverse that `VCategory.mobius` uses. -/
theorem inverse_weightedZeta (hw : IsChainMultiplicative w) :
    Ring.inverse (weightedZeta w) = 1 - coverMatrix w :=
  Ring.inverse_unit (weightedZetaUnit hw)

/-- The entries of `δ - C_w`: `1` on the diagonal, `-w x y` on one-symbol steps, `0`
elsewhere. -/
theorem one_sub_coverMatrix_apply (x y : Text A N) :
    (1 - coverMatrix w) x y =
      open scoped Classical in if y = x then 1 else if x ⋖ y then -w x y else 0 := by
  rw [Matrix.sub_apply]
  by_cases hyx : y = x
  · subst hyx
    simp [coverMatrix]
  · rw [Matrix.one_apply_ne (Ne.symm hyx), ite_eq_right hyx, zero_sub]
    unfold coverMatrix
    split_ifs <;> simp

/-! ### The poset `L` (Example 3.3) -/

omit [Finite A] [DecidableEq A] in
/-- The constant weight `1` is chain-multiplicative. -/
theorem isChainMultiplicative_one :
    IsChainMultiplicative (fun _ _ => (1 : ℝ) : Text A N → Text A N → ℝ) :=
  ⟨fun _ => rfl, fun _ _ => one_mul 1⟩

/-- **The zeta function `ζ_L` of the poset `L`** (Section 3.2): `1` when `x ≤ y`, else `0`. -/
noncomputable def posetZeta : Matrix (Text A N) (Text A N) ℝ := weightedZeta fun _ _ => 1

/-- **The Möbius function `μ_L` of the poset of texts** (Example 3.3). It is `1` on the
diagonal, `-1` when `y` adds one symbol to `x`, and `0` otherwise. -/
noncomputable def posetMobius (x y : Text A N) : ℝ :=
  open scoped Classical in if y = x then 1 else if x ⋖ y then -1 else 0

/-- **`μ_L` inverts `ζ_L`** (Section 3.2, Example 3.3). Section 3.2 defines `μ_L` as the
inverse of `ζ_L`. This theorem computes it: it is `posetMobius`. -/
theorem inverse_posetZeta :
    Ring.inverse (posetZeta : Matrix (Text A N) (Text A N) ℝ) = Matrix.of posetMobius := by
  rw [posetZeta, inverse_weightedZeta isChainMultiplicative_one]
  ext x y
  rw [one_sub_coverMatrix_apply]
  rfl

/-- `ζ_L` is invertible (Section 3.2, citing Stanley, Prop. 3.6.2). -/
theorem isUnit_posetZeta : IsUnit (posetZeta : Matrix (Text A N) (Text A N) ℝ) :=
  (weightedZetaUnit isChainMultiplicative_one).isUnit

/-- **Example 3.3, first line:** `μ_L(x, x) = 1`. -/
theorem posetMobius_self (x : Text A N) : posetMobius x x = 1 := by
  simp [posetMobius]

/-- **Example 3.3, second line:** `μ_L(x, xa) = -1` for every one-symbol extension `xa`. -/
theorem posetMobius_extend (x : Text A N) (c : Option A) (hx : x.finished = false)
    (hlen : x.length < N) : posetMobius x (x.extend c hx hlen) = -1 := by
  have hcov : x ⋖ x.extend c hx hlen := covBy_iff_exists_extend.2 ⟨c, hx, hlen, rfl⟩
  simp [posetMobius, hcov.ne', hcov]

/-- **Example 3.3, last line:** `μ_L(x, x a₁ ⋯ a_j) = 0` for `j > 1`. A text `y` that extends
`x` by two or more symbols has `μ_L(x, y) = 0`. -/
theorem posetMobius_eq_zero_of_length {x y : Text A N} (hlen : x.length + 2 ≤ y.length) :
    posetMobius x y = 0 := by
  have hne : y ≠ x := by rintro rfl; omega
  have hcov : ¬ x ⋖ y := by
    intro h
    obtain ⟨hlt, rfl⟩ := covBy_iff_eq_parent.1 h
    have := parent_length (y := y) (by unfold length stringLength at *; omega)
    omega
  simp [posetMobius, hne, hcov]

/-- `μ_L(x, y) = 0` when `x` is not a prefix of `y`. -/
theorem posetMobius_of_not_le {x y : Text A N} (h : ¬ x ≤ y) : posetMobius x y = 0 := by
  have hne : y ≠ x := by rintro rfl; exact h le_rfl
  have hcov : ¬ x ⋖ y := fun hc => h hc.lt.le
  simp [posetMobius, hne, hcov]

end Text

/-! ### The metric space `M` of a language model -/

namespace LanguageModel

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ} (p : LanguageModel A)

/-- **The weight `π(y | x)^t`.** Note the argument order. `p.prob y x` is `π(y | x)` in the
paper's order. `probPow t x y` swaps the arguments to match the matrix entry `(x, y)`. -/
noncomputable def probPow (t : ℝ) (x y : Text A N) : ℝ := p.prob y x ^ t

omit [DecidableEq A] in
/-- **`π^t` is chain-multiplicative** for every real `t`. This is Equation 6 raised to the
power `t`. -/
theorem isChainMultiplicative_probPow (t : ℝ) :
    Text.IsChainMultiplicative (p.probPow (N := N) t) where
  self_eq_one x := by simp [probPow]
  mul_eq hxy hyz := by
    rw [probPow, probPow, probPow, ← Real.mul_rpow (p.prob_nonneg _ _) (p.prob_nonneg _ _),
      p.prob_mul hxy hyz]

omit [DecidableEq A] in
/-- For `t > 0`, the zeta matrix `ζ_t` of `M` is the weighted zeta matrix of `π^t`. The entry
is `0` off the prefix order because `π(y | x) = 0` there and `0^t = 0`. -/
theorem zeta_eq_weightedZeta {t : ℝ} (ht : 0 < t) :
    p.zeta (N := N) t = Text.weightedZeta (p.probPow t) := by
  ext x y
  rw [p.zeta_apply ht]
  unfold Text.weightedZeta
  split_ifs with h
  · rfl
  · rw [p.prob_of_not_le h, Real.zero_rpow ht.ne']

/-- **The formula of Corollary 3.9.** `zetaInverse t x y` is `1` if `y = x`, `-π(y | x)^t` if
`y` adds one symbol to `x` (written `x ⋖ y`), and `0` otherwise. -/
noncomputable def zetaInverse (t : ℝ) : Matrix (Text A N) (Text A N) ℝ :=
  open scoped Classical in
  fun x y => if y = x then 1 else if x ⋖ y then -p.prob y x ^ t else 0

/-- The formula of Corollary 3.9 is `δ - C_w` for the weight `w = π^t`. -/
theorem zetaInverse_eq_one_sub (t : ℝ) :
    p.zetaInverse (N := N) t = 1 - Text.coverMatrix (p.probPow t) := by
  ext x y
  rw [Text.one_sub_coverMatrix_apply]
  rfl

/-- **`ζ_t ζ_t⁻¹ = δ`** for `t > 0`. -/
theorem zeta_mul_zetaInverse {t : ℝ} (ht : 0 < t) :
    p.zeta (N := N) t * p.zetaInverse t = 1 := by
  rw [p.zeta_eq_weightedZeta ht, p.zetaInverse_eq_one_sub]
  exact Text.weightedZeta_mul_one_sub_coverMatrix (p.isChainMultiplicative_probPow t)

/-- **`ζ_t⁻¹ ζ_t = δ`** for `t > 0`. -/
theorem zetaInverse_mul_zeta {t : ℝ} (ht : 0 < t) :
    p.zetaInverse (N := N) t * p.zeta t = 1 :=
  mul_eq_one_comm.1 (p.zeta_mul_zetaInverse ht)

/-- `ζ_t` as a unit of the matrix ring, with inverse the formula of Corollary 3.9. -/
noncomputable def zetaUnit {t : ℝ} (ht : 0 < t) : (Matrix (Text A N) (Text A N) ℝ)ˣ :=
  ⟨_, _, p.zeta_mul_zetaInverse ht, p.zetaInverse_mul_zeta ht⟩

/-- **Proposition 3.6, first claim.** For any `t > 0`, the matrix `ζ_t` is invertible. -/
theorem isUnit_zeta {t : ℝ} (ht : 0 < t) : IsUnit (p.zeta (N := N) t) :=
  ⟨p.zetaUnit ht, rfl⟩

/-- **`M` has Möbius inversion** (Definition 3.1) for the size `‖-‖_t`, `t > 0`. This is
Proposition 3.6 in the language of `VCategory`. -/
theorem hasMobiusInversion {t : ℝ} (ht : 0 < t) :
    (p.lawvereCategory : VCategory LawvereBase (Text A N)).HasMobiusInversion (expSize t) :=
  p.isUnit_zeta ht

/-- The matrix inverse of `ζ_t` is the formula of Corollary 3.9, for `t > 0`. -/
theorem inverse_zeta_eq_zetaInverse {t : ℝ} (ht : 0 < t) :
    Ring.inverse (p.zeta (N := N) t) = p.zetaInverse t :=
  Ring.inverse_unit (p.zetaUnit ht)

/-- **The Möbius function of `M` is the formula of Corollary 3.9**, for `t > 0`. The core
defines `VCategory.mobius` as `Ring.inverse` of the zeta matrix. -/
theorem mobius_eq_zetaInverse {t : ℝ} (ht : 0 < t) :
    (p.lawvereCategory : VCategory LawvereBase (Text A N)).mobius (expSize t) =
      p.zetaInverse t :=
  p.inverse_zeta_eq_zetaInverse ht

/-- **Corollary 3.9, as stated in the paper.** For `t > 0` and texts `x, y`,
`ζ_t⁻¹(x, y)` is `-π(y | x)^t` if `y ∈ L_x^(1)` (a one-symbol extension of `x`), `1` if
`y = x`, and `0` otherwise. -/
theorem inverse_zeta_apply {t : ℝ} (ht : 0 < t) (x y : Text A N) :
    Ring.inverse (p.zeta t) x y =
      open scoped Classical in
      if y ∈ x.children then -p.prob y x ^ t else if y = x then 1 else 0 := by
  rw [p.inverse_zeta_eq_zetaInverse ht, zetaInverse]
  by_cases hyx : y = x
  · subst hyx
    simp [Text.mem_children]
  · by_cases hcov : x ⋖ y <;> simp [hyx, hcov, Text.mem_children]

/-- **Corollary 3.8.** For `t > 0`, `ζ_t⁻¹(x, y) = π(y | x)^t ζ_L⁻¹(x, y)`: the Möbius
function of `M` is the poset Möbius function of `L`, weighted by `π^t`. -/
theorem inverse_zeta_eq_mul_inverse_posetZeta {t : ℝ} (ht : 0 < t) (x y : Text A N) :
    Ring.inverse (p.zeta t) x y = p.prob y x ^ t * Ring.inverse Text.posetZeta x y := by
  rw [p.inverse_zeta_eq_zetaInverse ht, Text.inverse_posetZeta, Matrix.of_apply, zetaInverse,
    Text.posetMobius]
  by_cases hyx : y = x
  · subst hyx
    simp
  · by_cases hcov : x ⋖ y <;> simp [hyx, hcov]

end LanguageModel

end TextMagnitude
