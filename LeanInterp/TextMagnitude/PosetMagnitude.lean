import LeanInterp.TextMagnitude.Mobius
import LeanInterp.TextMagnitude.Counting
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Magnitude of posets (Section 3.2, Examples 3.3 and 3.4)

A poset is a category enriched over the truth values `{false ≤ true}`, with `∧` as the
monoidal product. The hom-object `P(s, u)` is `true` when `s ≤ u`. With the size function
`‖true‖ = 1`, `‖false‖ = 0`, its zeta matrix is the classical zeta function of the poset:
`1` on comparable pairs and `0` elsewhere (Section 3.2). Its inverse is the Möbius function.

For the poset `L` of texts, this file checks three things.

* The Möbius function `μ_L` of `Mobius.lean` agrees with Mathlib's `IncidenceAlgebra.mu`,
  which is defined by the paper's recursion `μ(s, u) = -∑_{s ≤ t < u} μ(s, t)`.
* The magnitude of `L` is `#ob(L) - ∑_{x ∈ ob(L) \ T(⊥)} #L_x^(1)` (the middle line of
  Example 3.4).
* With the counting identities of `Counting.lean`, this is `1` (Example 3.4).

Main declarations:

* `TruthValue`, `truthSize`, `posetCategory`: the truth-value enrichment of Section 3.2.
* `posetCategory_zeta`: the enriched zeta matrix is the poset zeta function.
* `Text.mu_eq_posetMobius`, `Text.posetMobius_recursion`: `μ_L` is Mathlib's Möbius function
  and satisfies the paper's recursion.
* `Text.magnitude_posetCategory_eq_card_sub`, `Text.magnitude_posetCategory`: Example 3.4.
-/

namespace TextMagnitude

open Finset

/-! ### Posets as categories enriched over truth values -/

/-- **The truth values** `2 = {true, false}` of Section 3.2, ordered by `false ≤ true`. The
monoidal product is `∧` (written `*`) and the unit is `true`. -/
def TruthValue : Type := Bool

namespace TruthValue

/-- A Boolean, seen as a truth value. -/
def ofBool (b : Bool) : TruthValue := b

/-- The Boolean that a truth value stands for. -/
def toBool (v : TruthValue) : Bool := v

/-- The monoidal structure on truth values: `v * w = v ∧ w`, unit `true`. -/
instance : CommMonoid TruthValue where
  mul v w := ofBool (toBool v && toBool w)
  one := ofBool true
  mul_assoc u v w := Bool.and_assoc u v w
  one_mul v := Bool.true_and v
  mul_one v := Bool.and_true v
  mul_comm v w := Bool.and_comm v w

/-- The order `false ≤ true` on truth values. -/
instance : PartialOrder TruthValue := inferInstanceAs (PartialOrder Bool)

/-- **Truth values form a commutative monoidal preorder** (Definition 2.11): `∧` is
monotone. -/
instance : IsOrderedMonoid TruthValue where
  mul_le_mul_left v w h u := by
    revert h
    change toBool v ≤ toBool w → (toBool v && toBool u) ≤ (toBool w && toBool u)
    cases toBool v <;> cases toBool w <;> cases toBool u <;> decide

/-- The unit of the monoidal product is `true`. -/
theorem one_eq : (1 : TruthValue) = ofBool true := rfl

/-- The monoidal product is "and". -/
theorem mul_eq (v w : TruthValue) : v * w = ofBool (toBool v && toBool w) := rfl

end TruthValue

/-- **The size function `‖true‖ = 1`, `‖false‖ = 0`** on truth values (Section 3.2), with
values in any semiring `R`. The paper takes `R = ℤ`. -/
def truthSize (R : Type*) [Semiring R] : SizeFunction TruthValue R where
  toFun v := if TruthValue.toBool v then 1 else 0
  map_one' := rfl
  map_mul' v w := by
    change (if (TruthValue.toBool v && TruthValue.toBool w) then (1 : R) else 0) = _
    cases TruthValue.toBool v <;> cases TruthValue.toBool w <;> simp
  map_iso v w hvw hwv := by rw [le_antisymm hvw hwv]

/-- **A poset is a category enriched over truth values** (Section 3.2). The hom-object
`P(s, u)` is `true` exactly when `s ≤ u`. The identity and composition axioms of Definition
2.14 are reflexivity and transitivity. -/
def posetCategory (P : Type*) [PartialOrder P] [DecidableLE P] : VCategory TruthValue P where
  hom s u := TruthValue.ofBool (decide (s ≤ u))
  one_le_hom_self s := by
    change true ≤ decide (s ≤ s)
    simp
  hom_mul_hom_le s t u := by
    change (decide (t ≤ u) && decide (s ≤ t)) ≤ decide (s ≤ u)
    by_cases hst : s ≤ t
    · by_cases htu : t ≤ u
      · simp [hst.trans htu]
      · simp [htu]
    · simp [hst]

/-- **The enriched zeta function of a poset is its classical zeta function** (Section 3.2):
`ζ_P(s, u) = ‖P(s, u)‖ = 1` if `s ≤ u`, and `0` otherwise. -/
theorem posetCategory_zeta_apply {P : Type*} [PartialOrder P] [DecidableLE P] {R : Type*}
    [Semiring R] (s u : P) :
    (posetCategory P).zeta (truthSize R) s u = if s ≤ u then 1 else 0 := by
  change (if decide (s ≤ u) then (1 : R) else 0) = _
  simp

/-- The enriched zeta function also agrees with Mathlib's zeta function in the incidence
algebra of a locally finite poset. -/
theorem posetCategory_zeta_eq_incidence {P : Type*} [PartialOrder P] [DecidableLE P]
    [LocallyFiniteOrder P] {R : Type*} [Ring R] (s u : P) :
    (posetCategory P).zeta (truthSize R) s u = IncidenceAlgebra.zeta R s u := by
  rw [posetCategory_zeta_apply, IncidenceAlgebra.zeta_apply]

namespace Text

variable {A : Type*} [Finite A] [DecidableEq A] {N : ℕ}

omit [Finite A] in
/-- The entries of `ζ_L`: `1` if `x ≤ y`, else `0`. -/
theorem posetZeta_apply (x y : Text A N) : posetZeta x y = if x ≤ y then 1 else 0 := by
  rw [posetZeta, weightedZeta]
  by_cases h : x ≤ y <;> simp [h]

omit [Finite A] in
/-- For the poset `L` of texts, the enriched zeta matrix over `ℝ` is `ζ_L`. -/
theorem posetCategory_zeta :
    (posetCategory (Text A N)).zeta (truthSize ℝ) = posetZeta := by
  ext x y
  rw [posetCategory_zeta_apply, posetZeta_apply]

/-! ### Agreement with Mathlib's Möbius function -/

/-- **`L` is locally finite** (Section 3.2): it is finite, so every interval is finite. -/
noncomputable instance : LocallyFiniteOrder (Text A N) :=
  open scoped Classical in Fintype.toLocallyFiniteOrder

/-- The matrix `x, y ↦ μ(x, y)` of Mathlib's Möbius function is a left inverse of `ζ_L`. This
is Mathlib's `μ * ζ = δ`, with the convolution sum over `[x, y]` widened to all texts. -/
theorem mu_matrix_mul_posetZeta :
    Matrix.of (fun x y : Text A N => IncidenceAlgebra.mu ℝ x y) * posetZeta = 1 := by
  ext x y
  have h := congrArg (fun f : IncidenceAlgebra ℝ (Text A N) => f x y)
    (IncidenceAlgebra.mu_mul_zeta ℝ (Text A N))
  simp only [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply,
    IncidenceAlgebra.zeta_apply] at h
  rw [Matrix.mul_apply, Matrix.one_apply, ← h]
  simp only [Matrix.of_apply, posetZeta_apply]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
  rw [Finset.mem_Icc, not_and_or] at hz
  rcases hz with hxz | hzy
  · rw [IncidenceAlgebra.apply_eq_zero_of_not_le hxz, zero_mul]
  · rw [ite_eq_right hzy, mul_zero]

/-- `μ_L` is a right inverse of `ζ_L`. -/
theorem posetZeta_mul_posetMobius :
    (posetZeta : Matrix (Text A N) (Text A N) ℝ) * Matrix.of posetMobius = 1 := by
  rw [← inverse_posetZeta, posetZeta, inverse_weightedZeta isChainMultiplicative_one]
  exact weightedZeta_mul_one_sub_coverMatrix isChainMultiplicative_one

/-- **`μ_L` is Mathlib's Möbius function** (Section 3.2, Example 3.3). Mathlib defines
`IncidenceAlgebra.mu` by the paper's recursion. It is a left inverse of `ζ_L`, and `μ_L` is a
right inverse, so the two agree. -/
theorem mu_eq_posetMobius (x y : Text A N) : IncidenceAlgebra.mu ℝ x y = posetMobius x y := by
  have h := left_inv_eq_right_inv (mu_matrix_mul_posetZeta (A := A) (N := N))
    posetZeta_mul_posetMobius
  exact congrFun (congrFun h x) y

/-- **The recursion of Section 3.2** for the poset of texts: `μ_L(x, x) = 1` and
`μ_L(x, y) = -∑_{x ≤ z < y} μ_L(x, z)` for `x ≠ y`. (When `x ≰ y` the interval is empty and
the sum is `0`, which is the paper's third case.) -/
theorem posetMobius_recursion (x y : Text A N) :
    posetMobius x y = if x = y then 1 else -∑ z ∈ Finset.Ico x y, posetMobius x z := by
  simp_rw [← mu_eq_posetMobius]
  exact IncidenceAlgebra.mu_apply x y

/-! ### The magnitude of `L` (Example 3.4) -/

/-- A text has `#L_x^(1)` one-symbol extensions, so the row of `x` in `μ_L` sums to
`1 - #L_x^(1)`. -/
theorem sum_posetMobius_row (x : Text A N) :
    ∑ y, posetMobius x y = 1 - (#x.children : ℝ) := by
  have hcover : ∑ y, coverMatrix (fun _ _ => (1 : ℝ)) x y = (#x.children : ℝ) := by
    rw [children, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold coverMatrix
    split_ifs <;> simp
  have hrow : Matrix.of (posetMobius (A := A) (N := N)) = 1 - coverMatrix fun _ _ => 1 := by
    rw [← inverse_posetZeta, posetZeta, inverse_weightedZeta isChainMultiplicative_one]
  simp only [← Matrix.of_apply (f := posetMobius) x, hrow, Matrix.sub_apply,
    Finset.sum_sub_distrib, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    hcover]

/-- **The magnitude of `L` is the sum of `μ_L`** (Equation 7 with Section 3.2's size
function). -/
theorem magnitude_posetCategory_eq_sum :
    (posetCategory (Text A N)).magnitude (truthSize ℝ) =
      ∑ x : Text A N, ∑ y, posetMobius x y := by
  change ∑ x, ∑ y, Ring.inverse ((posetCategory (Text A N)).zeta (truthSize ℝ)) x y = _
  rw [posetCategory_zeta, inverse_posetZeta]
  rfl

/-- **Example 3.4, middle line.** `Mag(L) = #ob(L) - ∑_{x ∈ ob(L) \ T(⊥)} #L_x^(1)`: the
diagonal contributes `μ_L(x, x) = 1` for every text, and each one-symbol step `x ⋖ xa`
contributes `-1`. Terminal texts have no such steps. -/
theorem magnitude_posetCategory_eq_card_sub :
    (posetCategory (Text A N)).magnitude (truthSize ℝ) =
      Fintype.card (Text A N) - ∑ x ∈ (nonterminal : Finset (Text A N)), (#x.children : ℝ) := by
  rw [magnitude_posetCategory_eq_sum]
  simp only [sum_posetMobius_row, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  congr 1
  refine (Finset.sum_filter_of_ne ?_).symm
  intro x _ hne hterm
  rw [children_eq_empty hterm, Finset.card_empty, Nat.cast_zero] at hne
  exact hne rfl

omit [DecidableEq A] in
/-- A non-terminal text has `#A + 1` one-symbol extensions, one for each `a ∈ A ∪ {†}`. -/
theorem card_children [Fintype A] {x : Text A N} (hx : ¬ x.IsTerminal) :
    #x.children = Fintype.card A + 1 := by
  classical
  obtain ⟨hfin, hlen⟩ := not_isTerminal_iff.1 hx
  rw [children_eq_image x hfin hlen, Finset.card_image_of_injective _ extend_injective,
    Finset.card_univ, Fintype.card_option]

/-- **Example 3.4. The magnitude of the poset `L` is `1`.** The paper computes
`Mag(L) = #ob(L) - #(ob(L) \ T(⊥)) (#A + 1)` and evaluates both counts. We assume `N ≥ 1`;
for `N = 0` there are no texts and the magnitude is `0`. -/
theorem magnitude_posetCategory (hN : 1 ≤ N) :
    (posetCategory (Text A N)).magnitude (truthSize ℝ) = 1 := by
  have := Fintype.ofFinite A
  have hchildren : ∀ x ∈ (nonterminal : Finset (Text A N)),
      (#x.children : ℝ) = ((Fintype.card A + 1 : ℕ) : ℝ) := fun x hx => by
    rw [card_children (mem_nonterminal.1 hx)]
  rw [magnitude_posetCategory_eq_card_sub, Finset.sum_congr rfl hchildren, Finset.sum_const,
    nsmul_eq_mul, card_text_eq_card_nonterminal_mul_add_one hN]
  push_cast
  ring

end Text

end TextMagnitude
