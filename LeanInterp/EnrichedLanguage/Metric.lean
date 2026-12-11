import LeanInterp.EnrichedLanguage.CartesianClosure
import Mathlib.Algebra.Tropical.Basic

/-!
# The metric interpretation (Section 5)

Apply `-ln : [0, 1] → [0, ∞]` to every hom. The syntax category `L` becomes the generalized
metric space `M` with `d(x, y) = -ln L(x, y)`. The shared file
`LeanInterp/Common/LawvereMetric.lean` has `-ln` as a bijection and the log-ratio distance.
This file shows that the whole semantic construction of Sections 3 and 4 goes through `-ln`:

* the internal hom becomes truncated subtraction: `-ln [a, b] = (-ln b) - (-ln a)`;
* a copresheaf `f` becomes a contraction `u = -ln f`, with `u y - u x ≤ d(x, y)`;
* the hom `Ĉ(f, g)` becomes the log-ratio distance `sup_c (v c - u c)`;
* weighted products and coproducts become `max {u c - w₁, v c - w₂}` and
  `min {u c + w₁, v c + w₂}` (Theorem 5);
* the coproduct with trivial weights is a commutative monoid on which `[0, ∞]` acts by adding
  (Theorem 6), and `(min, +)` is the tropical semiring of Definition 14.

Main declarations: `nl_ihom`, `categoryMetric`, `isCopresheaf_iff_contraction`,
`nl_funHom` (Equation 11 in `M`), `nl_weightedProduct` and `nl_weightedCoproduct`
(Theorem 5), `tropicalSmul` with its module laws (Theorem 6).
-/

noncomputable section

open scoped unitInterval ENNReal
open TextMagnitude (VCategory)

namespace EnrichedLanguage

variable {Obj : Type*}

/-- `-ln a ∈ [0, ∞]` for `a ∈ [0, 1]`. -/
def nl (a : I) : ℝ≥0∞ := LeanInterp.negLog a

/-- `-ln` reverses the order exactly: `-ln a ≤ -ln b` iff `b ≤ a`. -/
theorem nl_le_nl_iff {a b : I} : nl a ≤ nl b ↔ b ≤ a :=
  ⟨fun h => LeanInterp.le_of_negLog_le_negLog (unitInterval.nonneg _) (unitInterval.le_one _)
    (unitInterval.nonneg _) (unitInterval.le_one _) h,
   fun h => LeanInterp.negLog_le_negLog (unitInterval.nonneg _) h⟩

@[simp] theorem nl_one : nl 1 = 0 := LeanInterp.negLog_one
@[simp] theorem nl_zero : nl 0 = ⊤ := LeanInterp.negLog_zero

/-- `-ln` turns products into sums (Section 5). -/
theorem nl_mul (a b : I) : nl (a * b) = nl a + nl b :=
  LeanInterp.negLog_mul (unitInterval.nonneg _) (unitInterval.le_one _) (unitInterval.nonneg _)
    (unitInterval.le_one _)

/-- `-ln a` is finite when `a > 0`. -/
theorem nl_ne_top {a : I} (ha : 0 < (a : ℝ)) : nl a ≠ ⊤ := by
  rw [nl, LeanInterp.negLog_of_pos ha]
  exact ENNReal.ofReal_ne_top

/-- **The internal hom becomes truncated subtraction** (Section 5):
`-ln [a, b] = (-ln b) - (-ln a)`, which is the paper's `max {(-ln b) - (-ln a), 0}`. -/
theorem nl_ihom (a b : I) : nl (ihom a b) = nl b - nl a := by
  by_cases hab : a ≤ b
  · rw [ihom_eq_one_iff.2 hab, nl_one]
    exact (tsub_eq_zero_of_le (nl_le_nl_iff.2 hab)).symm
  · have hba : (b : ℝ) < a := not_le.1 hab
    have ha : 0 < (a : ℝ) := lt_of_le_of_lt (unitInterval.nonneg b) hba
    have hihom : (ihom a b : ℝ) = b / a := by
      change LeanInterp.internalHom a b = _
      simp [LeanInterp.internalHom, hba]
    rcases (unitInterval.nonneg b).eq_or_lt with hb | hb
    · have hb0 : b = 0 := Subtype.ext hb.symm
      subst hb0
      have : ihom a 0 = 0 := Subtype.ext (by rw [hihom]; simp)
      rw [this, nl_zero, ENNReal.top_sub (nl_ne_top ha)]
    · have hdiv : 0 < (b : ℝ) / a := div_pos hb ha
      have hlog : 0 ≤ -Real.log (a : ℝ) := neg_nonneg.2 (Real.log_nonpos
        (unitInterval.nonneg a) (unitInterval.le_one a))
      rw [nl, hihom, LeanInterp.negLog_of_pos hdiv, nl, nl, LeanInterp.negLog_of_pos ha,
        LeanInterp.negLog_of_pos hb, ← ENNReal.ofReal_sub _ hlog, Real.log_div hb.ne' ha.ne']
      congr 1
      ring

/-- **`-ln` as an order isomorphism** `[0, 1] ≃ [0, ∞]` with the reversed order. -/
def nlOrderIso : I ≃o ℝ≥0∞ᵒᵈ where
  toEquiv := LeanInterp.negLogEquiv.trans OrderDual.toDual
  map_rel_iff' {a b} := by
    change OrderDual.toDual (nl a) ≤ OrderDual.toDual (nl b) ↔ a ≤ b
    rw [OrderDual.toDual_le_toDual, nl_le_nl_iff]

/-- `-ln` sends an infimum to a supremum. -/
theorem nl_iInf {ι : Sort*} (f : ι → I) : nl (⨅ i, f i) = ⨆ i, nl (f i) := by
  have := nlOrderIso.map_iInf f
  exact congrArg OrderDual.ofDual this

/-- `-ln` sends a minimum to a maximum. -/
theorem nl_min (a b : I) : nl (min a b) = max (nl a) (nl b) := by
  have := nlOrderIso.map_inf a b
  exact congrArg OrderDual.ofDual this

/-- `-ln` sends a maximum to a minimum. -/
theorem nl_max (a b : I) : nl (max a b) = min (nl a) (nl b) := by
  have := nlOrderIso.map_sup a b
  exact congrArg OrderDual.ofDual this

/-! ### The metric `M` and the contractions on it -/

/-- **The metric space `M`** of a `[0, 1]`-category (Section 5): `d(x, y) = -ln C(x, y)`. -/
def categoryMetric (C : VCategory I Obj) : LeanInterp.LawvereMetric Obj where
  dist x y := nl (C.hom x y)
  dist_self x := by rw [VCategory_hom_self, nl_one]
  triangle x y z := by
    have h := nl_le_nl_iff.2 (C.hom_mul_hom_le x y z)
    rw [nl_mul, add_comm] at h
    exact h

/-- **A contraction** `u : M → [0, ∞]` (Section 5): `u y - u x ≤ d(x, y)`. These are the
copresheaves of `M`. -/
def IsContraction (d : LeanInterp.LawvereMetric Obj) (u : Obj → ℝ≥0∞) : Prop :=
  ∀ x y, u y - u x ≤ d.dist x y

/-- **Copresheaves of `L` are contractions of `M`** (Section 5). Under `-ln`, the condition
`C(x, y) ≤ [f x, f y]` becomes `u y - u x ≤ d(x, y)` for `u = -ln f`. -/
theorem isContraction_iff (C : VCategory I Obj) (f : Obj → I) :
    (∀ x y, C.hom x y ≤ ihom (f x) (f y)) ↔
      IsContraction (categoryMetric C) (fun x => nl (f x)) := by
  refine forall_congr' fun x => forall_congr' fun y => ?_
  rw [← nl_le_nl_iff, nl_ihom]
  rfl

/-- **Equation 11 in `M`.** `-ln Ĉ(f, g) = sup_c (v c - u c)`, the log-ratio distance from
`u = -ln f` to `v = -ln g`. -/
theorem nl_funHom (f g : Obj → I) :
    nl (funHom f g) = LeanInterp.logRatioDistance.dist (fun c => nl (f c)) (fun c => nl (g c)) := by
  rw [funHom, nl_iInf]
  exact iSup_congr fun c => nl_ihom _ _

/-- The representable `h^x` becomes the distance function `d(x, -)`. -/
theorem nl_representable (C : VCategory I Obj) (x c : Obj) :
    nl (representable C x c) = (categoryMetric C).dist x c := rfl

/-- **The Yoneda lemma in `M`** (Section 5): the distance from `d(x, -)` to `d(y, -)` is
`d(y, x)`. It follows from Theorem 1 through `-ln`. The shared proof of the same statement is
`LeanInterp.LawvereMetric.logRatioDistance_yoneda`. -/
theorem logRatioDistance_representable (C : VCategory I Obj) (x y : Obj) :
    LeanInterp.logRatioDistance.dist (fun c => nl (representable C x c))
      (fun c => nl (representable C y c)) = (categoryMetric C).dist y x := by
  rw [← nl_funHom, yoneda_hom]
  rfl

/-! ### Theorem 5: weighted products and coproducts in `M` -/

/-- **Theorem 5, product.** `-ln ((w₁, f) × (w₂, g))(c) = max {u c - a₁, v c - a₂}`, where
`u = -ln f`, `v = -ln g`, `a₁ = -ln w₁` and `a₂ = -ln w₂`. The paper's extra `, 0` is automatic
for truncated subtraction. -/
theorem nl_weightedProduct {C : VCategory I Obj} (w₁ : I) (f : Copresheaf C) (w₂ : I)
    (g : Copresheaf C) (c : Obj) :
    nl (weightedProduct w₁ f w₂ g c) = max (nl (f c) - nl w₁) (nl (g c) - nl w₂) := by
  rw [weightedProduct_apply, nl_min, nl_ihom, nl_ihom]

/-- **Theorem 5, coproduct.** `-ln ((w₁, f) ⊔ (w₂, g))(c) = min {u c + a₁, v c + a₂}`. -/
theorem nl_weightedCoproduct {C : VCategory I Obj} (w₁ : I) (f : Copresheaf C) (w₂ : I)
    (g : Copresheaf C) (c : Obj) :
    nl (weightedCoproduct w₁ f w₂ g c) = min (nl (f c) + nl w₁) (nl (g c) + nl w₂) := by
  rw [weightedCoproduct_apply, nl_max, nl_mul, nl_mul, add_comm (nl w₁), add_comm (nl w₂)]

/-! ### Theorem 6: the tropical module structure -/

/-- **Definition 14, as in Mathlib.** `([0, ∞], min, +)` is the semi-tropical semiring. -/
example : CommSemiring (MinTropical ℝ≥0∞) := inferInstance

/-- **The coproduct of contractions with trivial weights** is the pointwise minimum
`(u ⊕ v)(x) = min {u x, v x}` (Theorem 6). -/
def tropicalAdd (u v : Obj → ℝ≥0∞) : Obj → ℝ≥0∞ := fun x => min (u x) (v x)

/-- **The action of a scalar** `s ∈ [0, ∞]`: `(s ⊙ u)(x) = u x + s` (Theorem 6). -/
def tropicalSmul (s : ℝ≥0∞) (u : Obj → ℝ≥0∞) : Obj → ℝ≥0∞ := fun x => u x + s

/-- The constant function `∞` is the unit of the monoid. -/
def tropicalZero : Obj → ℝ≥0∞ := fun _ => ⊤

variable {d : LeanInterp.LawvereMetric Obj}

/-- Tropical sums of contractions are contractions. -/
theorem IsContraction.tropicalAdd {u v : Obj → ℝ≥0∞} (hu : IsContraction d u)
    (hv : IsContraction d v) : IsContraction d (tropicalAdd u v) := fun x y => by
  rw [tsub_le_iff_right]
  unfold EnrichedLanguage.tropicalAdd
  rcases min_choice (u x) (v x) with h | h <;> rw [h]
  · exact (min_le_left _ _).trans (tsub_le_iff_right.1 (hu x y))
  · exact (min_le_right _ _).trans (tsub_le_iff_right.1 (hv x y))

/-- Scalar multiples of contractions are contractions. -/
theorem IsContraction.tropicalSmul (s : ℝ≥0∞) {u : Obj → ℝ≥0∞} (hu : IsContraction d u) :
    IsContraction d (tropicalSmul s u) := fun x y => by
  rw [tsub_le_iff_right]
  have := tsub_le_iff_right.1 (hu x y)
  unfold EnrichedLanguage.tropicalSmul
  calc u y + s ≤ (d.dist x y + u x) + s := add_le_add_left this s
    _ = d.dist x y + (u x + s) := add_assoc _ _ _

/-- The constant `∞` is a contraction. -/
theorem isContraction_tropicalZero : IsContraction d (tropicalZero : Obj → ℝ≥0∞) :=
  fun _ _ => by simp [tropicalZero]

/-- **Theorem 6, commutative monoid.** The sum is commutative and associative, with unit `∞`. -/
theorem tropicalAdd_comm (u v : Obj → ℝ≥0∞) : tropicalAdd u v = tropicalAdd v u :=
  funext fun _ => min_comm _ _

theorem tropicalAdd_assoc (u v w : Obj → ℝ≥0∞) :
    tropicalAdd (tropicalAdd u v) w = tropicalAdd u (tropicalAdd v w) :=
  funext fun _ => min_assoc _ _ _

theorem tropicalAdd_zero (u : Obj → ℝ≥0∞) : tropicalAdd u tropicalZero = u :=
  funext fun _ => by simp [EnrichedLanguage.tropicalAdd, tropicalZero]

/-- **Theorem 6, module laws.** `(s₁ ⊕ s₂) ⊙ u = (s₁ ⊙ u) ⊕ (s₂ ⊙ u)`. -/
theorem tropicalSmul_min (s₁ s₂ : ℝ≥0∞) (u : Obj → ℝ≥0∞) :
    tropicalSmul (min s₁ s₂) u = tropicalAdd (tropicalSmul s₁ u) (tropicalSmul s₂ u) :=
  funext fun x => by
    simp only [EnrichedLanguage.tropicalSmul, EnrichedLanguage.tropicalAdd]
    rcases le_total s₁ s₂ with h | h
    · rw [min_eq_left h, min_eq_left (add_le_add_right h _)]
    · rw [min_eq_right h, min_eq_right (add_le_add_right h _)]

/-- `(s₁ ⊙ s₂) ⊙ u = s₁ ⊙ (s₂ ⊙ u)`, where `⊙` on scalars is addition. -/
theorem tropicalSmul_add (s₁ s₂ : ℝ≥0∞) (u : Obj → ℝ≥0∞) :
    tropicalSmul (s₁ + s₂) u = tropicalSmul s₁ (tropicalSmul s₂ u) :=
  funext fun x => by
    simp only [EnrichedLanguage.tropicalSmul]
    rw [add_assoc, add_comm s₂ s₁]

/-- `s ⊙ (u ⊕ v) = (s ⊙ u) ⊕ (s ⊙ v)`. -/
theorem tropicalSmul_tropicalAdd (s : ℝ≥0∞) (u v : Obj → ℝ≥0∞) :
    tropicalSmul s (tropicalAdd u v) = tropicalAdd (tropicalSmul s u) (tropicalSmul s v) :=
  funext fun x => by
    simp only [EnrichedLanguage.tropicalSmul, EnrichedLanguage.tropicalAdd]
    rcases le_total (u x) (v x) with h | h
    · rw [min_eq_left h, min_eq_left (add_le_add_left h _)]
    · rw [min_eq_right h, min_eq_right (add_le_add_left h _)]

/-- The scalar `0` (the unit of `⊙`) acts trivially. -/
theorem tropicalSmul_zero (u : Obj → ℝ≥0∞) : tropicalSmul 0 u = u :=
  funext fun _ => add_zero _

/-- **Theorem 6 in `L̂`.** The coproduct with weights `w₁ = w₂ = 1` of two copresheaves is the
pointwise maximum, the image of `tropicalAdd` under `-ln`. -/
theorem nl_coproduct_trivial {C : VCategory I Obj} (f g : Copresheaf C) (c : Obj) :
    nl (weightedCoproduct 1 f 1 g c) = tropicalAdd (fun x => nl (f x)) (fun x => nl (g x)) c := by
  rw [nl_weightedCoproduct, nl_one, add_zero, add_zero]
  rfl

end EnrichedLanguage
