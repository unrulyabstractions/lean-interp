import LeanInterp.EnrichedLanguage.Copresheaf

/-!
# Weighted products and coproducts of copresheaves (Sections 4.1 to 4.3)

In enriched category theory a limit has weights. A **weighted limit** of a family `F j` with
weights `w j` is an object `P` with `Ĉ(Z, P) = [0,1]^J(W, Ĉ(Z, F))` for every `Z`
(Definition 9, Equation 15). When the indexing category `J` is discrete, the right side is the
infimum over `j` of `[w j, Ĉ(Z, F j)]`. A **weighted colimit** has
`Ĉ(P, Z) = inf_j [w j, Ĉ(F j, Z)]` (Equation 16).

The paper treats two indices. We prove the statements for an arbitrary discrete index `ι` and
then read off the binary case.

* The weighted limit is `c ↦ inf_j [w j, F j c]`. For two copresheaves this is
  `min {f c / w₁, g c / w₂, 1}` (Theorem 2). It behaves like a weighted "and".
* The weighted colimit is `c ↦ sup_j w j · F j c`. For two copresheaves this is
  `max {w₁ f c, w₂ g c}` (Theorem 3). It behaves like a weighted "or".
* With weights `1`, the limit is the pointwise minimum and `Ĉ(h, f × g) = Ĉ(h, f) × Ĉ(h, g)`
  (Lemma 4).

Main declarations: `IsWeightedLimit`, `IsWeightedColimit` (Definition 9), `weightedLimit`,
`weightedColimit` with their universal properties, `weightedProduct` (Definition 10) and
`weightedCoproduct` (Definition 11), `weightedProduct_apply` (Theorem 2),
`weightedCoproduct_apply` (Theorem 3), `product_hom` (Lemma 4), and uniqueness of weighted
limits and colimits.
-/

noncomputable section

open scoped unitInterval
open TextMagnitude (VCategory)

namespace EnrichedLanguage

variable {Obj ι : Type*} {C : VCategory I Obj}

/-! ### Facts about `[0, 1]` that the proofs need -/

/-- Multiplication by `x` is left adjoint to `[x, -]`. -/
theorem gc_mul (x : I) : GaloisConnection (fun a : I => x * a) (ihom x) := fun a b => by
  change x * a ≤ b ↔ a ≤ ihom x b
  rw [mul_comm]
  exact mul_le_iff_le_ihom

/-- `[a, [b, c]] = [b, [a, c]]`. -/
theorem ihom_comm (a b c : I) : ihom a (ihom b c) = ihom b (ihom a c) := by
  rw [← ihom_mul, ← ihom_mul, mul_comm]

/-- **A product distributes over a supremum.** Multiplication is a left adjoint. -/
theorem mul_iSup (x : I) (f : ι → I) : x * ⨆ i, f i = ⨆ i, x * f i :=
  (gc_mul x).l_iSup

/-- **The internal hom turns a supremum in its first argument into an infimum.** -/
theorem ihom_iSup_left (f : ι → I) (b : I) : ihom (⨆ i, f i) b = ⨅ i, ihom (f i) b :=
  eq_of_forall_le_iff fun x => by
    rw [← mul_le_iff_le_ihom, le_iInf_iff, mul_iSup, iSup_le_iff]
    exact forall_congr' fun i => mul_le_iff_le_ihom.symm.symm.trans (by rfl)

/-! ### Weighted limits and colimits (Definition 9) -/

/-- **Definition 9, limit.** `P` is the **weighted limit** of the family `F` with weights `w`
when `Ĉ(Z, P) = inf_j [w j, Ĉ(Z, F j)]` for every copresheaf `Z`. -/
def IsWeightedLimit (w : ι → I) (F : ι → Copresheaf C) (P : Copresheaf C) : Prop :=
  ∀ Z : Copresheaf C, funHom Z P = ⨅ j, ihom (w j) (funHom Z (F j))

/-- **Definition 9, colimit.** `P` is the **weighted colimit** of `F` with weights `w` when
`Ĉ(P, Z) = inf_j [w j, Ĉ(F j, Z)]` for every copresheaf `Z`. -/
def IsWeightedColimit (w : ι → I) (F : ι → Copresheaf C) (P : Copresheaf C) : Prop :=
  ∀ Z : Copresheaf C, funHom P Z = ⨅ j, ihom (w j) (funHom (F j) Z)

/-- **The weighted limit as a copresheaf** (Theorem 2, in general): `c ↦ inf_j [w j, F j c]`. -/
def weightedLimit (w : ι → I) (F : ι → Copresheaf C) : Copresheaf C :=
  Copresheaf.ofMulLe (fun c => ⨅ j, ihom (w j) (F j c)) fun c d => by
    refine le_iInf fun j => mul_le_iff_le_ihom.1 ?_
    calc (C.hom c d * ⨅ j, ihom (w j) (F j c)) * w j
        ≤ (C.hom c d * ihom (w j) (F j c)) * w j :=
          mul_le_mul_left (mul_le_mul_right (iInf_le _ j) _) _
      _ ≤ C.hom c d * F j c := by rw [mul_assoc]; exact mul_le_mul_right (ihom_mul_le _ _) _
      _ ≤ F j d := (F j).mul_le c d

/-- **The weighted colimit as a copresheaf** (Theorem 3, in general): `c ↦ sup_j w j · F j c`. -/
def weightedColimit (w : ι → I) (F : ι → Copresheaf C) : Copresheaf C :=
  Copresheaf.ofMulLe (fun c => ⨆ j, w j * F j c) fun c d => by
    rw [mul_iSup]
    refine iSup_le fun j => (le_iSup (fun j => w j * F j d) j).trans' ?_
    rw [mul_left_comm]
    exact mul_le_mul_right ((F j).mul_le c d) _

/-- **Theorem 2, universal property.** The copresheaf `c ↦ inf_j [w j, F j c]` is the weighted
limit: `Ĉ(Z, lim) = inf_j [w j, Ĉ(Z, F j)]`. -/
theorem weightedLimit_isWeightedLimit (w : ι → I) (F : ι → Copresheaf C) :
    IsWeightedLimit w F (weightedLimit w F) := fun Z => by
  change ⨅ c, ihom (Z c) (⨅ j, ihom (w j) (F j c)) = _
  simp_rw [ihom_iInf, ihom_comm (Z _)]
  rw [iInf_comm]
  simp_rw [← ihom_iInf]
  rfl

/-- **Theorem 3, universal property.** The copresheaf `c ↦ sup_j w j · F j c` is the weighted
colimit: `Ĉ(colim, Z) = inf_j [w j, Ĉ(F j, Z)]`. -/
theorem weightedColimit_isWeightedColimit (w : ι → I) (F : ι → Copresheaf C) :
    IsWeightedColimit w F (weightedColimit w F) := fun Z => by
  change ⨅ c, ihom (⨆ j, w j * F j c) (Z c) = _
  simp_rw [ihom_iSup_left, ihom_mul]
  rw [iInf_comm]
  simp_rw [← ihom_iInf]
  rfl

/-- **Weighted limits are unique.** Two copresheaves with the universal property are equal,
because `Ĉ(Z, -)` for all `Z` determines a copresheaf (Yoneda). -/
theorem IsWeightedLimit.unique {w : ι → I} {F : ι → Copresheaf C} {P Q : Copresheaf C}
    (hP : IsWeightedLimit w F P) (hQ : IsWeightedLimit w F Q) : P = Q := by
  rw [Copresheaf.eq_iff_hom_eq_one]
  have hPQ : funHom P Q = 1 := by
    rw [hQ P, ← hP P, funHom_self]
  have hQP : funHom Q P = 1 := by
    rw [hP Q, ← hQ Q, funHom_self]
  exact ⟨hPQ, hQP⟩

/-- **Weighted colimits are unique.** -/
theorem IsWeightedColimit.unique {w : ι → I} {F : ι → Copresheaf C} {P Q : Copresheaf C}
    (hP : IsWeightedColimit w F P) (hQ : IsWeightedColimit w F Q) : P = Q := by
  rw [Copresheaf.eq_iff_hom_eq_one]
  have hPQ : funHom P Q = 1 := by
    rw [hP Q, ← hQ Q, funHom_self]
  have hQP : funHom Q P = 1 := by
    rw [hQ P, ← hP P, funHom_self]
  exact ⟨hPQ, hQP⟩

/-! ### The binary case (Definitions 10 and 11) -/

/-- The two weights of a binary diagram, as a function on `Bool`. -/
def binary {α : Type*} (a b : α) : Bool → α := fun i => cond i a b

/-- **Definition 10.** The weighted product `(w₁, f) × (w₂, g)`. -/
def weightedProduct (w₁ : I) (f : Copresheaf C) (w₂ : I) (g : Copresheaf C) : Copresheaf C :=
  weightedLimit (binary w₁ w₂) (binary f g)

/-- **Definition 11.** The weighted coproduct `(w₁, f) ⊔ (w₂, g)`. -/
def weightedCoproduct (w₁ : I) (f : Copresheaf C) (w₂ : I) (g : Copresheaf C) : Copresheaf C :=
  weightedColimit (binary w₁ w₂) (binary f g)

/-- **Theorem 2.** `((w₁, f) × (w₂, g))(c) = min {[w₁, f c], [w₂, g c]}`. Here
`[w, a] = min {a / w, 1}`, so this is the paper's `min {f c / w₁, g c / w₂, 1}`. -/
theorem weightedProduct_apply (w₁ : I) (f : Copresheaf C) (w₂ : I) (g : Copresheaf C)
    (c : Obj) :
    weightedProduct w₁ f w₂ g c = min (ihom w₁ (f c)) (ihom w₂ (g c)) := by
  change ⨅ j, ihom (binary w₁ w₂ j) (binary f g j c) = _
  rw [iInf_bool_eq]
  rfl

/-- **Theorem 2, real-number form.** For positive weights the value is
`min {f c / w₁, g c / w₂, 1}` as a real number. -/
theorem coe_weightedProduct_apply {w₁ w₂ : I} (h₁ : 0 < (w₁ : ℝ)) (h₂ : 0 < (w₂ : ℝ))
    (f g : Copresheaf C) (c : Obj) :
    (weightedProduct w₁ f w₂ g c : ℝ) = min (min ((f c : ℝ) / w₁) ((g c : ℝ) / w₂)) 1 := by
  rw [weightedProduct_apply]
  change min (ihom w₁ (f c) : ℝ) (ihom w₂ (g c) : ℝ) = _
  rw [coe_ihom _ h₁, coe_ihom _ h₂]
  simp [min_assoc, min_comm, min_left_comm]

/-- **Theorem 2.** The weighted product has the universal property of Equation 17. -/
theorem weightedProduct_hom (w₁ : I) (f : Copresheaf C) (w₂ : I) (g : Copresheaf C)
    (Z : Copresheaf C) :
    funHom Z (weightedProduct w₁ f w₂ g) =
      min (ihom w₁ (funHom Z f)) (ihom w₂ (funHom Z g)) := by
  change funHom Z (weightedLimit (binary w₁ w₂) (binary f g)) = _
  rw [weightedLimit_isWeightedLimit _ _ Z, iInf_bool_eq]
  rfl

/-- **Theorem 3.** `((w₁, f) ⊔ (w₂, g))(c) = max {w₁ f c, w₂ g c}`. -/
theorem weightedCoproduct_apply (w₁ : I) (f : Copresheaf C) (w₂ : I) (g : Copresheaf C)
    (c : Obj) :
    weightedCoproduct w₁ f w₂ g c = max (w₁ * f c) (w₂ * g c) := by
  change ⨆ j, binary w₁ w₂ j * binary f g j c = _
  rw [iSup_bool_eq]
  rfl

/-- **Theorem 3.** The weighted coproduct has the universal property of Equation 20. -/
theorem weightedCoproduct_hom (w₁ : I) (f : Copresheaf C) (w₂ : I) (g : Copresheaf C)
    (Z : Copresheaf C) :
    funHom (weightedCoproduct w₁ f w₂ g) Z =
      min (ihom w₁ (funHom f Z)) (ihom w₂ (funHom g Z)) := by
  change funHom (weightedColimit (binary w₁ w₂) (binary f g)) Z = _
  rw [weightedColimit_isWeightedColimit _ _ Z, iInf_bool_eq]
  rfl

/-! ### The product with weights 1 (Lemma 4) -/

/-- **The product `f × g`** of copresheaves: the weighted product with both weights `1`. -/
def product (f g : Copresheaf C) : Copresheaf C := weightedProduct 1 f 1 g

/-- The product is the pointwise minimum. -/
@[simp] theorem product_apply (f g : Copresheaf C) (c : Obj) :
    product f g c = min (f c) (g c) := by
  rw [product, weightedProduct_apply, ihom_one_left, ihom_one_left]

/-- **Lemma 4.** `Ĉ(h, f × g) = Ĉ(h, f) × Ĉ(h, g)`: morphisms into the product are products
(minima) of morphisms. -/
theorem product_hom (h f g : Copresheaf C) :
    funHom h (product f g) = min (funHom h f) (funHom h g) := by
  rw [product, weightedProduct_hom, ihom_one_left, ihom_one_left]

/-- The product is the greatest lower bound: `f × g ≤ f` pointwise. -/
theorem product_le_left (f g : Copresheaf C) (c : Obj) : product f g c ≤ f c := by
  rw [product_apply]; exact min_le_left _ _

end EnrichedLanguage
