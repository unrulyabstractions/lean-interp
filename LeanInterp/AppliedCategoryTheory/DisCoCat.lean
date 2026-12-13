import Mathlib

/-!
# The DisCoCat toy computation: "bananas are fruit" means `1074`

Bradley, *What is applied category theory?*, Section 3.2, "The Functor: Syntax → Semantics".
The noun space `N = ℝ³` has the basis `sweet, green, furry`. The sentence space `S = ℝ` is the
"true or false" line spanned by `1`. Word meanings are vectors:

* `banana = (21, 9, 0)`, `fruit = (43, 19, 0)`, `puppy = (8, 1, 32)`;
* the transitive verb `are` has type `nʳ s nˡ`, so it is a vector of `N ⊗ S ⊗ N ≅ N ⊗ N`. By
  process-state duality it is a `3 × 3` matrix; the paper takes the identity.

The grammatical reduction `n nʳ s nˡ n → s` becomes the linear map `e_N ⊗ 1_S ⊗ e_N`, where
`e_N` is the dot product. On a pure tensor `x ⊗ (a ⊗ 1 ⊗ b) ⊗ y` it gives `(x · a)(b · y)`.
Extended linearly, it sends `x ⊗ are ⊗ y` to `xᵀ (are) y`. For "bananas are fruit" this is
`21 · 43 + 9 · 19 = 1074`.

We drop the one-dimensional factor `S = ℝ` and write the verb space as `N ⊗ N`.

Main declarations:

* `banana`, `fruit`, `puppy`, `are`: the word meanings.
* `verbOfMatrix`: a matrix as a vector of `N ⊗ N` (process-state duality).
* `sentenceMap`: `e_N ⊗ 1_S ⊗ e_N` with subject and object fixed.
* `sentenceMap_verbOfMatrix`: the sentence value is `xᵀ C y`.
* `bananas_are_fruit_meaning`: the value is `1074`.
-/

open TensorProduct Matrix

namespace DisCoCat

/-- The noun space `N = ℝ³`, with basis `sweet, green, furry`. -/
abbrev Noun : Type := Fin 3 → ℝ

/-- The meaning of `banana`: `(21, 9, 0)`. -/
def banana : Noun := ![21, 9, 0]

/-- The meaning of `fruit`: `(43, 19, 0)`. -/
def fruit : Noun := ![43, 19, 0]

/-- The meaning of `puppy`: `(8, 1, 32)`. -/
def puppy : Noun := ![8, 1, 32]

/-- The meaning of the verb `are` as a matrix: the identity, "being is all about identity". -/
def are : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- **Process-state duality**: the matrix `C` as the vector `∑ᵢⱼ Cᵢⱼ wᵢ ⊗ wⱼ` of `N ⊗ N`. -/
noncomputable def verbOfMatrix (C : Matrix (Fin 3) (Fin 3) ℝ) : Noun ⊗[ℝ] Noun :=
  ∑ i, ∑ j, C i j • (Pi.single i 1 ⊗ₜ Pi.single j 1)

/-- **The reduction map `e_N ⊗ 1_S ⊗ e_N`**, with the subject `x` and the object `y` fixed:
`a ⊗ b ↦ (x · a)(b · y)`, extended linearly to `N ⊗ N`. -/
noncomputable def sentenceMap (x y : Noun) : Noun ⊗[ℝ] Noun →ₗ[ℝ] ℝ :=
  TensorProduct.lift <| LinearMap.mk₂ ℝ (fun a b => (x ⬝ᵥ a) * (b ⬝ᵥ y))
    (fun _ _ _ => by simp only [dotProduct_add, add_mul])
    (fun _ _ _ => by simp only [dotProduct_smul, smul_eq_mul, mul_assoc])
    (fun _ _ _ => by simp only [add_dotProduct, mul_add])
    (fun _ _ _ => by simp only [smul_dotProduct, smul_eq_mul, mul_left_comm])

/-- The reduction map on a pure tensor: `(x · a)(b · y)`. -/
theorem sentenceMap_tmul (x y a b : Noun) : sentenceMap x y (a ⊗ₜ b) = (x ⬝ᵥ a) * (b ⬝ᵥ y) := by
  simp [sentenceMap]

/-- **The sentence value is `xᵀ C y`.** Applying `e_N ⊗ 1_S ⊗ e_N` to `x ⊗ C ⊗ y` is the matrix
product of the paper's last step. -/
theorem sentenceMap_verbOfMatrix (x y : Noun) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    sentenceMap x y (verbOfMatrix C) = x ⬝ᵥ (C *ᵥ y) := by
  simp only [verbOfMatrix, map_sum, map_smul, sentenceMap_tmul, dotProduct_single, mul_one,
    single_dotProduct, one_mul, smul_eq_mul]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- With the identity verb, the sentence value is the dot product of subject and object. -/
theorem sentenceMap_are (x y : Noun) : sentenceMap x y (verbOfMatrix are) = x ⬝ᵥ y := by
  rw [sentenceMap_verbOfMatrix, are, one_mulVec]

/-- **"bananas are fruit" means `1074`** (Section 3.2, Step 5):
`[21 9 0] I [43 19 0]ᵀ = 1074`. -/
theorem bananas_are_fruit_meaning : sentenceMap banana fruit (verbOfMatrix are) = 1074 := by
  rw [sentenceMap_are]
  simp [banana, fruit, dotProduct, Fin.sum_univ_three]
  norm_num

/-- For comparison, "puppies are fruit" has the much smaller value `363`. -/
theorem puppies_are_fruit_meaning : sentenceMap puppy fruit (verbOfMatrix are) = 363 := by
  rw [sentenceMap_are]
  simp [puppy, fruit, dotProduct, Fin.sum_univ_three]
  norm_num

end DisCoCat
