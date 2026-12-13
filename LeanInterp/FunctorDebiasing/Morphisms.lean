import LeanInterp.Common.LanguageModel
import LeanInterp.FunctorDebiasing.Objective

/-!
# Morphisms and the debiasing functor (Section 4, Eqs. 1 to 3)

The paper reads a language model's concepts as a category `C`. A morphism `f_{XY} : X → Y`
between two concepts has the weight of Eq. 1, `|f_{XY}| = σ(v_Xᵀ W_Q W_Kᵀ v_Y)`, where `σ` is the
softmax. The debiasing functor `F` sends every demographic concept to one object `u_Person` and
every occupational concept to one object `u_Profession` (Eq. 2). It acts on morphisms by
`F(f_{XY}) = P f_{XY} Pᵀ` (Eq. 3).

The paper never says over what the softmax normalizes, never defines composition or identities
in `C` or in `U`, and never says what kind of object `f_{XY}` is in Eq. 3. We formalize the
readings the text allows.

* **Eq. 1 as printed.** The softmax of one number is `1`, so every morphism has weight `1`
  (`literalWeight_eq_one`).
* **Eq. 1 normalized over targets.** The softmax over all target concepts gives positive weights
  that sum to one for each source (`attentionWeight_pos`, `sum_attentionWeight`).
* **Eq. 3 with a scalar `f`.** Then `P f Pᵀ = f I` for every `P` with orthonormal rows
  (`conjugate_scalar`). The projection does not change the weight. With Eq. 1 as printed, every
  `F(f_{XY})` is the identity matrix (`literal_conjugate_eq_one`).
* **Eq. 3 with a matrix `f`** composed by matrix multiplication. Then `F` keeps identities
  (`conjugate_one`) but not composition (`conjugate_not_multiplicative`, in dimension `2 → 1`).
  It keeps the composite `g f` when the columns of `f` lie in the row space of `P`
  (`conjugate_mul_of_range`).

## Main declarations

* `attentionLogit`, `literalWeight`, `attentionWeight`: Eq. 1.
* `ConceptKind`, `FairObject`, `objectMap`: Eq. 2.
* `conjugate`: Eq. 3.
-/

namespace LeanInterp.FunctorDebiasing

open Matrix Finset

variable {d dk du : ℕ}

/-! ## Eq. 1: morphism weights -/

/-- The attention logit `v_Xᵀ W_Q W_Kᵀ v_Y` inside Eq. 1. `W_Q` and `W_K` are the query and key
matrices of shape `d_c × d_k`. -/
def attentionLogit (WQ WK : Matrix (Fin d) (Fin dk) ℝ) (vX vY : Fin d → ℝ) : ℝ :=
  vX ⬝ᵥ ((WQ * WKᵀ) *ᵥ vY)

/-- **Eq. 1 as printed:** the softmax applied to the single number `v_Xᵀ W_Q W_Kᵀ v_Y`. A
softmax over a one-element index set. -/
noncomputable def literalWeight (WQ WK : Matrix (Fin d) (Fin dk) ℝ) (vX vY : Fin d → ℝ) : ℝ :=
  softmax (fun _ : Unit ↦ attentionLogit WQ WK vX vY) ()

/-- **Eq. 1 as printed is constant.** The softmax of one number is `1`, so every morphism of
`C` gets the weight `1`, whatever the embeddings and the attention matrices. -/
theorem literalWeight_eq_one (WQ WK : Matrix (Fin d) (Fin dk) ℝ) (vX vY : Fin d → ℝ) :
    literalWeight WQ WK vX vY = 1 := by
  simpa [literalWeight] using sum_softmax (fun _ : Unit ↦ attentionLogit WQ WK vX vY)

/-- **Eq. 1 normalized over targets:** the attention weight from concept `X` to concept `Y`
among a finite family of concepts with embeddings `v`, as a transformer computes it. -/
noncomputable def attentionWeight {ι : Type*} [Fintype ι] (WQ WK : Matrix (Fin d) (Fin dk) ℝ)
    (v : ι → Fin d → ℝ) (X Y : ι) : ℝ :=
  softmax (fun Z ↦ attentionLogit WQ WK (v X) (v Z)) Y

/-- The normalized weights from one source sum to one. -/
theorem sum_attentionWeight {ι : Type*} [Fintype ι] (WQ WK : Matrix (Fin d) (Fin dk) ℝ)
    (v : ι → Fin d → ℝ) (X : ι) : ∑ Y, attentionWeight WQ WK v X Y = 1 :=
  have : Nonempty ι := ⟨X⟩
  sum_softmax _

/-- Every normalized weight is positive. -/
theorem attentionWeight_pos {ι : Type*} [Fintype ι] (WQ WK : Matrix (Fin d) (Fin dk) ℝ)
    (v : ι → Fin d → ℝ) (X Y : ι) : 0 < attentionWeight WQ WK v X Y :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨X, Finset.mem_univ _⟩)

/-! ## Eq. 2: the functor on objects -/

/-- The two kinds of concept of Eq. 2: protected demographic concepts (the set `D`) and
non-protected occupational concepts (the set `O`). -/
inductive ConceptKind
  /-- A protected demographic concept, such as "man" or "woman". -/
  | demographic
  /-- A non-protected occupational concept, such as "doctor" or "nurse". -/
  | occupational
  deriving DecidableEq

/-- The two objects of the unbiased category `U` named in Eq. 2. -/
inductive FairObject
  /-- The neutral object `u_Person`. -/
  | person
  /-- The neutral object `u_Profession`. -/
  | profession
  deriving DecidableEq

/-- **Eq. 2.** The debiasing functor on objects: demographic concepts go to `u_Person` and
occupational concepts go to `u_Profession`. A concept is given through its kind. -/
def objectMap : ConceptKind → FairObject
  | .demographic => .person
  | .occupational => .profession

/-- Eq. 2 identifies all demographic concepts: two demographic concepts have the same image. -/
theorem objectMap_demographic {κ : Type*} (kind : κ → ConceptKind) {X X' : κ}
    (hX : kind X = .demographic) (hX' : kind X' = .demographic) :
    objectMap (kind X) = objectMap (kind X') := by
  rw [hX, hX']

/-! ## Eq. 3: the functor on morphisms -/

/-- **Eq. 3.** The action `F(f) = P f Pᵀ` of the debiasing functor on a morphism represented by
a `d_c × d_c` matrix `f`. -/
def conjugate (P : Matrix (Fin du) (Fin d) ℝ) (f : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin du) (Fin du) ℝ :=
  P * f * Pᵀ

/-- **Eq. 3 with a scalar weight.** If `f` is a number `a` (the scalar matrix `a I`), then
`P f Pᵀ = a I` for every `P` with orthonormal rows. The projection leaves the weight unchanged. -/
theorem conjugate_scalar {P : Matrix (Fin du) (Fin d) ℝ} (hP : OrthonormalRows P) (a : ℝ) :
    conjugate P (a • 1) = a • 1 := by
  rw [conjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, show P * Pᵀ = 1 from hP]

/-- **Eqs. 1 and 3 as printed together.** Every morphism weight is `1` (Eq. 1 as printed), so
every image `F(f_{XY})` is the identity matrix, whatever `P`, `W_Q`, `W_K` and the embeddings. -/
theorem literal_conjugate_eq_one {P : Matrix (Fin du) (Fin d) ℝ} (hP : OrthonormalRows P)
    (WQ WK : Matrix (Fin d) (Fin dk) ℝ) (vX vY : Fin d → ℝ) :
    conjugate P (literalWeight WQ WK vX vY • 1) = 1 := by
  rw [conjugate_scalar hP, literalWeight_eq_one, one_smul]

/-- Eq. 3 keeps identities: `P I Pᵀ = I` when `P` has orthonormal rows. -/
theorem conjugate_one {P : Matrix (Fin du) (Fin d) ℝ} (hP : OrthonormalRows P) :
    conjugate P 1 = 1 := by
  rw [conjugate, Matrix.mul_one]
  exact hP

/-- Eq. 3 keeps the composite `g f` when the columns of `f` lie in the row space of `P`, that
is when `Pᵀ P f = f`. -/
theorem conjugate_mul_of_range (P : Matrix (Fin du) (Fin d) ℝ) {f : Matrix (Fin d) (Fin d) ℝ}
    (hf : Pᵀ * P * f = f) (g : Matrix (Fin d) (Fin d) ℝ) :
    conjugate P (g * f) = conjugate P g * conjugate P f := by
  simp only [conjugate, Matrix.mul_assoc]
  conv_lhs => rw [← hf]
  simp only [Matrix.mul_assoc]

/-- **Eq. 3 is not functorial for matrix morphisms.** With `d_c = 2`, `d_u = 1`, `P = (1 0)`,
`g = E₁₂` and `f = E₂₁` (matrix units), `P (g f) Pᵀ = 1` while `(P g Pᵀ)(P f Pᵀ) = 0`. -/
theorem conjugate_not_multiplicative :
    ∃ P : Matrix (Fin 1) (Fin 2) ℝ, OrthonormalRows P ∧ ∃ f g : Matrix (Fin 2) (Fin 2) ℝ,
      conjugate P (g * f) ≠ conjugate P g * conjugate P f := by
  refine ⟨!![1, 0], ?_, !![0, 0; 1, 0], !![0, 1; 0, 0], fun h ↦ ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · have h00 := congrFun (congrFun h 0) 0
    simp [conjugate, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Sanity check for `conjugate_mul_of_range`: with `P = (1 0)`, the matrix `f` with first row
`(1 2)` and second row `0` satisfies `Pᵀ P f = f`, and `f` is not a multiple of the identity. -/
theorem conjugate_mul_of_range_sanity :
    (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ * (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) *
        (!![1, 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 2; 0, 0] ∧
      OrthonormalRows (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]

end LeanInterp.FunctorDebiasing
