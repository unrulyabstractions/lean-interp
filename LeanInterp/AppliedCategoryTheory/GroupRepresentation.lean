import Mathlib

/-!
# The standard representation of the dihedral group `D₃` (Section 1.1)

Bradley, *What is applied category theory?*, Section 1.1, digression on functorial semantics.
The dihedral group `D₃ = ⟨r, s | r³ = s² = rsrs = 1⟩` acts on the plane. The paper sends `r` to
the matrix `R` of `cos(2π/3), -sin(2π/3); sin(2π/3), cos(2π/3)` and `s` to the reflection
`S = diag(1, -1)`, and says `R³ = S² = RSRS = I`. We prove these three relations.

The paper then calls `R` "a rotation by 60°". The matrix is the rotation by `2π/3`, that is
`120°`. The rotation by `60°` has order six: its cube is `-I`, not `I`
(`rotation_sixty_cubed`). So the relation `R³ = I`, which the paper checks, holds for `120°` and
fails for `60°`. The error is in the prose only; the matrix and the relations are right.

Main declarations:

* `rotR`, `reflS`: the matrices `R` and `S` of the paper.
* `rotR_cube`, `reflS_sq`, `rotR_reflS_rotR_reflS`: the defining relations of `D₃`.
* `rotation`, `rotR_eq_rotation`: `R` is the rotation by `2π/3`.
* `rotation_sixty_cubed`, `rotation_sixty_cube_ne_one`: the rotation by `60°` fails `R³ = I`.
-/

open Real Matrix

namespace GroupRepresentation

/-- The rotation of the plane by the angle `θ`. -/
noncomputable def rotation (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cos θ, -sin θ; sin θ, cos θ]

/-- **The matrix `R` of the paper**: the rotation by `2π/3`. -/
noncomputable def rotR : Matrix (Fin 2) (Fin 2) ℝ := rotation (2 * π / 3)

/-- **The matrix `S` of the paper**: reflection across the `x`-axis. -/
def reflS : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- `cos(2π/3) = -1/2`. -/
theorem cos_two_pi_div_three : cos (2 * π / 3) = -1 / 2 := by
  have h : 2 * π / 3 = π - π / 3 := by ring
  rw [h, cos_pi_sub, cos_pi_div_three]
  ring

/-- `sin(2π/3) = √3/2`. -/
theorem sin_two_pi_div_three : sin (2 * π / 3) = √3 / 2 := by
  have h : 2 * π / 3 = π - π / 3 := by ring
  rw [h, sin_pi_sub, sin_pi_div_three]

/-- The entries of `R`: `-1/2, -√3/2; √3/2, -1/2`. -/
theorem rotR_eq : rotR = !![-1 / 2, -(√3 / 2); √3 / 2, -1 / 2] := by
  simp only [rotR, rotation, cos_two_pi_div_three, sin_two_pi_div_three]

/-- `R` is the rotation by `2π/3`, that is `120°`. -/
theorem rotR_eq_rotation : rotR = rotation (2 * π / 3) := rfl

/-- `√3 · √3 = 3`. -/
theorem sqrt_three_mul_self : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- `√3 · √3 · √3 = 3 √3`. -/
theorem sqrt_three_cube : √3 * √3 * √3 = 3 * √3 := by rw [sqrt_three_mul_self]

/-- **`R³ = I`**: three rotations by `120°` give a full turn. -/
theorem rotR_cube : rotR ^ 3 = 1 := by
  rw [rotR_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith [sqrt_three_mul_self, sqrt_three_cube]

/-- **`S² = I`**: reflecting twice changes nothing. -/
theorem reflS_sq : reflS ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflS, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

/-- **`RSRS = I`**, the last relation of the presentation of `D₃`. -/
theorem rotR_reflS_rotR_reflS : rotR * reflS * rotR * reflS = 1 := by
  rw [rotR_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflS, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith [sqrt_three_mul_self, sqrt_three_cube]

/-- **The rotation by `60°` cubed is `-I`**, a half turn. -/
theorem rotation_sixty_cubed : rotation (π / 3) ^ 3 = -1 := by
  have h : rotation (π / 3) = !![1 / 2, -(√3 / 2); √3 / 2, 1 / 2] := by
    simp only [rotation, cos_pi_div_three, sin_pi_div_three]
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith [sqrt_three_mul_self, sqrt_three_cube]

/-- **The rotation by `60°` does not satisfy `R³ = I`**, so the paper's matrix `R` (which does)
is not "a rotation by 60°". -/
theorem rotation_sixty_cube_ne_one : rotation (π / 3) ^ 3 ≠ 1 := by
  rw [rotation_sixty_cubed]
  intro h
  have := congrFun (congrFun h 0) 0
  simp at this
  norm_num at this

/-- The paper's `R` differs from the rotation by `60°`. -/
theorem rotR_ne_rotation_sixty : rotR ≠ rotation (π / 3) := fun h =>
  rotation_sixty_cube_ne_one (h ▸ rotR_cube)

end GroupRepresentation
