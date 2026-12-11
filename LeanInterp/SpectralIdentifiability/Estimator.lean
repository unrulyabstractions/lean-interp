import LeanInterp.SpectralIdentifiability.Basic

/-!
# The EDMDc estimator, and exact recovery under an exact realisation

Paper: Dhor and Chen, arXiv 2608.10172, Section 4.3 (Definition 4.8, equations (11) to (15)) and
Section 6.3 (the empirical Gramians (38)).

**The estimator.** Run the model on `M` calibration samples `(x_m, u_m)`. Stack the lifted states
`Ψ(x_m)` as the columns of `X`, the lifted next states `Ψ(F(x_m, u_m))` as the columns of `Y`, and
the controls as the columns of `Ξ`. EDMDc fits `Y ≈ A X + B Ξ` by least squares. With no
regularisation and a full-row-rank stacked matrix `Z = [X; Ξ]`, the fit has the closed form
`[Â, B̂] = Y Z* (Z Z*)⁻¹` (equation (15)). We take this closed form as the definition.

**Exact recovery.** Suppose the realisation is exact: `Ψ(F(x, u)) = A Ψ(x) + B u` at every sample
(Definition 4.6). Then `Y = [A, B] Z`, and the closed form returns `[A, B]` itself, with no error
at all, as soon as `Z Z*` is invertible (`edmdc_exact`). So the `M^{-1/2}` rate of Theorem 6.1
describes the regime where the realisation is not exact: the pointwise matrices `A_u` vary with
the control, or invariance holds only approximately (Remark 6.12).

## Main declarations

* `snapshotX`, `snapshotY`, `snapshotU`: the snapshot matrices (11), (12), (13).
* `edmdc`, `edmdcA`, `edmdcB`: the closed form (15) and its two blocks.
* `snapshotY_eq`: an exact realisation gives `Y = A X + B Ξ`.
* `edmdc_exact`, `edmdcA_exact`: exact recovery.
* `empiricalGram`, `empiricalCross`: `Ĝ = X X* / M` and `Ĉ = Y X* / M` (38).
* `linearExample_exact`: a sanity check with two samples.
-/

namespace LeanInterp.SpectralIdentifiability

open Matrix

variable {X U 𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [Fintype ι] [Fintype κ] {M : ℕ}

/-- **The state snapshot matrix** (equation (11)). Column `m` is the lifted state `Ψ(x_m)`. -/
def snapshotX (Ψ : X → ι → 𝕜) (xs : Fin M → X) : Matrix ι (Fin M) 𝕜 :=
  Matrix.of fun i m => Ψ (xs m) i

/-- **The next-state snapshot matrix** (equation (12)). Column `m` is `Ψ(F(x_m, u_m))`. -/
def snapshotY (F : X → U → X) (Ψ : X → ι → 𝕜) (xs : Fin M → X) (us : Fin M → U) :
    Matrix ι (Fin M) 𝕜 :=
  Matrix.of fun i m => Ψ (F (xs m) (us m)) i

/-- **The control snapshot matrix** (equation (13)). Column `m` is the control vector of `u_m`. -/
def snapshotU (control : U → κ → 𝕜) (us : Fin M → U) : Matrix κ (Fin M) 𝕜 :=
  Matrix.of fun k m => control (us m) k

/-- **The EDMDc estimator** (Definition 4.8 with `γ = 0`, closed form (15)). With
`Z = [X; Ξ]`, the fit is `[Â, B̂] = Y Z* (Z Z*)⁻¹`. When `Z Z*` is singular, Mathlib's inverse
returns `0`; the theorems below assume it is invertible (full row rank). -/
noncomputable def edmdc [DecidableEq ι] [DecidableEq κ] (Xs : Matrix ι (Fin M) 𝕜)
    (Ξ : Matrix κ (Fin M) 𝕜) (Ys : Matrix ι (Fin M) 𝕜) : Matrix ι (ι ⊕ κ) 𝕜 :=
  Ys * (fromRows Xs Ξ)ᴴ * (fromRows Xs Ξ * (fromRows Xs Ξ)ᴴ)⁻¹

/-- The state block `Â` of the EDMDc estimator. -/
noncomputable def edmdcA [DecidableEq ι] [DecidableEq κ] (Xs : Matrix ι (Fin M) 𝕜)
    (Ξ : Matrix κ (Fin M) 𝕜) (Ys : Matrix ι (Fin M) 𝕜) : Matrix ι ι 𝕜 :=
  fun i j => edmdc Xs Ξ Ys i (Sum.inl j)

/-- The control block `B̂` of the EDMDc estimator. -/
noncomputable def edmdcB [DecidableEq ι] [DecidableEq κ] (Xs : Matrix ι (Fin M) 𝕜)
    (Ξ : Matrix κ (Fin M) 𝕜) (Ys : Matrix ι (Fin M) 𝕜) : Matrix ι κ 𝕜 :=
  fun i k => edmdc Xs Ξ Ys i (Sum.inr k)

/-- **An exact realisation fixes the next-state snapshots**: `Y = A X + B Ξ`. -/
theorem snapshotY_eq {F : X → U → X} {Ψ : X → ι → 𝕜} {control : U → κ → 𝕜}
    {A : Matrix ι ι 𝕜} {B : Matrix ι κ 𝕜} (h : IsKoopmanRealisation F Ψ control A B)
    (xs : Fin M → X) (us : Fin M → U) :
    snapshotY F Ψ xs us = A * snapshotX Ψ xs + B * snapshotU control us := by
  ext i m
  have hm := congrFun (h (xs m) (us m)) i
  simp only [snapshotY, snapshotX, snapshotU, of_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [hm]
  simp [mulVec, dotProduct]

/-- **Exact recovery** (Definition 4.8 under Definition 4.6). If `Y = A X + B Ξ` and the stacked
snapshot matrix has full row rank (`Z Z*` invertible), EDMDc returns `[A, B]` exactly. -/
theorem edmdc_exact [DecidableEq ι] [DecidableEq κ] {Xs : Matrix ι (Fin M) 𝕜}
    {Ξ : Matrix κ (Fin M) 𝕜} {Ys : Matrix ι (Fin M) 𝕜} {A : Matrix ι ι 𝕜} {B : Matrix ι κ 𝕜}
    (hY : Ys = A * Xs + B * Ξ) (hrank : IsUnit (fromRows Xs Ξ * (fromRows Xs Ξ)ᴴ).det) :
    edmdc Xs Ξ Ys = fromCols A B := by
  rw [edmdc, hY, ← fromCols_mul_fromRows, Matrix.mul_assoc (fromCols A B),
    Matrix.mul_assoc (fromCols A B), mul_nonsing_inv _ hrank, Matrix.mul_one]

/-- **Exact recovery of the realisation from calibration data.** Under an exact Koopman
realisation, the state block of EDMDc is the true `A` whenever the stacked snapshots have full
row rank. Its eigenvalues then carry no estimation error. -/
theorem edmdcA_exact [DecidableEq ι] [DecidableEq κ] {F : X → U → X} {Ψ : X → ι → 𝕜}
    {control : U → κ → 𝕜} {A : Matrix ι ι 𝕜} {B : Matrix ι κ 𝕜}
    (h : IsKoopmanRealisation F Ψ control A B) (xs : Fin M → X) (us : Fin M → U)
    (hrank : IsUnit (fromRows (snapshotX Ψ xs) (snapshotU control us) *
      (fromRows (snapshotX Ψ xs) (snapshotU control us))ᴴ).det) :
    edmdcA (snapshotX Ψ xs) (snapshotU control us) (snapshotY F Ψ xs us) = A := by
  have hexact := edmdc_exact (snapshotY_eq h xs us) hrank
  ext i j
  simp only [edmdcA, hexact, fromCols_apply_inl]

/-- **The empirical state Gramian** `Ĝ = X X* / M` (equation (38)). -/
noncomputable def empiricalGram (Xs : Matrix ι (Fin M) 𝕜) : Matrix ι ι 𝕜 :=
  (M : 𝕜)⁻¹ • (Xs * Xsᴴ)

/-- **The empirical cross-Gramian** `Ĉ = Y X* / M` (equation (38)). The decoupled estimator of
Section 6.4 is `Ĉ Ĝ⁻¹`. -/
noncomputable def empiricalCross (Xs Ys : Matrix ι (Fin M) 𝕜) : Matrix ι ι 𝕜 :=
  (M : 𝕜)⁻¹ • (Ys * Xsᴴ)

/-- **The decoupled estimator is exact without controls.** If `Y = A X` and `Ĝ` is invertible,
then `Ĉ Ĝ⁻¹ = A`. -/
theorem decoupled_exact [DecidableEq ι] {Xs Ys : Matrix ι (Fin M) 𝕜} {A : Matrix ι ι 𝕜}
    (hY : Ys = A * Xs) (hG : IsUnit (empiricalGram Xs).det) :
    empiricalCross Xs Ys * (empiricalGram Xs)⁻¹ = A := by
  have hCG : empiricalCross Xs Ys = A * empiricalGram Xs := by
    rw [empiricalCross, empiricalGram, hY, Matrix.mul_smul, Matrix.mul_assoc]
  rw [hCG, Matrix.mul_assoc, mul_nonsing_inv _ hG, Matrix.mul_one]

/-! ## Sanity check -/

/-- **A linear layer for the sanity check**: `F(x, u) = 2x + u` on the reals. -/
def linearLayer (x u : ℝ) : ℝ := 2 * x + u

/-- **Sanity check for exact recovery.** For `F(x, u) = 2x + u`, the dictionary `Ψ(x) = x` and
the two samples `(x, u) = (1, 0)` and `(0, 1)`, the realisation is `(A, B) = (2, 1)`. The stacked
snapshot matrix is the identity, so EDMDc returns `A = 2` exactly. -/
theorem linearExample_exact :
    edmdcA (snapshotX (fun x : ℝ => ![x]) ![1, 0]) (snapshotU (fun u : ℝ => ![u]) ![0, 1])
      (snapshotY linearLayer (fun x : ℝ => ![x]) ![1, 0] ![0, 1]) = !![2] := by
  have hreal : IsKoopmanRealisation linearLayer (fun x : ℝ => ![x]) (fun u : ℝ => ![u]) !![2]
      !![1] := by
    intro x u
    ext i
    fin_cases i
    simp [linearLayer]
    ring
  refine edmdcA_exact hreal ![1, 0] ![0, 1] ?_
  have hZZ : fromRows (snapshotX (fun x : ℝ => ![x]) ![1, 0])
      (snapshotU (fun u : ℝ => ![u]) ![0, 1]) * (fromRows (snapshotX (fun x : ℝ => ![x]) ![1, 0])
      (snapshotU (fun u : ℝ => ![u]) ![0, 1]))ᴴ = 1 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [snapshotX, snapshotU, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hZZ, det_one]
  exact isUnit_one

end LeanInterp.SpectralIdentifiability
