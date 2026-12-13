import LeanInterp.SpectralHomogenization.PooledDrift
import LeanInterp.SpectralHomogenization.FilterTransfer

/-!
# The chain's matrix filter is the field filter

The self-consuming chain (`PromptChain.lean`) smooths across prompts with a real row-stochastic
matrix `S`. The filter file (`FilterTransfer.lean`) smooths a `PromptField` with a kernel
`X → PMF X`. This file shows that the two are one operation. Each row of `S` is a law on prompts,
the **row kernel** of `S`. Stationarity `π S = π` is `IsStationaryKernel` for the row kernel.
Filtering the field of a state by the row kernel gives the field of the smoothed state `S p`. The
chain's step 2 is therefore `PromptField.filter`, applied to the refitted field.

## Main declarations

* `smoothState`: the smoothed state `S p`. The chain's refit is `smoothState S` of the refits.
* `rowKernel`: the rows of a row-stochastic matrix as laws on prompts.
* `isStationaryKernel_rowKernel_iff`: `π S = π` is stationarity of the row kernel.
* `promptField_filter`: the field filter by the row kernel is the field of `S p`.
* `lazyPair_rowKernel_stationary`: a non-degenerate instance.
-/

namespace LeanInterp.SpectralHomogenization

open Finset LeanInterp.Homogenization LeanInterp.BehaviorDynamics

variable {X : Type*} [Fintype X] [DecidableEq X] {n M : ℕ} {S : Matrix X X ℝ}

/-- **The smoothed state** `(S p)(x) = ∑ᵤ S(x, u) p(u)`. -/
def smoothState (S : Matrix X X ℝ) (q : X → Fin n → ℝ) : X → Fin n → ℝ :=
  fun x i => ∑ u, S x u * q u i

omit [DecidableEq X] in
/-- The chain's refit is the smoothed state of the empirical laws. -/
theorem promptRefit_eq_smoothState (z : X → Fin M → Fin n) :
    promptRefit S z = smoothState S fun u => sampledMessage (z u) :=
  rfl

/-- The smoothed state of a prompt state by a row-stochastic matrix is a prompt state. -/
theorem smoothState_isPromptState (hS : S ∈ Matrix.rowStochastic ℝ X) {q : X → Fin n → ℝ}
    (hq : IsPromptState q) : IsPromptState (smoothState S q) := by
  intro x
  refine ⟨fun i => sum_nonneg fun u _ =>
    mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hS) ((hq u).1 i), ?_⟩
  simp only [smoothState]
  rw [sum_comm]
  simp only [← mul_sum, fun u => (hq u).2, mul_one]
  exact Matrix.sum_row_of_mem_rowStochastic hS x

/-- Each row of a row-stochastic matrix is a probability vector. -/
theorem row_isProbabilityVector (hS : S ∈ Matrix.rowStochastic ℝ X) (x : X) :
    IsProbabilityVector fun u => S x u :=
  ⟨fun _ => Matrix.nonneg_of_mem_rowStochastic hS, Matrix.sum_row_of_mem_rowStochastic hS x⟩

/-- **The row kernel** of a row-stochastic matrix: row `x` read as a law on prompts. -/
noncomputable def rowKernel (hS : S ∈ Matrix.rowStochastic ℝ X) : X → PMF X :=
  fun x => (row_isProbabilityVector hS x).toPMF

omit [DecidableEq X] in
/-- The entries of a bind over a finite set of prompts. -/
theorem bind_toReal {Y : Type*} (P : PMF X) (K : X → PMF Y) (y : Y) :
    ((P.bind K) y).toReal = ∑ x, (P x).toReal * (K x y).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)]
  simp only [ENNReal.toReal_mul]

omit [DecidableEq X] in
/-- Two laws on a finite type with the same real entries are equal. -/
theorem pmf_eq_of_toReal {Y : Type*} {P Q : PMF Y} (h : ∀ y, (P y).toReal = (Q y).toReal) :
    P = Q :=
  PMF.ext fun y => (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)).1 (h y)

/-- **Stationarity is the same in both pictures**: `π S = π` exactly when the row kernel of `S`
is stationary for `π` in the sense of `IsStationaryKernel`. -/
theorem isStationaryKernel_rowKernel_iff (hS : S ∈ Matrix.rowStochastic ℝ X) {π : X → ℝ}
    (hπ : IsProbabilityVector π) :
    PromptField.IsStationaryKernel (rowKernel hS) hπ.toPMF ↔ Matrix.vecMul π S = π := by
  have hentry : ∀ u, ((hπ.toPMF.bind (rowKernel hS)) u).toReal = Matrix.vecMul π S u :=
      fun u => by
    rw [bind_toReal]
    simp only [rowKernel, IsProbabilityVector.toPMF_toReal, Matrix.vecMul, dotProduct]
  constructor
  · intro h
    funext u
    have hbind : hπ.toPMF.bind (rowKernel hS) = hπ.toPMF := h
    rw [← hentry u, hbind, hπ.toPMF_toReal]
  · intro h
    refine pmf_eq_of_toReal fun u => ?_
    rw [hentry u, h, hπ.toPMF_toReal]

/-- **The field filter by the row kernel is the field of the smoothed state.** Filtering the
field of `p` by the rows of `S` gives the field of `S p`. So step 2 of the chain is
`PromptField.filter`. -/
theorem promptField_filter (hS : S ∈ Matrix.rowStochastic ℝ X) {π : X → ℝ}
    (hπ : IsProbabilityVector π) {p : X → Fin n → ℝ} (hp : IsPromptState p) :
    (promptField hπ hp).filter (rowKernel hS) =
      promptField hπ (smoothState_isPromptState hS hp) := by
  simp only [PromptField.filter, promptField, PromptField.mk.injEq, true_and]
  funext x
  refine pmf_eq_of_toReal fun i => ?_
  rw [bind_toReal]
  simp only [rowKernel, IsProbabilityVector.toPMF_toReal, smoothState]

/-- **Sanity check.** The rows of the lazy filter `[[3/4, 1/4], [1/4, 3/4]]` form a kernel that
is stationary for the uniform weights, so the field filter of `FilterTransfer.lean` applies to
the chain's smoothing step. -/
theorem lazyPair_rowKernel_stationary :
    PromptField.IsStationaryKernel (rowKernel lazyPairFilter_rowStochastic)
      fairPair_isProbabilityVector.toPMF :=
  (isStationaryKernel_rowKernel_iff lazyPairFilter_rowStochastic
    fairPair_isProbabilityVector).2 lazyPairFilter_stationary

end LeanInterp.SpectralHomogenization
