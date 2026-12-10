import LeanInterp.TextMagnitude.Enrichment
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Magnitude of an enriched category (Definition 3.1)

Magnitude measures the size of an enriched category. It needs a **size function**
`‖-‖ : V → R` into a semiring `R`, multiplicative and invariant under isomorphism. Then the
**zeta matrix** of a finite `V`-category `C` is `ζ_C(x, y) = ‖C(x, y)‖`. When `ζ_C` is
invertible, `C` has **Möbius inversion**, its **Möbius function** is `μ_C = ζ_C⁻¹`, and its
**magnitude** is the sum of all entries of `ζ_C⁻¹` (Equation 7).

For `V = [0, ∞]` the size functions used in practice are `‖d‖_t = e^{-t d}`. Scaling the
distances of a generalized metric space `M` by `t` gives `tM`. Its magnitude, as a function of
`t > 0`, is the **magnitude function** of `M`.

Main declarations:

* `SizeFunction`, `VCategory.zeta`, `VCategory.HasMobiusInversion`, `VCategory.mobius`,
  `VCategory.magnitude`: Definition 3.1 and Equation 7.
* `expSize t`: the size function `‖d‖_t = e^{-t d}` on `[0, ∞]`.
* `VCategory.scale`, `VCategory.zeta_scale`: the scaled space `tC`, whose `e^{-d}` zeta matrix
  is the `e^{-t d}` zeta matrix of `C`.
* `LanguageModel.zeta`, `LanguageModel.zeta_apply`: the matrix `ζ_t(x, y) = π(y | x)^t` of
  Section 3.5.
* `LanguageModel.magnitudeFunction`: `Mag(tM)`, the magnitude function of Section 3.5.
-/

namespace TextMagnitude

open scoped ENNReal

/-- **A size function** (Definition 3.1): a map `‖-‖ : V → R` into a semiring that is
multiplicative (`‖1‖ = 1` and `‖v ⊗ w‖ = ‖v‖ ‖w‖`) and invariant under isomorphism. In a
preorder, `v` and `w` are isomorphic when `v ≤ w` and `w ≤ v`. -/
structure SizeFunction (V R : Type*) [CommMonoid V] [Preorder V] [Semiring R]
    extends V →* R where
  /-- Isomorphic objects of `V` have the same size. -/
  map_iso : ∀ v w, v ≤ w → w ≤ v → toFun v = toFun w

namespace VCategory

variable {V R Obj : Type*} [CommMonoid V] [Preorder V] [IsOrderedMonoid V] [Semiring R]

/-- **The zeta matrix** `ζ_C(x, y) = ‖C(x, y)‖` of a finite `V`-category (Definition 3.1). -/
def zeta (C : VCategory V Obj) (size : SizeFunction V R) : Matrix Obj Obj R :=
  fun x y => size.toFun (C.hom x y)

variable [Fintype Obj] [DecidableEq Obj]

/-- **Möbius inversion** (Definition 3.1): the zeta matrix is invertible. -/
def HasMobiusInversion (C : VCategory V Obj) (size : SizeFunction V R) : Prop :=
  IsUnit (C.zeta size)

/-- **The Möbius function** `μ_C = ζ_C⁻¹` (Definition 3.1). We use `Ring.inverse`, which is
the inverse when `ζ_C` is invertible and `0` otherwise. It is meaningful only under
`HasMobiusInversion`. -/
noncomputable def mobius (C : VCategory V Obj) (size : SizeFunction V R) : Matrix Obj Obj R :=
  Ring.inverse (C.zeta size)

/-- **The magnitude** `Mag(C) = ∑_{x, y} ζ_C⁻¹(x, y)` (Equation 7). It is meaningful only
under `HasMobiusInversion`. -/
noncomputable def magnitude (C : VCategory V Obj) (size : SizeFunction V R) : R :=
  ∑ x, ∑ y, C.mobius size x y

end VCategory

/-- `e^{-t d}` for `d ∈ [0, ∞]`, with `e^{-t ∞} = 0`. -/
noncomputable def expScaled (t : ℝ) (d : ℝ≥0∞) : ℝ :=
  if d = ⊤ then 0 else Real.exp (-(t * d.toReal))

/-- **The size function `‖d‖_t = e^{-t d}` on `[0, ∞]`** (Section 3.1). It sends the unit
`0` to `1`, sums to products, and `∞` to `0`. Using it on `M` is the same as using `e^{-d}` on
the scaled space `tM`. -/
noncomputable def expSize (t : ℝ) : SizeFunction LawvereBase ℝ where
  toFun v := expScaled t (LawvereBase.toDist v)
  map_one' := by simp [expScaled]
  map_mul' v w := by
    simp only [expScaled, LawvereBase.toDist_mul, ENNReal.add_eq_top]
    by_cases hv : LawvereBase.toDist v = ⊤
    · simp [hv]
    by_cases hw : LawvereBase.toDist w = ⊤
    · simp [hw]
    simp only [hv, hw, or_self, ↓reduceIte, ENNReal.toReal_add hv hw, mul_add, neg_add,
      Real.exp_add]
  map_iso _ _ hvw hwv := by rw [le_antisymm hvw hwv]

/-- **The scaled space `tC`** (Section 3.1): the same objects as `C`, with every distance
multiplied by `t`. The paper takes `t > 0`. (A negative `t` acts as `0` here, because
`ENNReal.ofReal t = 0`.) -/
noncomputable def VCategory.scale {Obj : Type*} (C : VCategory LawvereBase Obj) (t : ℝ) :
    VCategory LawvereBase Obj where
  hom x y := LawvereBase.ofDist (ENNReal.ofReal t * LawvereBase.toDist (C.hom x y))
  one_le_hom_self x := by
    rw [LawvereBase.le_iff_toDist, LawvereBase.toDist_ofDist, LawvereBase.toDist_one]
    have h := LawvereBase.le_iff_toDist.1 (C.one_le_hom_self x)
    rw [LawvereBase.toDist_one, nonpos_iff_eq_zero] at h
    rw [h, mul_zero]
  hom_mul_hom_le x y z := by
    rw [LawvereBase.le_iff_toDist, LawvereBase.toDist_mul, LawvereBase.toDist_ofDist,
      LawvereBase.toDist_ofDist, LawvereBase.toDist_ofDist, ← mul_add]
    have h := LawvereBase.le_iff_toDist.1 (C.hom_mul_hom_le x y z)
    rw [LawvereBase.toDist_mul] at h
    gcongr

/-- **`Mag(tC)` is the `e^{-tx}` magnitude of `C`** (Section 3.1). The zeta matrix of the scaled
space `tC` with the size `e^{-x}` equals the zeta matrix of `C` with the size `e^{-tx}`, for
`t > 0`. So `t ↦ Mag(tC)` may be computed on `C` itself, as we do for `M`. -/
theorem VCategory.zeta_scale {Obj : Type*} (C : VCategory LawvereBase Obj) {t : ℝ}
    (ht : 0 < t) : (C.scale t).zeta (expSize 1) = C.zeta (expSize t) := by
  ext x y
  simp only [VCategory.zeta, VCategory.scale, expSize, LawvereBase.toDist_ofDist, expScaled,
    one_mul]
  by_cases hd : LawvereBase.toDist (C.hom x y) = ⊤
  · simp [hd, ENNReal.mul_top (ENNReal.ofReal_pos.2 ht).ne']
  · have hfin : ENNReal.ofReal t * LawvereBase.toDist (C.hom x y) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd
    simp [hd, hfin, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le]

namespace LanguageModel

variable {A : Type*} [Fintype A] (p : LanguageModel A) {N : ℕ}

/-- **The zeta matrix `ζ_t` of `M`** (Section 3.5): `ζ_t(x, y) = e^{-t d(x, y)}`. -/
noncomputable def zeta (t : ℝ) : Matrix (Text A N) (Text A N) ℝ :=
  p.lawvereCategory.zeta (expSize t)

/-- **`ζ_t(x, y) = π(y | x)^t`** for `t > 0` (Section 3.5). The distance is `-ln π(y | x)`, so
`e^{-t d(x, y)}` is the `t`-th power of the probability. When `π(y | x) = 0`, both sides
are `0`. -/
theorem zeta_apply {t : ℝ} (ht : 0 < t) (x y : Text A N) :
    p.zeta t x y = p.prob y x ^ t := by
  change expScaled t (p.dist x y) = _
  unfold dist expScaled
  rcases (p.prob_nonneg y x).eq_or_lt with h | h
  · rw [← h, negLog_zero, ite_eq_left rfl, Real.zero_rpow ht.ne']
  rw [negLog_of_pos h, ite_eq_right ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (neg_nonneg.2 (Real.log_nonpos h.le (p.prob_le_one y x))),
    Real.rpow_def_of_pos h]
  ring_nf

variable [DecidableEq A]

/-- **The magnitude function** `t ↦ Mag(tM)` of the generalized metric space `M` (Section
3.5): the sum of all entries of `ζ_t⁻¹`. -/
noncomputable def magnitudeFunction (t : ℝ) : ℝ :=
  (p.lawvereCategory : VCategory LawvereBase (Text A N)).magnitude (expSize t)

theorem magnitudeFunction_eq (t : ℝ) :
    p.magnitudeFunction (N := N) t = ∑ x, ∑ y, Ring.inverse (p.zeta (N := N) t) x y := rfl

end LanguageModel

end TextMagnitude
