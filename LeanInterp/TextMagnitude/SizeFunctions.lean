import LeanInterp.TextMagnitude.Magnitude
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.Real.Irrational

/-!
# Size functions on `[0, ∞]` (Section 3.1)

Section 3.1 says: "For `V = [0, ∞]`, every size function is of the form `‖x‖_t = e^{-tx}` for
some `t ∈ ℝ ∪ {∞}`." The functions `e^{-tx}` are indeed size functions, and so is their limit
as `t → ∞`, which is `1` at `0` and `0` elsewhere. But the claim that there are no others is
false as stated. A size function only has to turn sums into products. Without a regularity
condition such as measurability or monotonicity, Cauchy's functional equation has wild
solutions, and they give wild size functions.

We build one. Over the rationals, `1` and `√2` are linearly independent, so some
`ℚ`-linear map `g : ℝ → ℝ` has `g 1 = 0` and `g √2 = 1`. Then `‖x‖ = e^{-g(x)}` (and
`‖∞‖ = 0`) is a size function with real values. It equals `1` at `x = 1`, which forces
`t = 0`, yet it is not `1` at `x = √2`.

This does not affect the rest of the paper, which only uses `e^{-tx}` for `t > 0`.

Main declarations:

* `expSize`, `expSizeTop`: the size functions `e^{-tx}` (`t ∈ ℝ`, from `Magnitude`) and the
  case `t = ∞`.
* `exists_rat_linear_one_sqrt_two`: a `ℚ`-linear `g : ℝ → ℝ` with `g 1 = 0`, `g √2 = 1`.
* `additiveSize`: the size function `e^{-g(x)}` of an additive map `g`.
* `exists_size_ne_exp`: a size function on `[0, ∞]` that is not `e^{-tx}` for any
  `t ∈ ℝ ∪ {∞}`.
-/

namespace TextMagnitude

open scoped ENNReal

/-- **The size function for `t = ∞`** (Section 3.1): `‖0‖ = 1` and `‖x‖ = 0` for `x > 0`. It
is the limit of `e^{-tx}` as `t → ∞`. -/
noncomputable def expSizeTop : SizeFunction LawvereBase ℝ where
  toFun v := if LawvereBase.toDist v = 0 then 1 else 0
  map_one' := by simp
  map_mul' v w := by
    simp only [LawvereBase.toDist_mul, add_eq_zero]
    by_cases hv : LawvereBase.toDist v = 0 <;> by_cases hw : LawvereBase.toDist w = 0 <;>
      simp [hv, hw]
  map_iso _ _ hvw hwv := by rw [le_antisymm hvw hwv]

/-- Over `ℚ`, the reals `1` and `√2` are linearly independent, because `√2` is irrational. -/
theorem linearIndependent_one_sqrt_two :
    LinearIndependent ℚ ![(1 : ℝ), Real.sqrt 2] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  rw [Rat.smul_def, Rat.smul_def, mul_one] at h
  by_cases ht : t = 0
  · subst ht
    simpa using h
  · exfalso
    have hsqrt : Real.sqrt 2 = ((-s / t : ℚ) : ℝ) := by
      have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
      push_cast
      field_simp
      linarith
    exact irrational_sqrt_two.ne_rat _ hsqrt

/-- **A wild additive map.** Some `ℚ`-linear map `g : ℝ → ℝ` has `g 1 = 0` and `g √2 = 1`. We
define it on the span of `1` and `√2` by coordinates and extend it to `ℝ` (this uses a basis
of `ℝ` over `ℚ`, hence the axiom of choice). -/
theorem exists_rat_linear_one_sqrt_two :
    ∃ g : ℝ →ₗ[ℚ] ℝ, g 1 = 0 ∧ g (Real.sqrt 2) = 1 := by
  have hli := linearIndependent_one_sqrt_two
  let coord : Submodule.span ℚ (Set.range ![(1 : ℝ), Real.sqrt 2]) →ₗ[ℚ] ℝ :=
    Algebra.linearMap ℚ ℝ ∘ₗ Finsupp.lapply 1 ∘ₗ hli.repr
  obtain ⟨g, hg⟩ := LinearMap.exists_extend coord
  have mem₀ : (1 : ℝ) ∈ Submodule.span ℚ (Set.range ![(1 : ℝ), Real.sqrt 2]) :=
    Submodule.subset_span ⟨0, rfl⟩
  have mem₁ : Real.sqrt 2 ∈ Submodule.span ℚ (Set.range ![(1 : ℝ), Real.sqrt 2]) :=
    Submodule.subset_span ⟨1, rfl⟩
  have hg₀ := LinearMap.congr_fun hg ⟨1, mem₀⟩
  have hg₁ := LinearMap.congr_fun hg ⟨Real.sqrt 2, mem₁⟩
  refine ⟨g, ?_, ?_⟩
  · simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at hg₀
    rw [hg₀]
    simp [coord, hli.repr_eq_single 0 ⟨1, mem₀⟩ rfl]
  · simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at hg₁
    rw [hg₁]
    simp [coord, hli.repr_eq_single 1 ⟨Real.sqrt 2, mem₁⟩ rfl]

/-- **The size function `e^{-g(x)}`** of an additive map `g : ℝ → ℝ`, with `‖∞‖ = 0`. The
size functions `e^{-tx}` are the case `g(x) = t x`. -/
noncomputable def additiveSize (g : ℝ →+ ℝ) : SizeFunction LawvereBase ℝ where
  toFun v := if LawvereBase.toDist v = ⊤ then 0 else Real.exp (-g (LawvereBase.toDist v).toReal)
  map_one' := by simp
  map_mul' v w := by
    simp only [LawvereBase.toDist_mul, ENNReal.add_eq_top]
    by_cases hv : LawvereBase.toDist v = ⊤
    · simp [hv]
    by_cases hw : LawvereBase.toDist w = ⊤
    · simp [hw]
    simp only [hv, hw, or_self, ↓reduceIte, ENNReal.toReal_add hv hw, map_add, neg_add,
      Real.exp_add]
  map_iso _ _ hvw hwv := by rw [le_antisymm hvw hwv]

/-- **Section 3.1's classification of size functions fails as stated.** There is a real-valued
size function on `[0, ∞]` that is neither `e^{-tx}` for a real `t` nor the `t = ∞` function
`expSizeTop`. It is `e^{-g(x)}` for a wild additive `g`. -/
theorem exists_size_ne_exp :
    ∃ s : SizeFunction LawvereBase ℝ,
      (∀ t : ℝ, s.toFun ≠ (expSize t).toFun) ∧ s.toFun ≠ expSizeTop.toFun := by
  obtain ⟨g, hg₁, hg₂⟩ := exists_rat_linear_one_sqrt_two
  let s := additiveSize g.toAddMonoidHom
  have hs : ∀ x : ℝ, 0 ≤ x → s.toFun (LawvereBase.ofDist (ENNReal.ofReal x)) = Real.exp (-g x) :=
    fun x hx => by simp [s, additiveSize, ENNReal.toReal_ofReal hx]
  have hs₁ := hs 1 zero_le_one
  have hs₂ := hs (Real.sqrt 2) (Real.sqrt_nonneg 2)
  rw [hg₁, neg_zero, Real.exp_zero] at hs₁
  rw [hg₂] at hs₂
  refine ⟨s, fun t ht => ?_, fun ht => ?_⟩
  · have h₁ := congrFun ht (LawvereBase.ofDist (ENNReal.ofReal 1))
    have h₂ := congrFun ht (LawvereBase.ofDist (ENNReal.ofReal (Real.sqrt 2)))
    simp only [expSize, expScaled, LawvereBase.toDist_ofDist, ENNReal.ofReal_ne_top,
      ↓reduceIte, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg 2)] at h₁ h₂
    rw [hs₁, mul_one, eq_comm, Real.exp_eq_one_iff, neg_eq_zero] at h₁
    rw [hs₂, h₁, zero_mul, neg_zero, Real.exp_eq_exp] at h₂
    norm_num at h₂
  · have h₁ := congrFun ht (LawvereBase.ofDist (ENNReal.ofReal 1))
    simp only [expSizeTop, LawvereBase.toDist_ofDist, ENNReal.ofReal_eq_zero] at h₁
    rw [hs₁] at h₁
    simp at h₁

end TextMagnitude
