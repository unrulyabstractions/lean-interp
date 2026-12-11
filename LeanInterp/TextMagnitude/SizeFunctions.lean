import LeanInterp.TextMagnitude.Magnitude
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.Real.Irrational

/-!
# Size functions on `[0, ∞]` (Section 3.1)

Section 3.1 (the paragraph titled "Definition") says: "For `V = [0, ∞]`, every size function
is of the form `‖x‖_t = e^{-tx}` for some `t ∈ ℝ ∪ {∞}`." Here `[0, ∞]` is the monoidal
preorder `LawvereBase` of `Enrichment.lean`. A size function sends `0` to `1` and sums to
products.

The functions `e^{-tx}` are size functions. So is the function for `t = ∞`, which is `1` at
`0` and `0` elsewhere. But the claim that there are no others is false as stated. The
equation `g(x + y) = g(x) + g(y)` has solutions other than `g(x) = t x`. Each such solution
gives a size function `e^{-g(x)}`. Measurability or monotonicity of the size function would
rule these out. The paper assumes neither.

We build one. Over the rationals, `1` and `√2` are linearly independent. So some `ℚ`-linear
map `g : ℝ → ℝ` has `g 1 = 0` and `g √2 = 1`. Then `‖x‖ = e^{-g(x)}`, with `‖∞‖ = 0`, is a
size function with real values. It equals `1` at `x = 1`. Among the `e^{-tx}` with real `t`,
this forces `t = 0`, but our function is not `1` at `x = √2`. The `t = ∞` function is `0` at
`x = 1`, so it does not match either.

The rest of the paper does not depend on the claim. It only uses `e^{-tx}` for `t > 0`.

Main declarations:

* `expSize`, `expSizeTop`: the size functions `e^{-tx}` (`t ∈ ℝ`, from `Magnitude`) and the
  case `t = ∞`.
* `exists_rat_linear_one_sqrt_two`: a `ℚ`-linear `g : ℝ → ℝ` with `g 1 = 0`, `g √2 = 1`.
* `additiveSize`: the size function `e^{-g(x)}` of an additive map `g`.
  `additiveSize_mulLeft` recovers `e^{-tx}` from `g(x) = t x`.
* `exists_size_ne_exp`: a size function on `[0, ∞]` that is not `e^{-tx}` for any
  `t ∈ ℝ ∪ {∞}`.
-/

namespace TextMagnitude

open scoped ENNReal

/-- **The size function for `t = ∞`** (Section 3.1): `‖0‖ = 1` and `‖x‖ = 0` for `x > 0`.
Pointwise, `e^{-tx}` tends to it as `t → ∞`. We do not need that limit and do not prove it. -/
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
  -- On the span of `1` and `√2`, take the coordinate of `√2`.
  let coord : Submodule.span ℚ (Set.range ![(1 : ℝ), Real.sqrt 2]) →ₗ[ℚ] ℝ :=
    Algebra.linearMap ℚ ℝ ∘ₗ Finsupp.lapply 1 ∘ₗ hli.repr
  -- Extend it to all of `ℝ`.
  obtain ⟨g, hg⟩ := LinearMap.exists_extend coord
  -- On each of the two spanning vectors, `g` is that coordinate.
  have key : ∀ i : Fin 2,
      g (![(1 : ℝ), Real.sqrt 2] i) = ((Finsupp.single i (1 : ℚ) 1 : ℚ) : ℝ) := by
    intro i
    have hmem : ![(1 : ℝ), Real.sqrt 2] i ∈
        Submodule.span ℚ (Set.range ![(1 : ℝ), Real.sqrt 2]) :=
      Submodule.subset_span ⟨i, rfl⟩
    have hgi := LinearMap.congr_fun hg ⟨_, hmem⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at hgi
    rw [hgi]
    simp [coord, hli.repr_eq_single i ⟨_, hmem⟩ rfl]
  exact ⟨g, by simpa using key 0, by simpa using key 1⟩

/-- **The size function `e^{-g(x)}`** of an additive map `g : ℝ → ℝ`, with `‖∞‖ = 0`. The
size functions `e^{-tx}` are the case `g(x) = t x` (`additiveSize_mulLeft`). -/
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

/-- With `g(x) = t x`, `additiveSize` is the size function `e^{-tx}`. -/
theorem additiveSize_mulLeft (t : ℝ) :
    (additiveSize (AddMonoidHom.mulLeft t)).toFun = (expSize t).toFun := by
  funext v
  simp [additiveSize, expSize, expScaled]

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
  -- The point `x = 1` of `[0, ∞]`, where `s` is `1`.
  let one : LawvereBase := LawvereBase.ofDist (ENNReal.ofReal 1)
  refine ⟨s, fun t ht => ?_, fun ht => ?_⟩
  · -- Agreement at `x = 1` forces `t = 0`; then agreement at `x = √2` fails.
    have h₁ := congrFun ht one
    have h₂ := congrFun ht (LawvereBase.ofDist (ENNReal.ofReal (Real.sqrt 2)))
    simp only [one, expSize, expScaled, LawvereBase.toDist_ofDist, ENNReal.ofReal_ne_top,
      ↓reduceIte, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg 2)] at h₁ h₂
    rw [hs₁, mul_one, eq_comm, Real.exp_eq_one_iff, neg_eq_zero] at h₁
    rw [hs₂, h₁, zero_mul, neg_zero, Real.exp_eq_exp] at h₂
    norm_num at h₂
  · -- The `t = ∞` function is `0` at `x = 1`, but `s` is `1` there.
    have h₁ := congrFun ht one
    simp only [one, expSizeTop, LawvereBase.toDist_ofDist, ENNReal.ofReal_eq_zero] at h₁
    rw [hs₁] at h₁
    simp at h₁

end TextMagnitude
