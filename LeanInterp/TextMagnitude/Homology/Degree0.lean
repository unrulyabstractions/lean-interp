import LeanInterp.TextMagnitude.Homology.Complex
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Magnitude homology in degree 0 (after Remark 3.15, item 1)

The paper states that `H_{0,0}(M)` is the free abelian group on the texts `ob(M)`, and that
`H_{0,ℓ}(M) = 0` for `ℓ > 0` (citing Leinster and Shulman, Theorem 4.1). We prove both
directly for `M`.

A generator of degree `0` is a single text `(y₀)`. Its length is the empty sum `0`. So
`G_{0,0}` is the set of all texts and `G_{0,ℓ}` is empty for `ℓ > 0`. In degrees `0` and `1`
there is nothing to delete, so the differentials into and out of degree `0` are zero, and
`H_{0,ℓ} = MC_{0,ℓ}`.

The file also proves a general tool (`homologyEquivOfKerEq`): when every chain is a cycle and
the boundaries are the kernel of a surjective map `g`, homology is the target of `g`.
`Degree1` uses it as well.

Main declarations:

* `LanguageModel.boundary_zero`: the differential `∂_1` is zero.
* `LanguageModel.homologyZeroZeroEquiv`, `LanguageModel.basisHomologyZeroZero`:
  `H_{0,0} ≅ ℤ[ob(M)]`, with the class of each one-point tuple `(x)` as basis vector.
* `LanguageModel.finrank_homology_zero_zero`: `rank H_{0,0} = #ob(M)`.
* `LanguageModel.subsingleton_homology_zero`: `H_{0,ℓ} = 0` for `ℓ > 0`.
-/

namespace TextMagnitude

open scoped ENNReal NNReal

namespace LanguageModel

variable {A : Type*} [Fintype A] (p : LanguageModel A) {N : ℕ}

/-! ### Homology from a kernel -/

/-- **Computing homology from a kernel.** Suppose every chain of degree `k` is a cycle, and
the boundaries are exactly the kernel of a surjective linear map `g : MC_{k,ℓ} → V`. Then
`g` induces an isomorphism `H_{k,ℓ} ≅ V`. -/
noncomputable def homologyEquivOfKerEq {k : ℕ} {ℓ : ℝ≥0} {V : Type*} [AddCommGroup V]
    [Module ℤ V] (g : p.Chains N k ℓ →ₗ[ℤ] V) (hg : Function.Surjective g)
    (hcycles : p.cycles N k ℓ = ⊤) (hker : LinearMap.ker g = p.boundaries N k ℓ) :
    p.Homology N k ℓ ≃ₗ[ℤ] V :=
  let f := g.comp (p.cycles N k ℓ).subtype
  have hf : Function.Surjective f := fun v => by
    obtain ⟨c, rfl⟩ := hg v
    exact ⟨⟨c, hcycles ▸ Submodule.mem_top⟩, rfl⟩
  have hkerf : (p.boundaries N k ℓ).comap (p.cycles N k ℓ).subtype = LinearMap.ker f := by
    rw [LinearMap.ker_comp, hker]
  (Submodule.quotEquivOfEq _ _ hkerf).trans (f.quotKerEquivOfSurjective hf)

/-- The isomorphism of `homologyEquivOfKerEq` sends the class of a cycle `c` to `g c`. -/
theorem homologyEquivOfKerEq_mk {k : ℕ} {ℓ : ℝ≥0} {V : Type*} [AddCommGroup V] [Module ℤ V]
    (g : p.Chains N k ℓ →ₗ[ℤ] V) (hg : Function.Surjective g)
    (hcycles : p.cycles N k ℓ = ⊤) (hker : LinearMap.ker g = p.boundaries N k ℓ)
    (c : p.cycles N k ℓ) :
    p.homologyEquivOfKerEq g hg hcycles hker (Submodule.Quotient.mk c) = g c := by
  simp only [homologyEquivOfKerEq, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  rfl

/-- **Homology vanishes without generators.** If `G_{k,ℓ}` is empty, then `H_{k,ℓ} = 0`. -/
theorem subsingleton_homology_of_isEmpty {k : ℕ} {ℓ : ℝ≥0}
    (h : IsEmpty (p.Generator N k ℓ)) : Subsingleton (p.Homology N k ℓ) :=
  inferInstance

/-! ### The differential out of degree 1 -/

/-- **`∂_1 = 0`**. A pair `(y₀, y₁)` has no inner entry, so it has no faces. -/
theorem boundary_zero (ℓ : ℝ≥0) : p.boundary N 0 ℓ = 0 := by
  refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    boundary_single, boundaryOfTuple]
  simp [face, isInnerIndex_iff]

/-- In degree `1` every chain is a cycle. -/
theorem cycles_one (ℓ : ℝ≥0) : p.cycles N 1 ℓ = ⊤ := by
  change LinearMap.ker (p.boundary N 0 ℓ) = ⊤
  rw [boundary_zero, LinearMap.ker_zero]

/-- In degree `0` the only boundary is `0`. -/
theorem boundaries_zero (ℓ : ℝ≥0) : p.boundaries N 0 ℓ = ⊥ := by
  rw [boundaries, boundary_zero, LinearMap.range_zero]

/-! ### Generators of degree 0 -/

/-- A one-point tuple `(y₀)` is a generator of length `ℓ` exactly when `ℓ = 0`: its length is
the empty sum. -/
theorem isGenerator_zero_iff {ℓ : ℝ≥0} {y : Fin 1 → Text A N} :
    p.IsGenerator 0 ℓ y ↔ ℓ = 0 := by
  simp [IsGenerator, eq_comm]

/-- **`G_{0,0} = ob(M)`**: a generator of degree `0` and length `0` is a single text. -/
def generatorZeroEquiv : p.Generator N 0 0 ≃ Text A N where
  toFun y := y.val 0
  invFun x := ⟨fun _ => x, p.isGenerator_zero_iff.2 rfl⟩
  left_inv y := Subtype.ext (funext fun i => by rw [Fin.fin_one_eq_zero i])
  right_inv _ := rfl

/-- **`G_{0,ℓ} = ∅` for `ℓ > 0`.** -/
theorem isEmpty_generator_zero {ℓ : ℝ≥0} (hℓ : 0 < ℓ) : IsEmpty (p.Generator N 0 ℓ) :=
  ⟨fun y => hℓ.ne' (p.isGenerator_zero_iff.1 y.property)⟩

/-! ### Homology in degree 0 -/

/-- **`H_{0,0}(M) ≅ ℤ[ob(M)]`** (after Remark 3.15, item 1). Every chain of degree `0` is a
cycle and no nonzero chain is a boundary, so `H_{0,0} = MC_{0,0}`, the free group on the
texts. -/
noncomputable def homologyZeroZeroEquiv : p.Homology N 0 0 ≃ₗ[ℤ] (Text A N →₀ ℤ) :=
  let g := (Finsupp.domLCongr p.generatorZeroEquiv : p.Chains N 0 0 ≃ₗ[ℤ] _)
  p.homologyEquivOfKerEq g.toLinearMap g.surjective (p.cycles_zero 0)
    (by rw [LinearEquiv.ker, boundaries_zero])

/-- **The basis of `H_{0,0}(M)` indexed by the texts** (after Remark 3.15, item 1). -/
noncomputable def basisHomologyZeroZero : Module.Basis (Text A N) ℤ (p.Homology N 0 0) :=
  Finsupp.basisSingleOne.map p.homologyZeroZeroEquiv.symm

/-- The basis vector of `H_{0,0}` for a text `x` is the class of the one-point tuple `(x)`. -/
theorem basisHomologyZeroZero_apply (x : Text A N) :
    p.basisHomologyZeroZero x = Submodule.Quotient.mk
      ⟨Finsupp.single (p.generatorZeroEquiv.symm x) 1, Submodule.mem_top⟩ := by
  rw [basisHomologyZeroZero, Module.Basis.map_apply, LinearEquiv.symm_apply_eq,
    homologyZeroZeroEquiv, homologyEquivOfKerEq_mk]
  simp

/-- **`rank H_{0,0}(M) = #ob(M)`**, the number of texts. -/
theorem finrank_homology_zero_zero :
    Module.finrank ℤ (p.Homology N 0 0) = Fintype.card (Text A N) := by
  rw [p.homologyZeroZeroEquiv.finrank_eq, Module.finrank_finsupp_self]

/-- **`H_{0,ℓ}(M) = 0` for `ℓ > 0`** (after Remark 3.15, item 1). There are no generators. -/
theorem subsingleton_homology_zero {ℓ : ℝ≥0} (hℓ : 0 < ℓ) :
    Subsingleton (p.Homology N 0 ℓ) :=
  p.subsingleton_homology_of_isEmpty (p.isEmpty_generator_zero hℓ)

/-- `rank H_{0,ℓ}(M) = 0` for `ℓ > 0`. -/
theorem finrank_homology_zero_of_pos {ℓ : ℝ≥0} (hℓ : 0 < ℓ) :
    Module.finrank ℤ (p.Homology N 0 ℓ) = 0 :=
  haveI := p.subsingleton_homology_zero (N := N) hℓ
  Module.finrank_zero_of_subsingleton

end LanguageModel

end TextMagnitude
