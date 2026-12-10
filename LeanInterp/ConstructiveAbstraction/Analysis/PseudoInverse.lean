import Mathlib

/-!
# Minimum-norm solutions and the smoothness of the pseudo-inverse under constant rank

Let `A : E → W` be a linear map from a real inner product space and let `c` lie in its range.
The equation `A v = c` may have many solutions. Exactly one of them is shortest: the
**minimum-norm solution**. It is the Moore-Penrose pseudo-inverse applied to `c`, written `A† c`.
It is also the only solution orthogonal to the kernel of `A`.

The pseudo-inverse is not continuous in general: it jumps where the rank drops. This file proves
the classical fact that it is smooth where the rank is locally constant. If `H(x)` depends `Cⁿ` on
a parameter `x`, has locally constant rank, and `c(x)` depends `Cⁿ` on `x` and lies in the range of
`H(x)`, then the minimum-norm solution of `H(x) v = c(x)` depends `Cⁿ` on `x`.

The proof reduces to the surjective case. When `M` is onto, its minimum-norm right inverse has
the closed form `M† = Mᵀ (M Mᵀ)⁻¹`, and every factor is smooth. Near a point of constant rank we
compose `H(x)` with a fixed linear map `π` onto a space of the right dimension. Then `π ∘ H(x)` is
onto, it has the same kernel as `H(x)`, and the two equations have the same minimum-norm solution.

Only the inner product of the domain matters: the target `W` is any finite-dimensional normed
space. This is the form that Theorem 5 of Zhu, Garrido Mejia and Janzing needs, where the target
`ℝ^k̄ × ℝ^k̄` carries no preferred inner product.

## Main declarations

* `IsMinNormSolution`: `v` solves `A v = c` and no solution is shorter.
* `isMinNormSolution_iff`: the minimum-norm solution is the solution orthogonal to the kernel.
* `IsMinNormSolution.unique`, `exists_isMinNormSolution`: it exists and is unique.
* `minNormRightInverse`: the closed form `Mᵀ (M Mᵀ)⁻¹` for a surjective `M`.
* `contDiffAt_minNormRightInverse`: this closed form is smooth on surjective maps.
* `contDiffAt_of_isMinNormSolution`, `contDiff_of_isMinNormSolution`: under locally constant
  rank, the minimum-norm solution map is as smooth as the data.
-/

namespace ConstructiveAbstraction

open ContinuousLinearMap Filter Module Set
open scoped InnerProductSpace Topology

/-! ## Minimum-norm solutions -/

section MinNorm

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The vector `v` is a **minimum-norm solution** of `A v = c`: it solves the equation and no
solution is shorter. When `c` lies in the range of `A`, this vector is `A† c`, the Moore-Penrose
pseudo-inverse of `A` applied to `c`. -/
def IsMinNormSolution (A : E →L[ℝ] W) (c : W) (v : E) : Prop :=
  A v = c ∧ ∀ w, A w = c → ‖v‖ ≤ ‖w‖

/-- A vector `v` that is no longer than any `v - t k` is orthogonal to `k`. -/
theorem inner_eq_zero_of_forall_norm_le_norm_sub_smul {v k : E}
    (h : ∀ t : ℝ, ‖v‖ ≤ ‖v - t • k‖) : ⟪v, k⟫_ℝ = 0 := by
  set a := ⟪v, k⟫_ℝ
  set m := ‖k‖ ^ 2
  -- Squaring `‖v‖ ≤ ‖v - t k‖` gives `2 t a ≤ t² m` for every `t`.
  have hquad : ∀ t : ℝ, 2 * t * a ≤ t ^ 2 * m := fun t ↦ by
    have hsq := pow_le_pow_left₀ (norm_nonneg v) (h t) 2
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hsq
    linarith
  -- Write `a = t (m + 1)`. The choice `t = a / (m + 1)` gives `t² (m + 2) ≤ 0`, so `t = 0`.
  have hm : 0 ≤ m := by positivity
  set t := a / (m + 1)
  have ha : a = t * (m + 1) := (div_mul_cancel₀ a (by positivity)).symm
  have key := hquad t
  rw [ha] at key
  have ht : t = 0 := by nlinarith [sq_nonneg t]
  rw [ha, ht, zero_mul]

/-- **The minimum-norm solution is the solution orthogonal to the kernel.** A solution `v` of
`A v = c` is shortest exactly when it is orthogonal to every `k` with `A k = 0`. -/
theorem isMinNormSolution_iff {A : E →L[ℝ] W} {c : W} {v : E} :
    IsMinNormSolution A c v ↔ A v = c ∧ ∀ k, A k = 0 → ⟪v, k⟫_ℝ = 0 := by
  refine ⟨fun ⟨hv, hmin⟩ ↦ ⟨hv, fun k hk ↦ ?_⟩, fun ⟨hv, horth⟩ ↦ ⟨hv, fun w hw ↦ ?_⟩⟩
  · exact inner_eq_zero_of_forall_norm_le_norm_sub_smul fun t ↦
      hmin _ (by rw [map_sub, map_smul, hk, smul_zero, sub_zero, hv])
  · -- `w - v` lies in the kernel, so `‖w‖² = ‖v‖² + ‖w - v‖²` by Pythagoras.
    have hk : A (w - v) = 0 := by rw [map_sub, hw, hv, sub_self]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_real (horth _ hk)
    rw [add_sub_cancel] at hpyth
    exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖w - v‖]) (norm_nonneg w)

/-- **Uniqueness.** An equation has at most one minimum-norm solution. -/
theorem IsMinNormSolution.unique {A : E →L[ℝ] W} {c : W} {v v' : E}
    (hv : IsMinNormSolution A c v) (hv' : IsMinNormSolution A c v') : v = v' := by
  rw [isMinNormSolution_iff] at hv hv'
  have hk : A (v - v') = 0 := by rw [map_sub, hv.1, hv'.1, sub_self]
  -- `v - v'` lies in the kernel and is orthogonal to it, so it is zero.
  have h : ⟪v - v', v - v'⟫_ℝ = 0 := by
    rw [inner_sub_left, hv.2 _ hk, hv'.2 _ hk, sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h)

/-- Two maps with the same kernel have the same minimum-norm solutions, as long as both
solve their own equation. -/
theorem IsMinNormSolution.of_ker_eq {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {A : E →L[ℝ] W} {B : E →L[ℝ] W'} {c : W} {d : W'} {v : E} (hv : IsMinNormSolution A c v)
    (hker : ∀ k, B k = 0 ↔ A k = 0) (hBv : B v = d) : IsMinNormSolution B d v := by
  rw [isMinNormSolution_iff] at hv ⊢
  exact ⟨hBv, fun k hk ↦ hv.2 k ((hker k).mp hk)⟩

/-- **Existence.** In a finite-dimensional space, every solvable equation `A v = c` has a
minimum-norm solution: the orthogonal projection of any solution onto the orthogonal complement
of the kernel. -/
theorem exists_isMinNormSolution [FiniteDimensional ℝ E] {A : E →L[ℝ] W} {c : W}
    (hc : c ∈ range A) : ∃ v, IsMinNormSolution A c v := by
  obtain ⟨w, hw⟩ := hc
  set K := LinearMap.ker (A : E →ₗ[ℝ] W)
  -- Split `w = y + v` with `y` in the kernel and `v` orthogonal to it.
  obtain ⟨y, hy, v, hv, rfl⟩ := K.exists_add_mem_mem_orthogonal w
  refine ⟨v, isMinNormSolution_iff.mpr ⟨?_, fun k hk ↦ ?_⟩⟩
  · have hy' : A y = 0 := hy
    rw [← hw, map_add, hy', zero_add]
  · exact Submodule.inner_left_of_mem_orthogonal hk hv

end MinNorm

/-! ## The minimum-norm right inverse of a surjective map -/

section Surjective

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

/-- The adjoint, as a real-linear continuous map. Over `ℝ` it is linear (not only
conjugate-linear), so it is smooth. -/
noncomputable def adjointCLM : (E →L[ℝ] U) →L[ℝ] (U →L[ℝ] E) :=
  LinearMap.toContinuousLinearMap
    { toFun := adjoint
      map_add' := map_add adjoint
      map_smul' := fun r A ↦ by
        rw [LinearIsometryEquiv.map_smulₛₗ, RingHom.id_apply, conj_trivial] }

/-- `adjointCLM` is the adjoint. -/
@[simp]
theorem adjointCLM_apply (A : E →L[ℝ] U) : adjointCLM A = adjoint A := rfl

/-- The **Gram map** `M Mᵀ` of `M`. It is invertible exactly when `M` is onto. -/
noncomputable def gram (M : E →L[ℝ] U) : U →L[ℝ] U := M ∘L adjoint M

/-- The Gram map of a surjective map is invertible. -/
theorem isInvertible_gram {M : E →L[ℝ] U} (hM : Function.Surjective M) :
    (gram M).IsInvertible := by
  -- `M Mᵀ y = 0` gives `‖Mᵀ y‖² = 0`, then `⟪y, M x⟫ = 0` for all `x`, then `y = 0`.
  have hinj : Function.Injective (gram M) := by
    rw [gram, coe_comp, self_comp_adjoint_injective_iff, injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x, rfl⟩ := hM y
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← adjoint_inner_left, hy, inner_zero_left]
  let e : U ≃ₗ[ℝ] U := LinearEquiv.ofInjectiveEndo (gram M : U →ₗ[ℝ] U) hinj
  exact ⟨e.toContinuousLinearEquiv, by ext; rfl⟩

/-- The **minimum-norm right inverse** `M† = Mᵀ (M Mᵀ)⁻¹` of a surjective map `M`. It is the
Moore-Penrose pseudo-inverse of `M`. For a map that is not onto the formula still makes sense, but
`ContinuousLinearMap.inverse` returns `0` and the result means nothing. -/
noncomputable def minNormRightInverse (M : E →L[ℝ] U) : U →L[ℝ] E :=
  adjoint M ∘L (gram M).inverse

/-- `M† b` is the minimum-norm solution of `M v = b` when `M` is onto. -/
theorem isMinNormSolution_minNormRightInverse {M : E →L[ℝ] U} (hM : Function.Surjective M)
    (b : U) : IsMinNormSolution M b (minNormRightInverse M b) := by
  refine isMinNormSolution_iff.mpr ⟨?_, fun k hk ↦ ?_⟩
  · exact (isInvertible_gram hM).self_apply_inverse b
  · rw [minNormRightInverse, comp_apply, adjoint_inner_left, hk, inner_zero_right]

/-- **The pseudo-inverse is smooth on surjective maps.** If `M(x)` depends `Cⁿ` on `x` and
`M(x₀)` is onto, then `x ↦ M(x)†` is `Cⁿ` at `x₀`. -/
theorem contDiffAt_minNormRightInverse {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} {M : X → E →L[ℝ] U} {x₀ : X} (hM : ContDiffAt ℝ n M x₀)
    (hsurj : Function.Surjective (M x₀)) :
    ContDiffAt ℝ n (fun x ↦ minNormRightInverse (M x)) x₀ := by
  have hadj : ContDiffAt ℝ n (fun x ↦ adjoint (M x)) x₀ :=
    (adjointCLM (E := E) (U := U)).contDiff.contDiffAt.comp x₀ hM
  have hgram : ContDiffAt ℝ n (fun x ↦ gram (M x)) x₀ := hM.clm_comp hadj
  obtain ⟨e, he⟩ := isInvertible_gram hsurj
  have hinvAt : ContDiffAt ℝ n inverse (gram (M x₀)) := he ▸ contDiffAt_map_inverse e
  have hinv : ContDiffAt ℝ n (inverse ∘ fun x ↦ gram (M x)) x₀ := hinvAt.comp x₀ hgram
  exact hadj.clm_comp hinv

/-- Surjectivity is an open condition: if `M(x)` is continuous at `x₀` and `M(x₀)` is onto, then
`M(x)` is onto for every `x` near `x₀`. -/
theorem eventually_surjective {X : Type*} [TopologicalSpace X] {M : X → E →L[ℝ] U} {x₀ : X}
    (hM : ContinuousAt M x₀) (hsurj : Function.Surjective (M x₀)) :
    ∀ᶠ x in 𝓝 x₀, Function.Surjective (M x) := by
  have hgram : ContinuousAt (fun x ↦ gram (M x)) x₀ :=
    hM.clm_comp ((adjointCLM.continuous.continuousAt).comp hM)
  filter_upwards [hgram.eventually ((isInvertible_gram hsurj).eventually_nhds)] with x hx
  intro b
  exact ⟨adjoint (M x) ((gram (M x)).inverse b), hx.self_apply_inverse b⟩

end Surjective

/-! ## Constant rank -/

section ConstantRank

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- For every linear map `A` there is a linear map `π` onto a Euclidean space of dimension
`rank A` such that `π ∘ A` is onto. Think of `π` as reading off `rank A` independent rows. -/
theorem exists_surjective_comp (A : E →L[ℝ] W) :
    ∃ π : W →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ (LinearMap.range (A : E →ₗ[ℝ] W)))),
      Function.Surjective (π ∘L A) := by
  set R := LinearMap.range (A : E →ₗ[ℝ] W)
  -- A left inverse of the inclusion `R → W`, followed by an isomorphism `R ≃ ℝ^r`.
  obtain ⟨proj, hproj⟩ := LinearMap.exists_leftInverse_of_injective R.subtype R.ker_subtype
  let e : R ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ R)) := LinearEquiv.ofFinrankEq _ _ (by simp)
  refine ⟨(e.toLinearMap ∘ₗ proj).toContinuousLinearMap, fun u ↦ ?_⟩
  obtain ⟨x, hx⟩ := (e.symm u).property
  have hx' : A x = (e.symm u : W) := hx
  have hpx : proj (A x) = e.symm u := by
    rw [hx']
    exact LinearMap.congr_fun hproj (e.symm u)
  refine ⟨x, ?_⟩
  simp only [comp_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
    LinearEquiv.coe_toLinearMap, Function.comp_apply, hpx, LinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ W] in
/-- If `π ∘ A` is onto a space of dimension `rank A`, then `π ∘ A` and `A` have the same
kernel. -/
theorem ker_comp_eq_of_surjective {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] {A : E →L[ℝ] W} {π : W →L[ℝ] U}
    (hsurj : Function.Surjective (π ∘L A))
    (hrank : finrank ℝ (LinearMap.range (A : E →ₗ[ℝ] W)) = finrank ℝ U) :
    LinearMap.ker ((π ∘L A : E →L[ℝ] U) : E →ₗ[ℝ] U) = LinearMap.ker (A : E →ₗ[ℝ] W) := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq (fun k hk ↦ ?_) ?_
  · simp only [LinearMap.mem_ker, coe_coe, comp_apply] at hk ⊢
    rw [hk, map_zero]
  · -- Rank-nullity for both maps; both ranks equal `dim U`.
    have h1 := LinearMap.finrank_range_add_finrank_ker (A : E →ₗ[ℝ] W)
    have h2 := LinearMap.finrank_range_add_finrank_ker ((π ∘L A : E →L[ℝ] U) : E →ₗ[ℝ] U)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h2
    omega

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
  {H : X → E →L[ℝ] W} {c : X → W} {v : X → E}

/-- **The pseudo-inverse is smooth under locally constant rank.** Let `H(x)` and `c(x)` depend `Cⁿ`
on `x` near `x₀`, let the rank of `H(x)` be constant near `x₀`, and let `v(x)` be the minimum-norm
solution of `H(x) v = c(x)`, that is `v(x) = H(x)† c(x)`. Then `v` is `Cⁿ` at `x₀`.

The hypothesis `IsMinNormSolution` includes that `c(x)` lies in the range of `H(x)`. -/
theorem contDiffAt_of_isMinNormSolution {x₀ : X} (hH : ContDiffAt ℝ n H x₀)
    (hc : ContDiffAt ℝ n c x₀)
    (hrank : ∀ᶠ x in 𝓝 x₀, finrank ℝ (LinearMap.range (H x : E →ₗ[ℝ] W)) =
      finrank ℝ (LinearMap.range (H x₀ : E →ₗ[ℝ] W)))
    (hv : ∀ᶠ x in 𝓝 x₀, IsMinNormSolution (H x) (c x) (v x)) : ContDiffAt ℝ n v x₀ := by
  -- Read off `rank H(x₀)` independent rows with `π`, so that `M(x) = π ∘ H(x)` is onto.
  obtain ⟨π, hπ⟩ := exists_surjective_comp (H x₀)
  set M := fun x ↦ π ∘L H x
  have hM : ContDiffAt ℝ n M x₀ := contDiffAt_const.clm_comp hH
  -- The closed form `M(x)† (π c(x))` is smooth.
  have hformula : ContDiffAt ℝ n (fun x ↦ minNormRightInverse (M x) (π (c x))) x₀ :=
    (contDiffAt_minNormRightInverse hM hπ).clm_apply (π.contDiff.contDiffAt.comp x₀ hc)
  refine hformula.congr_of_eventuallyEq ?_
  -- Near `x₀`, `v(x)` equals the closed form.
  filter_upwards [hrank, hv, eventually_surjective hM.continuousAt hπ] with x hxr hxv hxs
  have hker := ker_comp_eq_of_surjective hxs (by rw [hxr, finrank_euclideanSpace_fin])
  -- `M(x)` and `H(x)` have the same kernel, so `v(x)` is also shortest for `M(x)`.
  have hkerIff : ∀ k, M x k = 0 ↔ H x k = 0 := fun k ↦ by
    have hk := SetLike.ext_iff.mp hker k
    simpa only [LinearMap.mem_ker, coe_coe] using hk
  have hvM : IsMinNormSolution (M x) (π (c x)) (v x) :=
    hxv.of_ker_eq hkerIff (by rw [comp_apply, hxv.1])
  exact hvM.unique (isMinNormSolution_minNormRightInverse hxs _)

/-- **The pseudo-inverse is smooth under constant rank**, global form. If `H` and `c` are `Cⁿ`,
the rank of `H(x)` does not depend on `x`, and `v(x) = H(x)† c(x)` is the minimum-norm solution of
`H(x) v = c(x)` for every `x`, then `v` is `Cⁿ`. -/
theorem contDiff_of_isMinNormSolution (hH : ContDiff ℝ n H) (hc : ContDiff ℝ n c)
    (hrank : ∀ x y, finrank ℝ (LinearMap.range (H x : E →ₗ[ℝ] W)) =
      finrank ℝ (LinearMap.range (H y : E →ₗ[ℝ] W)))
    (hv : ∀ x, IsMinNormSolution (H x) (c x) (v x)) : ContDiff ℝ n v :=
  contDiff_iff_contDiffAt.mpr fun x₀ ↦ contDiffAt_of_isMinNormSolution hH.contDiffAt hc.contDiffAt
    (Eventually.of_forall fun x ↦ hrank x x₀) (Eventually.of_forall hv)

end ConstantRank

end ConstructiveAbstraction
