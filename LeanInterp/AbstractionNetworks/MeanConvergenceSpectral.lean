import Mathlib

/-!
# Powers of an averaged power-bounded operator converge

D'Acunto, Di Lorenzo and Barbarossa, Section 6.6 (the linear algebra behind Theorem 25).

The mean dynamics of the paper is a linear map `M` that is applied again and again. We show that
its powers converge, from the following two facts.

* `M` is **power-bounded**: the norms of `M^t x` stay below a fixed multiple of `‖x‖`.
* `M` is **averaged**: `M = a I + (1 - a) T` for some `0 < a < 1` and a power-bounded `T`.

The proof goes through the complex eigenvalues. Over `ℂ` the space splits into generalized
eigenspaces. On the eigenspace of `μ` with `|μ| < 1` the powers tend to zero. Power-boundedness
rules out `|μ| > 1`, and averaging rules out `|μ| = 1` unless `μ = 1`. On the generalized eigenspace
of `1`, power-boundedness forces `M` to be the identity. A real operator is handled through its
complexified matrix.

## Main declarations

* `IsPowerBounded`: the powers of a linear map are uniformly bounded.
* `tendsto_pow_apply_of_peripheral`: over `ℂ`, a power-bounded map whose only eigenvalue of modulus
  one is `1` has convergent powers.
* `peripheral_of_averaged`: an averaged map has no eigenvalue of modulus one other than `1`.
* `tendsto_pow_apply_of_averaged`: over `ℝ`, the powers of an averaged power-bounded map converge.
-/

namespace AbstractionNetworks

open Filter Topology Module

/-- A linear map is **power-bounded** when one constant `C` bounds all its powers:
`‖f^t x‖ ≤ C ‖x‖` for every `t` and every `x`. -/
def IsPowerBounded {𝕜 V : Type*} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
    (f : V →ₗ[𝕜] V) : Prop :=
  ∃ C : ℝ, ∀ (t : ℕ) (x : V), ‖(f ^ t) x‖ ≤ C * ‖x‖

/-! ## A scalar recursion with a vanishing forcing term -/

/-- If `u (t + 1) ≤ r u t + ε t` with `0 ≤ r < 1` and `ε t → 0`, then `u t → 0` for nonnegative
`u`. Each step shrinks `u` by the factor `r`, and the forcing term dies out. -/
theorem tendsto_zero_of_le_mul_add {u ε : ℕ → ℝ} {r : ℝ} (hu : ∀ t, 0 ≤ u t) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hε : Tendsto ε atTop (𝓝 0)) (hrec : ∀ t, u (t + 1) ≤ r * u t + ε t) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hgap : 0 < δ * (1 - r) / 2 := by have := sub_pos.2 hr1; positivity
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hε _ hgap
  have hsmall : ∀ t ≥ T, ε t ≤ δ * (1 - r) / 2 := fun t ht ↦
    (le_abs_self _).trans (by simpa [Real.dist_eq] using (hT t ht).le)
  have hbound : ∀ k, u (T + k) ≤ r ^ k * u T + δ / 2 := by
    intro k
    induction k with
    | zero => simp; linarith
    | succ k ih =>
      have h1 := hrec (T + k)
      have h2 := hsmall (T + k) (Nat.le_add_right T k)
      rw [← add_assoc, pow_succ]
      nlinarith
  have hgeom : Tendsto (fun k ↦ r ^ k * u T) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (u T)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hgeom _ (half_pos hδ)
  refine ⟨T + K, fun t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hk := hK (K + k) (Nat.le_add_right K k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr0 _) (hu T))] at hk
  have hb := hbound (K + k)
  rw [← add_assoc] at hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu _)]
  linarith

/-! ## Complex operators -/

section Complex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : V →ₗ[ℂ] V}

/-- The powers of a map act on an eigenvector by powers of its eigenvalue. -/
theorem pow_apply_of_eigen {μ : ℂ} {v : V} (h : f v = μ • v) (t : ℕ) :
    (f ^ t) v = μ ^ t • v := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, mul_apply_eq_comp, h, map_smul, ih, smul_smul, pow_succ']

/-- A power-bounded map has no eigenvalue of modulus larger than one. -/
theorem norm_le_one_of_eigen (hf : IsPowerBounded f) {μ : ℂ} {v : V} (hv : v ≠ 0)
    (h : f v = μ • v) : ‖μ‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := hf
  by_contra hμ
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hgrow := tendsto_pow_atTop_atTop_of_one_lt (not_le.1 hμ)
  obtain ⟨t, ht⟩ := (hgrow.eventually_gt_atTop C).exists
  have hbound := hC t v
  rw [pow_apply_of_eigen h, norm_smul, norm_pow] at hbound
  nlinarith [mul_le_mul_of_nonneg_right ht.le hvpos.le]

/-- The shifted map `f - μ` used for generalized eigenvectors. -/
theorem sub_smul_one_apply (μ : ℂ) (v : V) : (f - μ • 1) v = f v - μ • v := by
  simp

/-- A nonzero vector killed by a power of `f - μ` gives an eigenvector of `f` for `μ`. -/
theorem exists_eigen_of_gen (μ : ℂ) :
    ∀ (k : ℕ) (v : V), ((f - μ • 1) ^ k) v = 0 → v ≠ 0 → ∃ w ≠ 0, f w = μ • w := by
  intro k
  induction k with
  | zero => intro v hv hne; rw [pow_zero, one_apply_eq_self] at hv; exact absurd hv hne
  | succ k ih =>
    intro v hv hne
    by_cases hN : (f - μ • 1) v = 0
    · exact ⟨v, hne, sub_eq_zero.1 (by rwa [sub_smul_one_apply] at hN)⟩
    · rw [pow_succ, mul_apply_eq_comp] at hv
      exact ih _ hv hN

/-- On the generalized eigenspace of an eigenvalue `μ` with `|μ| < 1`, the powers tend to zero.
Writing `w = (f - μ) v`, the sequence `s t = f^t v` obeys `s (t + 1) = μ s t + f^t w`, and
`f^t w → 0` by induction on the nilpotency order. -/
theorem tendsto_zero_of_gen {μ : ℂ} (hμ : ‖μ‖ < 1) :
    ∀ (k : ℕ) (v : V), ((f - μ • 1) ^ k) v = 0 → Tendsto (fun t ↦ (f ^ t) v) atTop (𝓝 0) := by
  intro k
  induction k with
  | zero => intro v hv; rw [pow_zero, one_apply_eq_self] at hv; subst hv; simp
  | succ k ih =>
    intro v hv
    set w := (f - μ • 1) v with hw
    rw [pow_succ, mul_apply_eq_comp] at hv
    have hwlim := ih w hv
    have hfv : f v = μ • v + w := by rw [hw, sub_smul_one_apply]; abel
    have hstep : ∀ t, (f ^ (t + 1)) v = μ • (f ^ t) v + (f ^ t) w := fun t ↦ by
      rw [pow_succ, mul_apply_eq_comp, hfv, map_add, map_smul]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_zero_of_le_mul_add (fun _ ↦ norm_nonneg _) (norm_nonneg μ) hμ
      ((tendsto_zero_iff_norm_tendsto_zero).1 hwlim) fun t ↦ ?_
    rw [hstep t]
    exact (norm_add_le _ _).trans (by rw [norm_smul])

/-- For a power-bounded map, `(f - 1)² v = 0` forces `(f - 1) v = 0`. Otherwise
`f^t v = v + t (f - 1) v` would grow without bound. -/
theorem sub_one_apply_eq_zero (hf : IsPowerBounded f) {v : V}
    (h2 : (f - 1) ((f - 1) v) = 0) : (f - 1) v = 0 := by
  obtain ⟨C, hC⟩ := hf
  set w := (f - 1) v with hw
  have hfw : f w = (1 : ℂ) • w := by
    rw [one_smul]; exact sub_eq_zero.1 (by simpa using h2)
  have hfv : f v = v + w := by rw [hw]; simp
  have hpow : ∀ t : ℕ, (f ^ t) v = v + (t : ℂ) • w := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_add, map_smul, hfv, hfw, one_smul]
      push_cast
      rw [add_smul, one_smul]
      abel
  by_contra hne
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hne
  obtain ⟨t, ht⟩ := exists_nat_gt ((C * ‖v‖ + ‖v‖) / ‖w‖)
  have hbound := hC t v
  rw [hpow t] at hbound
  have htw : ‖(t : ℂ) • w‖ ≤ ‖v + (t : ℂ) • w‖ + ‖v‖ := by
    calc ‖(t : ℂ) • w‖ = ‖(v + (t : ℂ) • w) - v‖ := by rw [add_sub_cancel_left]
      _ ≤ _ := norm_sub_le _ _
  rw [norm_smul, Complex.norm_natCast] at htw
  rw [div_lt_iff₀ hwpos] at ht
  linarith

/-- For a power-bounded map, every generalized eigenvector of `1` is fixed. -/
theorem apply_eq_self_of_gen_one (hf : IsPowerBounded f) :
    ∀ (k : ℕ) (v : V), ((f - (1 : ℂ) • 1) ^ k) v = 0 → f v = v := by
  have key : ∀ (k : ℕ) (v : V), ((f - 1) ^ k) v = 0 → (f - 1) v = 0 := by
    intro k
    induction k with
    | zero => intro v hv; rw [pow_zero, one_apply_eq_self] at hv; simp [hv]
    | succ k ih =>
      intro v hv
      rw [pow_succ, mul_apply_eq_comp] at hv
      exact sub_one_apply_eq_zero hf (ih _ hv)
  intro k v hv
  rw [one_smul] at hv
  exact sub_eq_zero.1 (by simpa using key k v hv)

/-- If `|a + (1 - a) ν| = 1` with `0 < a < 1` and `|ν| ≤ 1`, then `ν = 1`: a strict convex
combination of `1` and a point of the closed unit disc lies on the circle only at `1`. -/
theorem eq_one_of_norm_convex {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {ν : ℂ} (hν : ‖ν‖ ≤ 1)
    (h : ‖(a : ℂ) + ((1 - a : ℝ) : ℂ) * ν‖ = 1) : ν = 1 := by
  have hν2 : ν.re ^ 2 + ν.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm ν
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg ν]
  have h2 : (a + (1 - a) * ν.re) ^ 2 + ((1 - a) * ν.im) ^ 2 = 1 := by
    have := Complex.sq_norm ((a : ℂ) + ((1 - a : ℝ) : ℂ) * ν)
    rw [h, Complex.normSq_apply] at this
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.add_im, Complex.mul_im, zero_add] at this
    nlinarith
  have hb : 0 < 1 - a := sub_pos.2 ha1
  have hre_le : ν.re ≤ 1 := by nlinarith [sq_nonneg ν.im]
  have hre : ν.re = 1 := by nlinarith [mul_pos ha0 hb, mul_pos hb hb, sq_nonneg ν.im]
  have him : ν.im = 0 := by
    have : ((1 - a) * ν.im) ^ 2 = 0 := by rw [hre] at h2; nlinarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    exact (mul_eq_zero.1 this).resolve_left hb.ne'
  exact Complex.ext hre him

/-- **An averaged map has no eigenvalue of modulus one other than `1`.** If
`f = a I + (1 - a) g` with `0 < a < 1` and `g` power-bounded, an eigenvalue `μ` of `f` is
`a + (1 - a) ν` for an eigenvalue `ν` of `g`, which has `|ν| ≤ 1`. -/
theorem peripheral_of_averaged {g : V →ₗ[ℂ] V} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hfg : f = (a : ℂ) • 1 + ((1 - a : ℝ) : ℂ) • g) (hg : IsPowerBounded g) (μ : ℂ) (v : V)
    (hv : v ≠ 0) (h : f v = μ • v) (hμ : ‖μ‖ = 1) : μ = 1 := by
  have hb : ((1 - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_pos.2 ha1).ne'
  set ν := (μ - a) / ((1 - a : ℝ) : ℂ) with hνdef
  have hμν : μ = (a : ℂ) + ((1 - a : ℝ) : ℂ) * ν := by rw [hνdef]; field_simp; ring
  have hgv : g v = ν • v := by
    have h' : (a : ℂ) • v + ((1 - a : ℝ) : ℂ) • g v = μ • v := by
      rw [← h, hfg]; simp
    rw [hμν, add_smul, mul_smul] at h'
    exact smul_right_injective V hb (add_left_cancel h')
  have hν1 := eq_one_of_norm_convex ha0 ha1 (norm_le_one_of_eigen hg hv hgv) (hμν ▸ hμ)
  rw [hμν, hν1, mul_one, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one]

variable [FiniteDimensional ℂ V]

/-- **Convergence of powers over `ℂ`.** A power-bounded map whose only eigenvalue of modulus one
is `1` has convergent powers `f^t v` for every `v`. The space is the sum of the generalized
eigenspaces. On those of eigenvalues with `|μ| < 1` the powers tend to zero, and on that of `1` the
map is the identity. -/
theorem tendsto_pow_apply_of_peripheral (hf : IsPowerBounded f)
    (hper : ∀ (μ : ℂ) (v : V), v ≠ 0 → f v = μ • v → ‖μ‖ = 1 → μ = 1) (v : V) :
    ∃ y, Tendsto (fun t ↦ (f ^ t) v) atTop (𝓝 y) := by
  have hv : v ∈ ⨆ μ, Module.End.maxGenEigenspace f μ := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
  refine Submodule.iSup_induction _ (motive := fun v ↦ ∃ y, Tendsto (fun t ↦ (f ^ t) v) atTop (𝓝 y))
    hv (fun μ x hx ↦ ?_) ⟨0, by simp⟩ fun x y ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by
      simpa only [map_add] using ha.add hb⟩
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace f μ x).1 hx
  by_cases hx0 : x = 0
  · exact ⟨0, by simp [hx0]⟩
  obtain ⟨w, hw0, hw⟩ := exists_eigen_of_gen μ k x hk hx0
  rcases (norm_le_one_of_eigen hf hw0 hw).lt_or_eq with hlt | heq
  · exact ⟨0, tendsto_zero_of_gen hlt k x hk⟩
  · have hμ := hper μ w hw0 hw heq
    subst hμ
    have hfix := apply_eq_self_of_gen_one hf k x hk
    refine ⟨x, tendsto_const_nhds.congr fun t ↦ ?_⟩
    rw [pow_apply_of_eigen (μ := 1) (by rw [one_smul, hfix]), one_pow, one_smul]

end Complex

/-! ## Real operators, through their complexified matrix -/

section Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- A real vector read in `ℂ` keeps its sup norm. -/
theorem norm_ofReal_comp (u : Fin n → ℝ) : ‖fun i ↦ (u i : ℂ)‖ = ‖u‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun i ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
  · rw [Complex.norm_real]; exact norm_le_pi_norm u i
  · have := norm_le_pi_norm (fun i ↦ (u i : ℂ)) i
    rwa [Complex.norm_real] at this

/-- The real parts of a complex vector have sup norm at most that of the vector. -/
theorem norm_re_comp_le (w : Fin n → ℂ) : ‖fun i ↦ (w i).re‖ ≤ ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i ↦
    (Real.norm_eq_abs _ ▸ Complex.abs_re_le_norm (w i)).trans (norm_le_pi_norm w i)

/-- The imaginary parts of a complex vector have sup norm at most that of the vector. -/
theorem norm_im_comp_le (w : Fin n → ℂ) : ‖fun i ↦ (w i).im‖ ≤ ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i ↦
    (Real.norm_eq_abs _ ▸ Complex.abs_im_le_norm (w i)).trans (norm_le_pi_norm w i)

/-- The **complexification** of a real linear map, through its matrix in the basis `b`: the same
matrix acting on complex coordinate vectors. It respects sums, products and the identity. -/
noncomputable def complexify (b : Basis (Fin n) ℝ V) :
    Module.End ℝ V →+* Module.End ℂ (Fin n → ℂ) :=
  (Matrix.toLinAlgEquiv').toRingEquiv.toRingHom.comp
    ((Complex.ofRealHom.mapMatrix).comp (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom)

/-- The complexification is the matrix of `h` acting on complex coordinates. -/
theorem complexify_apply (b : Basis (Fin n) ℝ V) (h : Module.End ℝ V) (w : Fin n → ℂ) :
    complexify b h w = Matrix.mulVec ((LinearMap.toMatrix b b h).map Complex.ofRealHom) w := by
  simp [complexify, Matrix.toLinAlgEquiv'_apply, LinearMap.toMatrixAlgEquiv]

/-- On real coordinate vectors, the complexification acts as `h` read in coordinates. -/
theorem complexify_apply_ofReal (b : Basis (Fin n) ℝ V) (h : Module.End ℝ V) (u : Fin n → ℝ) :
    complexify b h (fun i ↦ (u i : ℂ)) =
      fun i ↦ ((b.equivFun (h (b.equivFun.symm u)) i : ℝ) : ℂ) := by
  have hrepr : (b.repr (b.equivFun.symm u) : Fin n → ℝ) = u := by
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have hmul := LinearMap.toMatrix_mulVec_repr b b h (b.equivFun.symm u)
  rw [hrepr] at hmul
  funext i
  rw [complexify_apply, Module.Basis.equivFun_apply, ← hmul]
  exact (RingHom.map_mulVec Complex.ofRealHom _ u i).symm

/-- Complexification commutes with real scalars. -/
theorem complexify_smul (b : Basis (Fin n) ℝ V) (c : ℝ) (h : Module.End ℝ V) :
    complexify b (c • h) = (c : ℂ) • complexify b h := by
  refine LinearMap.ext fun w ↦ ?_
  have hmat : (LinearMap.toMatrix b b (c • h)).map Complex.ofRealHom =
      (c : ℂ) • (LinearMap.toMatrix b b h).map Complex.ofRealHom := by
    ext i j; simp
  rw [LinearMap.smul_apply, complexify_apply, complexify_apply, hmat, Matrix.smul_mulVec]

/-- An averaged real map has an averaged complexification. -/
theorem complexify_averaged (b : Basis (Fin n) ℝ V) {f g : Module.End ℝ V} {a : ℝ}
    (hfg : f = a • 1 + (1 - a) • g) :
    complexify b f = (a : ℂ) • 1 + ((1 - a : ℝ) : ℂ) • complexify b g := by
  rw [hfg, map_add, complexify_smul, complexify_smul, map_one]

/-- A power-bounded real map has a power-bounded complexification. A complex vector splits into
its real and imaginary parts, and each part is bounded through the change of coordinates. -/
theorem isPowerBounded_complexify [FiniteDimensional ℝ V] (b : Basis (Fin n) ℝ V)
    {h : Module.End ℝ V} (hh : IsPowerBounded h) : IsPowerBounded (complexify b h) := by
  obtain ⟨C, hC⟩ := hh
  let e := b.equivFun.toContinuousLinearEquiv
  set K := ‖(e : V →L[ℝ] Fin n → ℝ)‖ * |C| * ‖(e.symm : (Fin n → ℝ) →L[ℝ] V)‖ with hK
  have hK0 : 0 ≤ K := by positivity
  have hreal : ∀ (t : ℕ) (u : Fin n → ℝ),
      ‖complexify b (h ^ t) (fun i ↦ (u i : ℂ))‖ ≤ K * ‖u‖ := by
    intro t u
    rw [complexify_apply_ofReal, norm_ofReal_comp]
    calc ‖b.equivFun ((h ^ t) (b.equivFun.symm u))‖
        = ‖e ((h ^ t) (e.symm u))‖ := rfl
      _ ≤ ‖(e : V →L[ℝ] Fin n → ℝ)‖ * ‖(h ^ t) (e.symm u)‖ :=
        (e : V →L[ℝ] Fin n → ℝ).le_opNorm _
      _ ≤ ‖(e : V →L[ℝ] Fin n → ℝ)‖ * (|C| * (‖(e.symm : (Fin n → ℝ) →L[ℝ] V)‖ * ‖u‖)) := by
        gcongr
        calc ‖(h ^ t) (e.symm u)‖ ≤ C * ‖e.symm u‖ := hC t _
          _ ≤ |C| * ‖e.symm u‖ := by gcongr; exact le_abs_self C
          _ ≤ |C| * (‖(e.symm : (Fin n → ℝ) →L[ℝ] V)‖ * ‖u‖) := by
            gcongr; exact (e.symm : (Fin n → ℝ) →L[ℝ] V).le_opNorm u
      _ = K * ‖u‖ := by rw [hK]; ring
  refine ⟨2 * K, fun t w ↦ ?_⟩
  have hsplit : w = (fun i ↦ ((w i).re : ℂ)) + Complex.I • fun i ↦ ((w i).im : ℂ) := by
    funext i; simp [Complex.ext_iff]
  calc ‖(complexify b h ^ t) w‖
        = ‖complexify b (h ^ t) (fun i ↦ ((w i).re : ℂ)) +
            Complex.I • complexify b (h ^ t) (fun i ↦ ((w i).im : ℂ))‖ := by
          rw [← map_pow]; conv_lhs => rw [hsplit, map_add, map_smul]
    _ ≤ ‖complexify b (h ^ t) (fun i ↦ ((w i).re : ℂ))‖ +
        ‖Complex.I • complexify b (h ^ t) (fun i ↦ ((w i).im : ℂ))‖ := norm_add_le _ _
    _ ≤ K * ‖w‖ + K * ‖w‖ := by
        rw [norm_smul, Complex.norm_I, one_mul]
        gcongr
        · exact (hreal t _).trans (by gcongr; exact norm_re_comp_le w)
        · exact (hreal t _).trans (by gcongr; exact norm_im_comp_le w)
    _ = 2 * K * ‖w‖ := by ring

/-- **Convergence of powers over `ℝ`.** If `f = a I + (1 - a) g` with `0 < a < 1`, and both `f`
and `g` are power-bounded, then `f^t x` converges for every `x`. We pass to the complexified
matrix, where `tendsto_pow_apply_of_peripheral` and `peripheral_of_averaged` apply, and read the
limit back through the real parts. -/
theorem tendsto_pow_apply_of_averaged [FiniteDimensional ℝ V] {f g : Module.End ℝ V} {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hfg : f = a • 1 + (1 - a) • g) (hf : IsPowerBounded f)
    (hg : IsPowerBounded g) (x : V) : ∃ y, Tendsto (fun t ↦ (f ^ t) x) atTop (𝓝 y) := by
  let b := Module.finBasis ℝ V
  have hper := peripheral_of_averaged ha0 ha1 (complexify_averaged b hfg)
    (isPowerBounded_complexify b hg)
  obtain ⟨y, hy⟩ := tendsto_pow_apply_of_peripheral (isPowerBounded_complexify b hf) hper
    (fun i ↦ ((b.equivFun x i : ℝ) : ℂ))
  let readBack : (Fin _ → ℂ) → V := fun z ↦ b.equivFun.symm fun i ↦ (z i).re
  have hcont : Continuous readBack :=
    (b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional).comp
      (continuous_pi fun i ↦ Complex.continuous_re.comp (continuous_apply i))
  refine ⟨readBack y, ((hcont.tendsto y).comp hy).congr fun t ↦ ?_⟩
  simp only [Function.comp_apply, readBack, ← map_pow, complexify_apply_ofReal,
    Complex.ofReal_re, LinearEquiv.symm_apply_apply]

end Real

end AbstractionNetworks
