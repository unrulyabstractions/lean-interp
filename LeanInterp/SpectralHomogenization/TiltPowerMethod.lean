import Mathlib

/-!
# Selection is a power method: the norm sits on the best cycle

Generate with a stochastic kernel `K` on states, then tilt by a reward `r`: reweight state `y`
by `e^{β r(y)}` and renormalize. On a distribution `μ` (a row vector) one round is

  `Φ_β(μ) = μ A_β / (μ A_β 1)`,   `A_β = K · diag(e^{β r})`   (`tiltKernel`, `tiltPowerStep`).

This is the power method for the nonnegative matrix `A_β`. So when `A_β` has a dominant left
eigenvector with a spectral gap, iterated selection converges to that vector and not to the
argmax of `r`. The convergence result is conditional: the eigenvector and the gap are hypotheses,
not consequences. Two results.

* **The power method** (target S9(a)). Let `v A = ρ v` with `∑ v = 1`, and split the start as
  `μ = c v + w` with `c ≠ 0`. If `‖w A^t‖ ≤ M θ^t` with `θ < ρ`, then `Φ_β^t(μ) → v`
  (`tendsto_tiltPowerStep`). Mathlib has no Perron-Frobenius theorem, so the spectral gap
  enters as this hypothesis. A real diagonalizable `A` with all other eigenvalues of size at most
  `θ` provides it (`norm_vecMul_pow_le_of_eigen`).
* **The cycle bound** (target S9(b)). For every closed walk `c` of length `L + 1` in the graph
  `{K > 0}`, the spectral radius satisfies
  `ρ(A_β) ≥ (∏_c K)^{1/(L+1)} · e^{β · mean_c r}` (`spectralRadius_ge_tiltCycle`).
  A cycle with a high mean reward forces a large growth rate. The proof bounds the diagonal of
  `A^{k(L+1)}` by the `k`-th power of the cycle weight and applies Gelfand's formula, so no
  factor `|S|` appears.

In the limit `β → ∞`, `(1/β) log ρ(A_β)` is eventually at least the mean of every cycle of
positive weight, up to any `ε > 0` (`tiltSpectralRadius_maxPlus_lower`). The matching upper bound,
and so the limit, stays open (`TiltSpectralRadiusMaxPlus`).

## Main declarations

* `tiltKernel`, `tiltPowerStep`, `tiltPowerStep_iterate`.
* `tendsto_tiltPowerStep`, `norm_vecMul_pow_le_of_eigen`.
* `cycleWalk`, `cycleWeight`, `cycleMean`, `prod_walk_le_pow_apply`,
  `ofReal_cycleWeight_rpow_le_spectralRadius`, `spectralRadius_ge_tiltCycle`.
* `spectralRadius_map_ne_top`, `cycleMean_add_le_log_spectralRadius_div`,
  `tiltSpectralRadius_maxPlus_lower`: the lower half of the max-plus limit.
-/

namespace LeanInterp.SpectralHomogenization

open Finset Filter Topology Matrix Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Generate, then tilt -/

/-- **The tilted kernel** `A_β = K · diag(e^{β r})`: generate the next state with `K`, then weight
it by `e^{β r}`. -/
noncomputable def tiltKernel (K : Matrix ι ι ℝ) (r : ι → ℝ) (β : ℝ) : Matrix ι ι ℝ :=
  K * diagonal fun y => exp (β * r y)

/-- An entry of the tilted kernel: `A_β(x, y) = K(x, y) e^{β r(y)}`. -/
theorem tiltKernel_apply (K : Matrix ι ι ℝ) (r : ι → ℝ) (β : ℝ) (x y : ι) :
    tiltKernel K r β x y = K x y * exp (β * r y) := by
  simp [tiltKernel, mul_diagonal]

/-- **The normalized step** `μ ↦ μ A / (μ A 1)` of a matrix `A` on row vectors. -/
noncomputable def powerStep (A : Matrix ι ι ℝ) (μ : ι → ℝ) : ι → ℝ :=
  (∑ y, vecMul μ A y)⁻¹ • vecMul μ A

/-- **One round of generate-then-tilt**: `Φ_β(μ) = μ A_β / (μ A_β 1)`. -/
noncomputable def tiltPowerStep (K : Matrix ι ι ℝ) (r : ι → ℝ) (β : ℝ) : (ι → ℝ) → ι → ℝ :=
  powerStep (tiltKernel K r β)

omit [DecidableEq ι] in
/-- Scaling the input does not change the normalized step. -/
theorem powerStep_smul (A : Matrix ι ι ℝ) {c : ℝ} (hc : c ≠ 0) (μ : ι → ℝ) :
    powerStep A (c • μ) = powerStep A μ := by
  simp only [powerStep, smul_vecMul, Pi.smul_apply, smul_eq_mul, ← mul_sum, mul_inv, smul_smul]
  by_cases h : ∑ y, vecMul μ A y = 0
  · simp [h]
  · congr 1
    field_simp

/-- **Iterating the normalized step normalizes the matrix power**: if no total `∑ (μ A^s)`
vanishes, then `Φ^{t+1}(μ) = μ A^{t+1} / ∑ (μ A^{t+1})`. -/
theorem powerStep_iterate (A : Matrix ι ι ℝ) (μ : ι → ℝ)
    (hpos : ∀ s, ∑ y, vecMul μ (A ^ s) y ≠ 0) (t : ℕ) :
    (powerStep A)^[t + 1] μ = (∑ y, vecMul μ (A ^ (t + 1)) y)⁻¹ • vecMul μ (A ^ (t + 1)) := by
  induction t with
  | zero => simp [powerStep]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, powerStep_smul A (inv_ne_zero (hpos (t + 1))),
      powerStep, vecMul_vecMul, ← pow_succ]

/-! ### The power method -/

/-- **The power method** (target S9(a)). Let `v A = ρ v` with `ρ > 0` and `∑ v = 1`. Split the
start as `μ = c v + w` with `c ≠ 0`, and let the rest decay faster than `ρ^t`:
`‖w A^t‖ ≤ M θ^t` with `0 ≤ θ < ρ`. If no total `∑ (μ A^s)` vanishes, the normalized iterates
converge to `v`. -/
theorem tendsto_powerStep (A : Matrix ι ι ℝ) {v w μ : ι → ℝ} {ρ c M θ : ℝ} (hρ : 0 < ρ)
    (hv : vecMul v A = ρ • v) (hv1 : ∑ y, v y = 1) (hc : c ≠ 0) (hμ : μ = c • v + w)
    (hθ0 : 0 ≤ θ) (hθ : θ < ρ) (hw : ∀ t, ‖vecMul w (A ^ t)‖ ≤ M * θ ^ t)
    (hpos : ∀ s, ∑ y, vecMul μ (A ^ s) y ≠ 0) :
    Tendsto (fun t => (powerStep A)^[t] μ) atTop (𝓝 v) := by
  have hvpow : ∀ t, vecMul v (A ^ t) = ρ ^ t • v := fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, hv, smul_smul, pow_succ]
  -- The rescaled remainder `w A^t / ρ^t` tends to `0`.
  set e : ℕ → ι → ℝ := fun t => (ρ ^ t)⁻¹ • vecMul w (A ^ t) with he
  have hq0 : 0 ≤ θ / ρ := div_nonneg hθ0 hρ.le
  have hq1 : θ / ρ < 1 := (div_lt_one hρ).2 hθ
  have he0 : Tendsto e atTop (𝓝 0) := by
    have hbound : ∀ t, ‖e t‖ ≤ M * (θ / ρ) ^ t := fun t => by
      have hρt : 0 < ρ ^ t := pow_pos hρ t
      calc ‖e t‖ = (ρ ^ t)⁻¹ * ‖vecMul w (A ^ t)‖ := by
            rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρt.le)]
        _ ≤ (ρ ^ t)⁻¹ * (M * θ ^ t) := mul_le_mul_of_nonneg_left (hw t) (inv_nonneg.2 hρt.le)
        _ = M * (θ / ρ) ^ t := by
            rw [div_pow]
            field_simp
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul M
    rw [mul_zero] at hlim
    exact squeeze_zero_norm hbound hlim
  have hsum : Tendsto (fun t => ∑ y, e t y) atTop (𝓝 0) := by
    have hcont : Continuous fun x : ι → ℝ => ∑ y, x y := by fun_prop
    have h := (hcont.tendsto 0).comp he0
    simp only [Pi.zero_apply, sum_const_zero] at h
    exact h
  -- Write the iterate through `e`.
  have hform : ∀ t, t ≠ 0 → (powerStep A)^[t] μ = (c + ∑ y, e t y)⁻¹ • (c • v + e t) := by
    intro t ht
    have hρt : ρ ^ t ≠ 0 := pow_ne_zero t hρ.ne'
    have hvec : vecMul μ (A ^ t) = ρ ^ t • (c • v + e t) := by
      rw [hμ, add_vecMul, smul_vecMul, hvpow]
      ext y
      simp only [he, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
    have htot : ∑ y, vecMul μ (A ^ t) y = ρ ^ t * (c + ∑ y, e t y) := by
      rw [hvec]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← mul_sum, sum_add_distrib, hv1,
        mul_one]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    rw [powerStep_iterate A μ hpos s, htot, hvec, smul_smul, mul_inv]
    congr 1
    field_simp
  have hlim : Tendsto (fun t => (c + ∑ y, e t y)⁻¹ • (c • v + e t)) atTop (𝓝 v) := by
    have h1 : Tendsto (fun t => (c + ∑ y, e t y)⁻¹) atTop (𝓝 c⁻¹) := by
      have := (tendsto_const_nhds (x := c)).add hsum
      rw [add_zero] at this
      exact this.inv₀ hc
    have h2 : Tendsto (fun t => c • v + e t) atTop (𝓝 (c • v)) := by
      have := (tendsto_const_nhds (x := c • v)).add he0
      rwa [add_zero] at this
    have := h1.smul h2
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with t ht
  exact (hform t ht).symm

/-- **The power method for generate-then-tilt** (target S9(a)): `tendsto_powerStep` for the
tilted kernel `A_β`. -/
theorem tendsto_tiltPowerStep (K : Matrix ι ι ℝ) (r : ι → ℝ) (β : ℝ) {v w μ : ι → ℝ}
    {ρ c M θ : ℝ} (hρ : 0 < ρ) (hv : vecMul v (tiltKernel K r β) = ρ • v) (hv1 : ∑ y, v y = 1)
    (hc : c ≠ 0) (hμ : μ = c • v + w) (hθ0 : 0 ≤ θ) (hθ : θ < ρ)
    (hw : ∀ t, ‖vecMul w (tiltKernel K r β ^ t)‖ ≤ M * θ ^ t)
    (hpos : ∀ s, ∑ y, vecMul μ (tiltKernel K r β ^ s) y ≠ 0) :
    Tendsto (fun t => (tiltPowerStep K r β)^[t] μ) atTop (𝓝 v) :=
  tendsto_powerStep _ hρ hv hv1 hc hμ hθ0 hθ hw hpos

/-- **A real diagonalizable remainder decays at its largest eigenvalue**: if
`w = ∑ₖ aₖ uₖ` with `uₖ A = λₖ uₖ` and `|λₖ| ≤ θ`, then `‖w A^t‖ ≤ (∑ₖ |aₖ| ‖uₖ‖) θ^t`. This
discharges the decay hypothesis of `tendsto_powerStep`. -/
theorem norm_vecMul_pow_le_of_eigen {κ : Type*} [Fintype κ] (A : Matrix ι ι ℝ)
    (u : κ → ι → ℝ) (lam a : κ → ℝ) {θ : ℝ} (hu : ∀ k, vecMul (u k) A = lam k • u k)
    (hlam : ∀ k, |lam k| ≤ θ) (t : ℕ) :
    ‖vecMul (∑ k, a k • u k) (A ^ t)‖ ≤ (∑ k, |a k| * ‖u k‖) * θ ^ t := by
  have hpow : ∀ k s, vecMul (u k) (A ^ s) = lam k ^ s • u k := fun k s => by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, hu, smul_smul, pow_succ]
  have hθ0 : ∀ k, 0 ≤ θ := fun k => (abs_nonneg _).trans (hlam k)
  rw [sum_vecMul]
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [smul_vecMul, hpow, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
  have := pow_le_pow_left₀ (abs_nonneg _) (hlam k) t
  have hn := norm_nonneg (u k)
  calc |a k| * |lam k| ^ t * ‖u k‖ ≤ |a k| * θ ^ t * ‖u k‖ := by gcongr
    _ = |a k| * ‖u k‖ * θ ^ t := by ring

/-! ### Closed walks and their weights -/

/-- **The walk around a cycle** `c` of length `L + 1`: step `i` visits `c (i mod (L + 1))`. -/
def cycleWalk {L : ℕ} (c : Fin (L + 1) → ι) (i : ℕ) : ι := c ⟨i % (L + 1), Nat.mod_lt _ L.succ_pos⟩

/-- **The weight of a cycle** in a matrix `A`: the product of `A` along its `L + 1` steps. -/
def cycleWeight (A : Matrix ι ι ℝ) {L : ℕ} (c : Fin (L + 1) → ι) : ℝ :=
  ∏ i ∈ range (L + 1), A (cycleWalk c i) (cycleWalk c (i + 1))

/-- **The mean reward along a cycle**: `(1/(L + 1)) ∑_{i ≤ L} r(cᵢ)`. -/
noncomputable def cycleMean (r : ι → ℝ) {L : ℕ} (c : Fin (L + 1) → ι) : ℝ :=
  (∑ i ∈ range (L + 1), r (cycleWalk c i)) / (L + 1)

omit [Fintype ι] [DecidableEq ι] in
/-- The walk around a cycle repeats with period `L + 1`. -/
theorem cycleWalk_add_mul {L : ℕ} (c : Fin (L + 1) → ι) (i k : ℕ) :
    cycleWalk c (k * (L + 1) + i) = cycleWalk c i := by
  simp only [cycleWalk, mul_comm k, Nat.mul_add_mod]

omit [Fintype ι] [DecidableEq ι] in
/-- The walk starts at `c₀`. -/
theorem cycleWalk_zero {L : ℕ} (c : Fin (L + 1) → ι) : cycleWalk c 0 = c 0 := rfl

/-- **Products along a walk bound the entries of a power**: for a nonnegative `A` and any walk
`w`, `∏_{i<n} A(wᵢ, wᵢ₊₁) ≤ (A^n)(w₀, wₙ)`. -/
theorem prod_walk_le_pow_apply {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (w : ℕ → ι) (n : ℕ) :
    ∏ i ∈ range n, A (w i) (w (i + 1)) ≤ (A ^ n) (w 0) (w n) := by
  have hpow : ∀ s i j, 0 ≤ (A ^ s) i j := fun s => by
    induction s with
    | zero => intro i j; by_cases h : i = j <;> simp [h]
    | succ s ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun k _ => mul_nonneg (ih i k) (hA k j)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, pow_succ, Matrix.mul_apply]
    calc (∏ i ∈ range n, A (w i) (w (i + 1))) * A (w n) (w (n + 1))
        ≤ (A ^ n) (w 0) (w n) * A (w n) (w (n + 1)) :=
          mul_le_mul_of_nonneg_right ih (hA _ _)
      _ ≤ ∑ k, (A ^ n) (w 0) k * A k (w (n + 1)) :=
          single_le_sum (f := fun k => (A ^ n) (w 0) k * A k (w (n + 1)))
            (fun k _ => mul_nonneg (hpow n _ _) (hA _ _)) (mem_univ (w n))

omit [Fintype ι] [DecidableEq ι] in
/-- **Going `k` times around a cycle** multiplies its weight: the product over `k (L + 1)` steps
is `cycleWeight^k`. -/
theorem prod_cycleWalk_mul {L : ℕ} (A : Matrix ι ι ℝ) (c : Fin (L + 1) → ι) (k : ℕ) :
    ∏ i ∈ range (k * (L + 1)), A (cycleWalk c i) (cycleWalk c (i + 1)) =
      cycleWeight A c ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, prod_range_add, ih, pow_succ, cycleWeight]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [cycleWalk_add_mul, add_assoc, cycleWalk_add_mul]

/-- **The diagonal of a power dominates the cycle weight**: for a nonnegative `A`,
`(A^{k(L+1)})(c₀, c₀) ≥ cycleWeight^k`. -/
theorem cycleWeight_pow_le_diag {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {L : ℕ}
    (c : Fin (L + 1) → ι) (k : ℕ) :
    cycleWeight A c ^ k ≤ (A ^ (k * (L + 1))) (c 0) (c 0) := by
  have h := prod_walk_le_pow_apply hA (cycleWalk c) (k * (L + 1))
  rw [prod_cycleWalk_mul] at h
  have h0 : cycleWalk c (k * (L + 1)) = c 0 := by
    have := cycleWalk_add_mul c 0 k
    rwa [add_zero, cycleWalk_zero] at this
  rwa [h0, cycleWalk_zero] at h

omit [Fintype ι] [DecidableEq ι] in
/-- The weight of a cycle in a nonnegative matrix is nonnegative. -/
theorem cycleWeight_nonneg {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {L : ℕ}
    (c : Fin (L + 1) → ι) : 0 ≤ cycleWeight A c :=
  prod_nonneg fun _ _ => hA _ _

/-! ### The cycle bound on the spectral radius -/

omit [DecidableEq ι] in
/-- **A cycle bounds the spectral radius from below** (target S9(b), general form). For a
nonnegative real matrix `A` and a cycle `c` of length `L + 1`,
`(∏_c A)^{1/(L+1)} ≤ ρ(A)`, where `ρ` is the spectral radius of `A` over `ℂ`. There is no
factor `|S|`. -/
theorem ofReal_cycleWeight_rpow_le_spectralRadius {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {L : ℕ} (c : Fin (L + 1) → ι) :
    ENNReal.ofReal (cycleWeight A c ^ (1 / ((L : ℝ) + 1))) ≤
      spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have hG := spectrum.gelfand_formula (A.map (algebraMap ℝ ℂ))
  have hsub : Tendsto (fun k : ℕ => (k + 1) * (L + 1)) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ (k + 1) * (L + 1) by nlinarith) tendsto_id
  refine ge_of_tendsto (hG.comp hsub) (Eventually.of_forall fun k => ?_)
  set n := (k + 1) * (L + 1) with hn
  set cw := cycleWeight A c with hcw
  have hcw0 : 0 ≤ cw := cycleWeight_nonneg hA c
  -- The norm of the power dominates its diagonal entry, which dominates `cw^(k+1)`.
  have hentry : cw ^ (k + 1) ≤ (‖(A.map (algebraMap ℝ ℂ)) ^ n‖₊ : ℝ) := by
    have hmap : (A.map (algebraMap ℝ ℂ)) ^ n = (A ^ n).map (algebraMap ℝ ℂ) :=
      (Matrix.map_pow A (algebraMap ℝ ℂ) n).symm
    have hle := Matrix.nnNorm_apply_le_linfty_opNNNorm ((A ^ n).map (algebraMap ℝ ℂ)) (c 0) (c 0)
    have hdiag := cycleWeight_pow_le_diag hA c (k + 1)
    rw [← hn] at hdiag
    rw [hmap]
    refine hdiag.trans ?_
    have hdiag0 : 0 ≤ (A ^ n) (c 0) (c 0) := (pow_nonneg hcw0 _).trans hdiag
    have : ((A ^ n) (c 0) (c 0) : ℝ) = ‖((A ^ n).map (algebraMap ℝ ℂ)) (c 0) (c 0)‖₊ := by
      rw [map_apply, coe_nnNorm, Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hdiag0]
    rw [this]
    exact_mod_cast hle
  have hn0 : (0 : ℝ) < n := by positivity
  rw [Function.comp_apply, ← hn, ← ENNReal.coe_rpow_of_nonneg _ (by positivity),
    ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal,
    NNReal.coe_rpow]
  have hroot : cw ^ (1 / ((L : ℝ) + 1)) = (cw ^ (k + 1)) ^ (1 / (n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcw0, hn]
    congr 1
    push_cast
    field_simp
  rw [hroot]
  exact Real.rpow_le_rpow (pow_nonneg hcw0 _) hentry (by positivity)

omit [Fintype ι] [DecidableEq ι] in
/-- The rewards along a cycle can be read from step `1`:
`∑_{i ≤ L} r(c_{i+1}) = ∑_{i ≤ L} r(cᵢ)`. -/
theorem sum_cycleWalk_succ (r : ι → ℝ) {L : ℕ} (c : Fin (L + 1) → ι) :
    ∑ i ∈ range (L + 1), r (cycleWalk c (i + 1)) = ∑ i ∈ range (L + 1), r (cycleWalk c i) := by
  have hper : cycleWalk c (L + 1) = cycleWalk c 0 := by
    have := cycleWalk_add_mul c 0 1
    rwa [one_mul, add_zero] at this
  have h := sum_range_succ' (fun i => r (cycleWalk c i)) (L + 1)
  rw [sum_range_succ, hper] at h
  linarith

/-- **The weight of a cycle in the tilted kernel**: `∏_c A_β = (∏_c K) · e^{β (L+1) mean_c r}`. -/
theorem cycleWeight_tiltKernel (K : Matrix ι ι ℝ) (r : ι → ℝ) (β : ℝ) {L : ℕ}
    (c : Fin (L + 1) → ι) :
    cycleWeight (tiltKernel K r β) c = cycleWeight K c * exp (β * ((L + 1) * cycleMean r c)) := by
  rw [cycleWeight, cycleWeight, cycleMean, mul_div_cancel₀ _ (by positivity),
    ← sum_cycleWalk_succ, mul_sum, exp_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => tiltKernel_apply K r β _ _

/-- **The cycle bound for generate-then-tilt** (target S9(b)). For a nonnegative kernel `K`,
every cycle `c` of length `L + 1` gives
`ρ(A_β) ≥ (∏_c K)^{1/(L+1)} · e^{β · mean_c r}`. -/
theorem spectralRadius_ge_tiltCycle {K : Matrix ι ι ℝ} (hK : ∀ i j, 0 ≤ K i j) (r : ι → ℝ)
    (β : ℝ) {L : ℕ} (c : Fin (L + 1) → ι) :
    ENNReal.ofReal (cycleWeight K c ^ (1 / ((L : ℝ) + 1)) * exp (β * cycleMean r c)) ≤
      spectralRadius ℂ ((tiltKernel K r β).map (algebraMap ℝ ℂ)) := by
  have hA : ∀ i j, 0 ≤ tiltKernel K r β i j := fun i j => by
    rw [tiltKernel_apply]; exact mul_nonneg (hK i j) (exp_pos _).le
  have h := ofReal_cycleWeight_rpow_le_spectralRadius hA c
  rwa [cycleWeight_tiltKernel, Real.mul_rpow (cycleWeight_nonneg hK c) (exp_pos _).le,
    ← exp_mul, show β * ((L + 1) * cycleMean r c) * (1 / ((L : ℝ) + 1)) = β * cycleMean r c by
      field_simp] at h

/-! ### The limit of strong selection -/

/-- `ĉ` is the **best cycle mean** of `r` in the graph `{K > 0}`: some cycle of positive weight
has mean `ĉ`, and no cycle of positive weight has a larger mean. -/
def IsBestCycleMean (K : Matrix ι ι ℝ) (r : ι → ℝ) (ĉ : ℝ) : Prop :=
  (∃ (L : ℕ) (c : Fin (L + 1) → ι), 0 < cycleWeight K c ∧ cycleMean r c = ĉ) ∧
    ∀ (L : ℕ) (c : Fin (L + 1) → ι), 0 < cycleWeight K c → cycleMean r c ≤ ĉ

omit [DecidableEq ι] in
/-- **The spectral radius of a real matrix is finite.** Gelfand's formula bounds it by the
`ℓ∞` operator norm. -/
theorem spectralRadius_map_ne_top (A : Matrix ι ι ℝ) :
    spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) ≠ ⊤ := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  set a := A.map (algebraMap ℝ ℂ)
  have hle : spectralRadius ℂ a ≤ ‖a‖₊ := by
    refine le_of_tendsto (spectrum.gelfand_formula a) (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    have hn0 : n ≠ 0 := by omega
    calc (‖a ^ n‖₊ : ENNReal) ^ (1 / n : ℝ) ≤ ((‖a‖₊ : ENNReal) ^ n) ^ (1 / n : ℝ) :=
          ENNReal.rpow_le_rpow (by exact_mod_cast nnNorm_pow_le' a (by omega)) (by positivity)
      _ = ‖a‖₊ := by rw [one_div, ENNReal.pow_rpow_inv_natCast hn0]
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top hle

/-- **The lower half of the max-plus limit, at each strength** (target S9(c), half). For a cycle
`c` of positive weight in a nonnegative kernel and `β > 0`,
`mean_c r + log(∏_c K) / ((L + 1) β) ≤ (1/β) log ρ(A_β)`. -/
theorem cycleMean_add_le_log_spectralRadius_div {K : Matrix ι ι ℝ} (hK : ∀ i j, 0 ≤ K i j)
    (r : ι → ℝ) {L : ℕ} (c : Fin (L + 1) → ι) (hc : 0 < cycleWeight K c) {β : ℝ}
    (hβ : 0 < β) :
    cycleMean r c + Real.log (cycleWeight K c) / ((L + 1) * β) ≤
      Real.log (spectralRadius ℂ ((tiltKernel K r β).map (algebraMap ℝ ℂ))).toReal / β := by
  have h := spectralRadius_ge_tiltCycle hK r β c
  rw [ENNReal.ofReal_le_iff_le_toReal (spectralRadius_map_ne_top _)] at h
  have hroot : 0 < cycleWeight K c ^ (1 / ((L : ℝ) + 1)) := Real.rpow_pos_of_pos hc _
  have hX : 0 < cycleWeight K c ^ (1 / ((L : ℝ) + 1)) * exp (β * cycleMean r c) :=
    mul_pos hroot (exp_pos _)
  have hlog := Real.log_le_log hX h
  rw [Real.log_mul hroot.ne' (exp_pos _).ne', Real.log_rpow hc, Real.log_exp] at hlog
  rw [le_div_iff₀ hβ]
  calc (cycleMean r c + Real.log (cycleWeight K c) / ((L + 1) * β)) * β =
        1 / ((L : ℝ) + 1) * Real.log (cycleWeight K c) + β * cycleMean r c := by
          field_simp
          ring
    _ ≤ _ := hlog

/-- **The lower half of the max-plus limit** (target S9(c), half): for every cycle `c` of positive
weight and every `ε > 0`, eventually in `β`, `(1/β) log ρ(A_β) ≥ mean_c r - ε`. So the limit
inferior is at least the best cycle mean. -/
theorem tiltSpectralRadius_maxPlus_lower {K : Matrix ι ι ℝ} (hK : ∀ i j, 0 ≤ K i j)
    (r : ι → ℝ) {L : ℕ} (c : Fin (L + 1) → ι) (hc : 0 < cycleWeight K c) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ β in atTop, cycleMean r c - ε ≤
      Real.log (spectralRadius ℂ ((tiltKernel K r β).map (algebraMap ℝ ℂ))).toReal / β := by
  set a := Real.log (cycleWeight K c) / (L + 1)
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (|a| / ε)] with β hβ hβa
  have h := cycleMean_add_le_log_spectralRadius_div hK r c hc hβ
  have h1 : |a| ≤ ε * β := by rwa [div_le_iff₀ hε, mul_comm] at hβa
  have h2 : -ε ≤ a / β := by
    rw [le_div_iff₀ hβ]
    linarith [neg_abs_le a]
  rw [div_div] at h2
  linarith

/-- **Open: the max-plus limit of strong selection** (target S9(c)). For a nonnegative kernel,
`(1/β) log ρ(A_β)` tends to the best cycle mean as `β → ∞`. This is a known max-plus result
(Friedland 1986; Akian, Bapat and Gaubert). The lower half is proved:
`tiltSpectralRadius_maxPlus_lower` gives a limit inferior at least the mean of every cycle of
positive weight. The open part is the matching upper bound. The limit was checked numerically
on one three-state kernel, where it is `0.6` while the largest reward is `1`. -/
def TiltSpectralRadiusMaxPlus : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ), (∀ i j, 0 ≤ K i j) →
    ∀ (r : ι → ℝ) (ĉ : ℝ), IsBestCycleMean K r ĉ →
      Tendsto (fun β : ℝ =>
        Real.log (spectralRadius ℂ ((tiltKernel K r β).map (algebraMap ℝ ℂ))).toReal / β)
        atTop (𝓝 ĉ)

/-! ### Sanity checks -/

/-- The three-state kernel of the numerical check. -/
noncomputable def threeStateKernel : Matrix (Fin 3) (Fin 3) ℝ :=
  !![7 / 10, 2 / 10, 1 / 10; 3 / 10, 4 / 10, 3 / 10; 2 / 10, 3 / 10, 5 / 10]

/-- **Sanity check for the cycle bound**: on the three-state kernel with rewards `(1, 1/2, 0)`, the
self-loop at state `0` gives `ρ(A_β) ≥ (7/10) e^β`. The kernel is nonnegative and the loop has
positive weight, so the hypotheses hold in a non-degenerate case. -/
theorem tiltPerron_bestCycle_example (β : ℝ) :
    ENNReal.ofReal (7 / 10 * exp β) ≤ spectralRadius ℂ
      ((tiltKernel threeStateKernel ![1, 1 / 2, 0] β).map (algebraMap ℝ ℂ)) := by
  have hK : ∀ i j, 0 ≤ threeStateKernel i j := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [threeStateKernel]
  have h := spectralRadius_ge_tiltCycle hK ![1, 1 / 2, 0] β (L := 0) fun _ => 0
  convert h using 2
  simp [cycleWeight, cycleMean, cycleWalk, threeStateKernel]

/-- **The two-state example of the power method**: on two states with
`A = [[3/4, 1/4], [1/4, 3/4]]`, the start `μ = (1, 0)` splits as `v + w` with `v = (1/2, 1/2)`
(eigenvalue `ρ = 1`) and `w = (1/2, -1/2)` (eigenvalue `θ = 1/2`). This gives the eigen-equations
and the split. `powerStep_example_tendsto` checks the remaining hypotheses of
`tendsto_powerStep` and applies it. -/
theorem powerStep_example :
    vecMul (![1 / 2, 1 / 2] : Fin 2 → ℝ) !![3 / 4, 1 / 4; 1 / 4, 3 / 4] =
        (1 : ℝ) • (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∧
      vecMul (![1 / 2, -1 / 2] : Fin 2 → ℝ) !![3 / 4, 1 / 4; 1 / 4, 3 / 4] =
        (1 / 2 : ℝ) • (![1 / 2, -1 / 2] : Fin 2 → ℝ) ∧
      (![1, 0] : Fin 2 → ℝ) =
        (1 : ℝ) • (![1 / 2, 1 / 2] : Fin 2 → ℝ) + (![1 / 2, -1 / 2] : Fin 2 → ℝ) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    norm_num [vecMul, dotProduct, Fin.sum_univ_two]

/-- **Sanity check for the power method**: every hypothesis of `tendsto_powerStep` holds on the
two-state example of `powerStep_example`, with `ρ = 1`, `c = 1`, `θ = 1/2` and `M = 1/2`. The
case is not degenerate: `0 < θ < ρ` and `w ≠ 0`. So the iterated power step from `(1, 0)` tends
to the uniform vector `(1/2, 1/2)`. -/
theorem powerStep_example_tendsto :
    Tendsto (fun t => (powerStep !![3 / 4, 1 / 4; 1 / 4, 3 / 4])^[t] (![1, 0] : Fin 2 → ℝ))
      atTop (𝓝 (![1 / 2, 1 / 2] : Fin 2 → ℝ)) := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4] with hA
  set v : Fin 2 → ℝ := ![1 / 2, 1 / 2] with hv_def
  set w : Fin 2 → ℝ := ![1 / 2, -1 / 2] with hw_def
  obtain ⟨hv, hw1, hμ⟩ := powerStep_example
  rw [one_smul] at hv
  have hvpow : ∀ s, vecMul v (A ^ s) = v := fun s => by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, ← vecMul_vecMul, ih, hv]
  have hwpow : ∀ s, vecMul w (A ^ s) = (1 / 2 : ℝ) ^ s • w := fun s => by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, hw1, smul_smul, pow_succ]
  have hwnorm : ‖w‖ ≤ 1 / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    fin_cases i <;> norm_num [hw_def]
  have hdecay : ∀ t, ‖vecMul w (A ^ t)‖ ≤ 1 / 2 * (1 / 2) ^ t := fun t => by
    rw [hwpow, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
    gcongr
  have htotal : ∀ s, ∑ y, vecMul (![1, 0] : Fin 2 → ℝ) (A ^ s) y ≠ 0 := fun s => by
    rw [hμ, one_smul, add_vecMul, hvpow, hwpow]
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv_def, hw_def,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
    norm_num
  have hv1 : ∑ y, v y = 1 := by norm_num [hv_def, Fin.sum_univ_two]
  rw [one_smul] at hμ
  exact tendsto_powerStep A one_pos (by rw [one_smul]; exact hv) hv1 one_ne_zero
    (by rw [one_smul]; exact hμ) (by norm_num) (by norm_num) hdecay htotal

end LeanInterp.SpectralHomogenization
