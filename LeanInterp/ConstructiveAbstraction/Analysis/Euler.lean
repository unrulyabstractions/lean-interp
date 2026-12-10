import LeanInterp.ConstructiveAbstraction.Analysis.GlobalODE

/-!
# The global error of the explicit Euler scheme

The **explicit Euler scheme** approximates the solution of `x' = V(x)` by straight steps:
`x̂_{j+1} = x̂_j + h V(x̂_j)`, starting from the exact initial value. This file proves the textbook
bound on its global error: if `V` is `K`-Lipschitz near the exact trajectory and bounded by `B`
along it, then for `j h ≤ T`

  `‖x̂_j - x(j h)‖ ≤ (B h / 2) ((1 + h K)^j - 1) ≤ (B / 2) (e^{K T} - 1) h`.

So the error is `O(h)`. The proof is the one the paper sketches for Theorem 6.

1. **Local truncation error.** One exact step differs from one Euler step by at most
   `K B h² / 2`, because the velocity along the trajectory changes at rate at most `K B`.
2. **Error recursion.** The errors satisfy `eⱼ₊₁ ≤ (1 + h K) eⱼ + K B h² / 2`.
3. **Discrete Gronwall.** Unrolling the recursion gives the bound above.

The Lipschitz constant is only needed on a tube around the trajectory. The iterates stay in the
tube as long as `h` is small, which is the paper's "for sufficiently small `h`".

## Main declarations

* `eulerIterates`: the explicit Euler scheme.
* `norm_localTruncation_le`: the local truncation error.
* `euler_error_le`, `euler_error_le_mul`: the global error bound.
* `exists_euler_error_le`: for a locally Lipschitz field on a proper space, the error is at most
  `C h` for every small enough step `h`.
-/

namespace ConstructiveAbstraction

open Metric Set
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **explicit Euler scheme** for `x' = V(x)` with step `h`, started at `x₀`:
`x̂₀ = x₀` and `x̂_{j+1} = x̂_j + h V(x̂_j)`. The iterate `x̂_j` approximates `x(j h)`. -/
noncomputable def eulerIterates (V : E → E) (h : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | j + 1 => eulerIterates V h x₀ j + h • V (eulerIterates V h x₀ j)

/-- **Local truncation error.** Let `x' = V(x)` on `[t, t + h]`, let `V` be `K`-Lipschitz on a set
containing the trajectory there, and let `‖V‖ ≤ B` along it. Then one Euler step from the exact
value is off by at most `K B h² / 2`. -/
theorem norm_localTruncation_le {V : E → E} {S : Set E} {K : ℝ≥0} {B t h : ℝ} {s : ℝ → E}
    (hV : LipschitzOnWith K V S) (hh : 0 ≤ h)
    (hs : ∀ τ ∈ Icc t (t + h), HasDerivWithinAt s (V (s τ)) (Icc t (t + h)) τ)
    (hS : ∀ τ ∈ Icc t (t + h), s τ ∈ S) (hB : ∀ τ ∈ Icc t (t + h), ‖V (s τ)‖ ≤ B) :
    ‖s (t + h) - s t - h • V (s t)‖ ≤ K * B * h ^ 2 / 2 := by
  have ht : t ∈ Icc t (t + h) := left_mem_Icc.mpr (by linarith)
  -- The trajectory moves at speed at most `B`.
  have hmove : ∀ τ ∈ Icc t (t + h), ‖s τ - s t‖ ≤ B * (τ - t) :=
    norm_image_sub_le_of_norm_deriv_right_le_segment (continuousOn_of_hasDerivWithinAt_Icc hs)
      (hasDerivWithinAt_Ici_of_Icc hs) fun τ hτ ↦ hB τ (Ico_subset_Icc_self hτ)
  -- The defect `φ(τ) = s(τ) - s(t) - (τ - t) V(s(t))` has derivative `V(s(τ)) - V(s(t))`.
  set φ : ℝ → E := fun τ ↦ s τ - s t - (τ - t) • V (s t)
  have hφ : ∀ τ ∈ Icc t (t + h),
      HasDerivWithinAt φ (V (s τ) - V (s t)) (Icc t (t + h)) τ := fun τ hτ ↦ by
    have hline := ((hasDerivWithinAt_id τ (Icc t (t + h))).sub_const t).smul_const (V (s t))
    rw [one_smul] at hline
    exact ((hs τ hτ).sub_const (s t)).sub hline
  -- The derivative of the defect grows at most linearly: `‖φ'(τ)‖ ≤ K B (τ - t)`.
  have hφ' : ∀ τ ∈ Ico t (t + h), ‖V (s τ) - V (s t)‖ ≤ K * B * (τ - t) := fun τ hτ ↦ by
    have hτ' := Ico_subset_Icc_self hτ
    calc ‖V (s τ) - V (s t)‖ ≤ K * ‖s τ - s t‖ := hV.norm_sub_le (hS τ hτ') (hS t ht)
      _ ≤ K * (B * (τ - t)) := by gcongr; exact hmove τ hτ'
      _ = K * B * (τ - t) := by ring
  have hbarrier : ∀ τ, HasDerivAt (fun τ ↦ K * B * (τ - t) ^ 2 / 2) (K * B * (τ - t)) τ :=
    fun τ ↦ by
      have hsq := (((hasDerivAt_id τ).sub_const t).pow 2).const_mul (K * B * (1 / 2 : ℝ))
      convert hsq using 1
      · ext σ; simp only [id_eq, Pi.pow_apply]; ring
      · simp only [id_eq]; ring
  have hbound := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (continuousOn_of_hasDerivWithinAt_Icc hφ) (hasDerivWithinAt_Ici_of_Icc hφ)
    (by simp only [φ, sub_self, zero_smul, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_div, le_refl]) hbarrier hφ'
    (right_mem_Icc.mpr (by linarith))
  simpa only [φ, add_sub_cancel_left] using hbound

variable {V : E → E} {S : Set E} {K : ℝ≥0} {B T h ρ : ℝ} {s : ℝ → E}

/-- One step of the **error recursion**: if the Euler iterate and the exact value are both in the
set where `V` is `K`-Lipschitz, the error grows by a factor `1 + h K` plus the local truncation
error. -/
theorem norm_euler_step_le {x : E} {t : ℝ} (hV : LipschitzOnWith K V S) (hh : 0 ≤ h)
    (hx : x ∈ S) (hst : s t ∈ S) (hlocal : ‖s (t + h) - s t - h • V (s t)‖ ≤ K * B * h ^ 2 / 2) :
    ‖(x + h • V x) - s (t + h)‖ ≤ (1 + h * K) * ‖x - s t‖ + K * B * h ^ 2 / 2 := by
  have hsplit : (x + h • V x) - s (t + h) =
      (x - s t) + h • (V x - V (s t)) - (s (t + h) - s t - h • V (s t)) := by
    rw [smul_sub]; abel
  have hlip : ‖h • (V x - V (s t))‖ ≤ h * K * ‖x - s t‖ := by
    rw [norm_smul, Real.norm_of_nonneg hh, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hV.norm_sub_le hx hst) hh
  rw [hsplit]
  calc _ ≤ ‖(x - s t) + h • (V x - V (s t))‖ + ‖s (t + h) - s t - h • V (s t)‖ := norm_sub_le _ _
    _ ≤ (‖x - s t‖ + h * K * ‖x - s t‖) + K * B * h ^ 2 / 2 :=
        add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl hlip)) hlocal
    _ = (1 + h * K) * ‖x - s t‖ + K * B * h ^ 2 / 2 := by ring

/-- `(1 + h K)^j ≤ e^{K T}` when `j h ≤ T`. -/
theorem one_add_mul_pow_le_exp {j : ℕ} (hh : 0 ≤ h) (hjT : j * h ≤ T) :
    (1 + h * K) ^ j ≤ Real.exp (K * T) := by
  calc (1 + h * K) ^ j ≤ Real.exp (h * K) ^ j := by
        gcongr
        linarith [Real.add_one_le_exp (h * K)]
    _ = Real.exp (K * (j * h)) := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ Real.exp (K * T) := by gcongr

/-- **Global error of the Euler scheme.** Let `s` solve `x' = V(x)` on `[0, T]`, let `‖V‖ ≤ B`
along `s`, and let `V` be `K`-Lipschitz on a set `S` that contains the closed tube of radius `ρ`
around the trajectory. If the step `h > 0` is small, `(B h / 2)(e^{K T} - 1) ≤ ρ`, then for
every `j` with `j h ≤ T` the Euler iterate started at `s(0)` satisfies
`‖x̂_j - s(j h)‖ ≤ (B h / 2) ((1 + h K)^j - 1)`. -/
theorem euler_error_le (hV : LipschitzOnWith K V S)
    (hs : ∀ t ∈ Icc 0 T, HasDerivWithinAt s (V (s t)) (Icc 0 T) t)
    (hB : ∀ t ∈ Icc 0 T, ‖V (s t)‖ ≤ B) (hS : ∀ t ∈ Icc 0 T, ∀ y, ‖y - s t‖ ≤ ρ → y ∈ S)
    (hh : 0 < h) (hsmall : B * h / 2 * (Real.exp (K * T) - 1) ≤ ρ) :
    ∀ j : ℕ, j * h ≤ T → ‖eulerIterates V h (s 0) j - s (j * h)‖ ≤
      B * h / 2 * ((1 + h * K) ^ j - 1) := by
  intro j
  induction j with
  | zero => intro _; simp [eulerIterates]
  | succ j ih =>
    intro hjT
    have hcast : ((j + 1 : ℕ) : ℝ) * h = j * h + h := by push_cast; ring
    rw [hcast] at hjT ⊢
    have hj : (j : ℝ) * h ≤ T := by linarith
    have hj0 : 0 ≤ (j : ℝ) * h := by positivity
    have hjmem : (j : ℝ) * h ∈ Icc 0 T := ⟨hj0, hj⟩
    have hstep : Icc ((j : ℝ) * h) (j * h + h) ⊆ Icc 0 T := Icc_subset_Icc hj0 (by linarith)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ hjmem)
    have hKT : (0 : ℝ) ≤ K * T := mul_nonneg K.coe_nonneg (hj0.trans hj)
    have hexp : 0 ≤ Real.exp (K * T) - 1 := by linarith [Real.one_le_exp hKT]
    have hpow := one_add_mul_pow_le_exp (K := K) hh.le hj
    -- The previous iterate is within `ρ` of the trajectory, so it lies in `S`.
    have herr := ih hj
    have hin : eulerIterates V h (s 0) j ∈ S := hS _ hjmem _ (herr.trans (hsmall.trans' (by
      gcongr)))
    have hon : ∀ τ ∈ Icc 0 T, s τ ∈ S := fun τ hτ ↦
      hS τ hτ _ (by
        rw [sub_self, norm_zero]
        exact (mul_nonneg (by positivity) hexp).trans hsmall)
    have hlocal := norm_localTruncation_le hV hh.le
      (fun τ hτ ↦ (hs τ (hstep hτ)).mono hstep) (fun τ hτ ↦ hon τ (hstep hτ))
      (fun τ hτ ↦ hB τ (hstep hτ))
    have hrec := norm_euler_step_le hV hh.le hin (hon _ hjmem) hlocal
    calc ‖eulerIterates V h (s 0) (j + 1) - s (j * h + h)‖
        ≤ (1 + h * K) * ‖eulerIterates V h (s 0) j - s (j * h)‖ + K * B * h ^ 2 / 2 := hrec
      _ ≤ (1 + h * K) * (B * h / 2 * ((1 + h * K) ^ j - 1)) + K * B * h ^ 2 / 2 := by
          gcongr
      _ = B * h / 2 * ((1 + h * K) ^ (j + 1) - 1) := by ring

/-- **The Euler scheme is first-order accurate.** Under the hypotheses of `euler_error_le`,
`‖x̂_j - s(j h)‖ ≤ C h` with `C = (B / 2)(e^{K T} - 1)`, which does not depend on `h`. -/
theorem euler_error_le_mul (hV : LipschitzOnWith K V S)
    (hs : ∀ t ∈ Icc 0 T, HasDerivWithinAt s (V (s t)) (Icc 0 T) t)
    (hB : ∀ t ∈ Icc 0 T, ‖V (s t)‖ ≤ B) (hS : ∀ t ∈ Icc 0 T, ∀ y, ‖y - s t‖ ≤ ρ → y ∈ S)
    (hh : 0 < h) (hsmall : B * h / 2 * (Real.exp (K * T) - 1) ≤ ρ) {j : ℕ} (hjT : j * h ≤ T) :
    ‖eulerIterates V h (s 0) j - s (j * h)‖ ≤ B / 2 * (Real.exp (K * T) - 1) * h := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, (by positivity : (0 : ℝ) ≤ j * h).trans
    hjT⟩)
  calc _ ≤ B * h / 2 * ((1 + h * K) ^ j - 1) := euler_error_le hV hs hB hS hh hsmall j hjT
    _ ≤ B * h / 2 * (Real.exp (K * T) - 1) := by
        gcongr; exact one_add_mul_pow_le_exp hh.le hjT
    _ = B / 2 * (Real.exp (K * T) - 1) * h := by ring

/-- **The Euler scheme converges at rate `h`, for small `h`.** Let `V` be locally Lipschitz on a
proper normed space (for example a finite-dimensional one) and let `s` solve `x' = V(x)` on
`[0, T]`. Then there are `C` and `h₀ > 0` such that for every step `0 < h ≤ h₀` and every `j` with
`j h ≤ T` the Euler iterate satisfies `‖x̂_j - s(j h)‖ ≤ C h`. -/
theorem exists_euler_error_le [ProperSpace E] (hV : LocallyLipschitz V)
    (hs : ∀ t ∈ Icc 0 T, HasDerivWithinAt s (V (s t)) (Icc 0 T) t) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ j : ℕ, j * h ≤ T →
      ‖eulerIterates V h (s 0) j - s (j * h)‖ ≤ C * h := by
  -- The tube of radius 1 around the trajectory is compact; `V` is Lipschitz and bounded there.
  have himage : IsCompact (s '' Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn (continuousOn_of_hasDerivWithinAt_Icc hs)
  set S := cthickening 1 (s '' Icc 0 T)
  obtain ⟨K, hK⟩ := (hV.locallyLipschitzOn (s := S)).exists_lipschitzOnWith_of_compact
    (himage.cthickening)
  obtain ⟨B₀, hB₀⟩ := himage.exists_bound_of_continuousOn
    (hV.continuous.continuousOn (s := s '' Icc 0 T)).norm
  set B := max B₀ 0
  have hB : ∀ t ∈ Icc 0 T, ‖V (s t)‖ ≤ B := fun t ht ↦
    (le_abs_self _).trans ((hB₀ _ (mem_image_of_mem s ht)).trans (le_max_left _ _))
  have hS : ∀ t ∈ Icc 0 T, ∀ y, ‖y - s t‖ ≤ 1 → y ∈ S := fun t ht y hy ↦
    mem_cthickening_of_dist_le y (s t) 1 _ (mem_image_of_mem s ht) (by rwa [dist_eq_norm])
  set C := B / 2 * (Real.exp (K * T) - 1)
  -- Choose `h₀ = 1 / (|C| + 1)`, so that `C h ≤ 1` for `h ≤ h₀`.
  refine ⟨C, 1 / (|C| + 1), by positivity, fun h hh hh₀ j hjT ↦ ?_⟩
  have hsmall : B * h / 2 * (Real.exp (K * T) - 1) ≤ 1 := by
    have hCh : B * h / 2 * (Real.exp (K * T) - 1) = C * h := by ring
    rw [hCh]
    calc C * h ≤ |C| * h := by gcongr; exact le_abs_self C
      _ ≤ |C| * (1 / (|C| + 1)) := by gcongr
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  exact euler_error_le_mul hK hs hB hS hh hsmall hjT

/-- **Sanity check.** The hypotheses of `euler_error_le` hold for `x' = x` on `ℝ` with the exact
solution `eᵗ` on `[0, 1]`: the field is 1-Lipschitz, the speed is at most `e`, and every step
`h > 0` is small enough for the tube of radius `(e h / 2)(e - 1)`. -/
theorem euler_exp_sanity {h : ℝ} (hh : 0 < h) :
    LipschitzOnWith 1 (id : ℝ → ℝ) univ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Real.exp (id (Real.exp t)) (Icc 0 1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖id (Real.exp t)‖ ≤ Real.exp 1) ∧
      0 < h ∧ Real.exp 1 * h / 2 * (Real.exp ((1 : ℝ≥0) * 1) - 1) ≤
        Real.exp 1 * h / 2 * (Real.exp 1 - 1) := by
  refine ⟨LipschitzWith.id.lipschitzOnWith, fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt,
    fun t ht ↦ ?_, hh, by simp⟩
  rw [id_eq, Real.norm_of_nonneg (Real.exp_pos t).le]
  exact Real.exp_le_exp.mpr ht.2

end ConstructiveAbstraction
