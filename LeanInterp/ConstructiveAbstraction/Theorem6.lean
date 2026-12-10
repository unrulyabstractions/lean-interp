import LeanInterp.ConstructiveAbstraction.Analysis.Euler

/-!
# Theorem 6: the accuracy of a numerically computed implementation (Appendix C.5)

Algorithm 1 integrates the ODE numerically and inverts the map `g_T(n) = f(s_T(n), n)`
numerically. Theorem 6 bounds how far the resulting intervention `Î_T` is from the exact one
`I_T`. The error has two sources: the error `εₛ` of the solution map and the error `ε_inv` of the
inverse solver. It then specializes to the explicit Euler scheme, whose solution-map error is
`O(h)` for step size `h`.

## Main declarations

* `theorem6_bound`: the main bound `‖Î_T(u) - I_T(u)‖ ≤ (1 + Lₛ κ L_f) εₛ + Lₛ κ ε_inv`.
* `theorem6_rate`: a solution-map error `C h^ℓ` gives an intervention error `O(h^ℓ + ε_inv)`.
* `theorem6_euler`: with explicit Euler integration the intervention error is `O(h + ε_inv)`, with
  explicit constants.
-/

namespace ConstructiveAbstraction

namespace Nonlinear

open Set
open scoped NNReal

/-! ## Theorem 6 -/

section Approximation

variable {X N : Type*} [NormedAddCommGroup X] [NormedAddCommGroup N]

/-- **Theorem 6 (approximation accuracy).** Let `ŝ_T` approximate the terminal state map `s_T`
within `εₛ` on a set `K` of noise values. Assume that on `K` the mechanism is `L_f`-Lipschitz in the
state, `s_T` is `Lₛ`-Lipschitz, and `g_T(n) = f(s_T(n), n)` has a `κ`-Lipschitz inverse
(`‖n - n'‖ ≤ κ ‖g_T(n) - g_T(n')‖`). Let `u = g_T(n)` with `n ∈ K`, and let a numerical inverse
solver return `n̂ ∈ K` with `‖ĝ_T(n̂) - u‖ ≤ ε_inv`, where `ĝ_T(n) = f(ŝ_T(n), n)`. Then the
approximate intervention `Î_T(u) = ŝ_T(n̂) - u` is within
`(1 + Lₛ κ L_f) εₛ + Lₛ κ ε_inv` of `I_T(u) = s_T(n) - u`. The Lipschitz constants are taken
nonnegative, as the paper implicitly does. -/
theorem theorem6_bound {f : X → N → X} {sT sHat : N → X} {K : Set N} {εs εinv Lf Ls κ : ℝ}
    (hLf : 0 ≤ Lf) (hLs : 0 ≤ Ls) (hκ : 0 ≤ κ) (happrox : ∀ n ∈ K, ‖sHat n - sT n‖ ≤ εs)
    (hf : ∀ n ∈ K, ∀ x x', ‖f x n - f x' n‖ ≤ Lf * ‖x - x'‖)
    (hs : ∀ n ∈ K, ∀ n' ∈ K, ‖sT n - sT n'‖ ≤ Ls * ‖n - n'‖)
    (hinv : ∀ n ∈ K, ∀ n' ∈ K, ‖n - n'‖ ≤ κ * ‖f (sT n) n - f (sT n') n'‖)
    {n nHat : N} (hn : n ∈ K) (hnHat : nHat ∈ K) {u : X} (hu : u = f (sT n) n)
    (hsolver : ‖f (sHat nHat) nHat - u‖ ≤ εinv) :
    ‖(sHat nHat - u) - (sT n - u)‖ ≤ (1 + Ls * κ * Lf) * εs + Ls * κ * εinv := by
  -- The forward error of the approximate mechanism output: `‖ĝ_T(n̂) - g_T(n̂)‖ ≤ L_f εₛ`.
  have hforward : ‖f (sT nHat) nHat - f (sHat nHat) nHat‖ ≤ Lf * εs := by
    calc ‖f (sT nHat) nHat - f (sHat nHat) nHat‖
        ≤ Lf * ‖sT nHat - sHat nHat‖ := hf nHat hnHat _ _
      _ ≤ Lf * εs := by
        rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left (happrox nHat hnHat) hLf
  -- The inverse step: `‖n̂ - n‖ ≤ κ (L_f εₛ + ε_inv)`.
  have hnoise : ‖nHat - n‖ ≤ κ * (Lf * εs + εinv) := by
    calc ‖nHat - n‖ ≤ κ * ‖f (sT nHat) nHat - f (sT n) n‖ := hinv nHat hnHat n hn
      _ ≤ κ * (Lf * εs + εinv) := by
        apply mul_le_mul_of_nonneg_left _ hκ
        rw [← hu]
        calc ‖f (sT nHat) nHat - u‖
            = ‖(f (sT nHat) nHat - f (sHat nHat) nHat) + (f (sHat nHat) nHat - u)‖ := by
              congr 1; abel
          _ ≤ ‖f (sT nHat) nHat - f (sHat nHat) nHat‖ + ‖f (sHat nHat) nHat - u‖ :=
              norm_add_le _ _
          _ ≤ Lf * εs + εinv := add_le_add hforward hsolver
  -- Put the two errors together.
  calc ‖(sHat nHat - u) - (sT n - u)‖ = ‖(sHat nHat - sT nHat) + (sT nHat - sT n)‖ := by
        congr 1; abel
    _ ≤ ‖sHat nHat - sT nHat‖ + ‖sT nHat - sT n‖ := norm_add_le _ _
    _ ≤ εs + Ls * (κ * (Lf * εs + εinv)) :=
        add_le_add (happrox nHat hnHat)
          ((hs nHat hnHat n hn).trans (mul_le_mul_of_nonneg_left hnoise hLs))
    _ = (1 + Ls * κ * Lf) * εs + Ls * κ * εinv := by ring

end Approximation

/-! ## Corollaries: convergence rates -/

section Rates

variable {X N : Type*} [NormedAddCommGroup X] [NormedAddCommGroup N]
  {f : X → N → X} {sT sHat : N → X} {K : Set N} {εinv Lf Ls κ : ℝ}

/-- **Theorem 6, rate form.** If the solution map is approximated with error `C h^ℓ` on `K`, the
intervention error is `(1 + Lₛ κ L_f) C h^ℓ + Lₛ κ ε_inv`, which is `O(h^ℓ + ε_inv)`: it is at
most `M (h^ℓ + ε_inv)` with `M = max ((1 + Lₛ κ L_f) C) (Lₛ κ)`, a constant that does not depend
on `h` or `ε_inv`. -/
theorem theorem6_rate {C h : ℝ} {ℓ : ℕ} (hLf : 0 ≤ Lf) (hLs : 0 ≤ Ls) (hκ : 0 ≤ κ) (hh : 0 ≤ h)
    (hεinv : 0 ≤ εinv) (happrox : ∀ n ∈ K, ‖sHat n - sT n‖ ≤ C * h ^ ℓ)
    (hf : ∀ n ∈ K, ∀ x x', ‖f x n - f x' n‖ ≤ Lf * ‖x - x'‖)
    (hs : ∀ n ∈ K, ∀ n' ∈ K, ‖sT n - sT n'‖ ≤ Ls * ‖n - n'‖)
    (hinv : ∀ n ∈ K, ∀ n' ∈ K, ‖n - n'‖ ≤ κ * ‖f (sT n) n - f (sT n') n'‖)
    {n nHat : N} (hn : n ∈ K) (hnHat : nHat ∈ K) {u : X} (hu : u = f (sT n) n)
    (hsolver : ‖f (sHat nHat) nHat - u‖ ≤ εinv) :
    ‖(sHat nHat - u) - (sT n - u)‖ ≤
      max ((1 + Ls * κ * Lf) * C) (Ls * κ) * (h ^ ℓ + εinv) := by
  have hbound := theorem6_bound hLf hLs hκ happrox hf hs hinv hn hnHat hu hsolver
  have hc : 0 ≤ Ls * κ := mul_nonneg hLs hκ
  calc _ ≤ (1 + Ls * κ * Lf) * (C * h ^ ℓ) + Ls * κ * εinv := hbound
    _ = (1 + Ls * κ * Lf) * C * h ^ ℓ + Ls * κ * εinv := by ring
    _ ≤ max ((1 + Ls * κ * Lf) * C) (Ls * κ) * h ^ ℓ +
        max ((1 + Ls * κ * Lf) * C) (Ls * κ) * εinv := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max ((1 + Ls * κ * Lf) * C) (Ls * κ) * (h ^ ℓ + εinv) := by ring

variable [NormedSpace ℝ X]

/-- **Theorem 6 with explicit Euler integration.** For each noise value `n ∈ K` let `s(n, ·)` solve
the ODE `∂ₜ s = V(n, s)` of Algorithm 1 on `[0, T]`, with terminal value `s_T(n) = s(n, T)`. Let
the constants be uniform over `K`: `V(n, ·)` is `L_V`-Lipschitz on a set containing the tube of
radius `ρ` around `s(n, ·)`, and `‖V(n, s(n, t))‖ ≤ B`. Integrate with `N` explicit Euler steps of
size `h = T / N` from the exact initial value, so `ŝ_T(n) = x̂_N(n)`. If `h` is small,
`(B h / 2)(e^{L_V T} - 1) ≤ ρ`, then under the hypotheses of Theorem 6 the intervention error is

  `‖Î_T(u) - I_T(u)‖ ≤ (1 + Lₛ κ L_f) C_s h + Lₛ κ ε_inv` with `C_s = (B / 2)(e^{L_V T} - 1)`.

This is the paper's `O(h + ε_inv)`. The paper derives the uniform constants from compactness of
`K × [0, T]` and continuous dependence on the noise; we take them as hypotheses. -/
theorem theorem6_euler {V : N → X → X} {s : N → ℝ → X} {S : N → Set X} {LV : ℝ≥0}
    {B ρ T h : ℝ} {steps : ℕ}
    (hsol : ∀ n ∈ K, ∀ t ∈ Icc 0 T, HasDerivWithinAt (s n) (V n (s n t)) (Icc 0 T) t)
    (hlip : ∀ n ∈ K, LipschitzOnWith LV (V n) (S n))
    (hB : ∀ n ∈ K, ∀ t ∈ Icc 0 T, ‖V n (s n t)‖ ≤ B)
    (htube : ∀ n ∈ K, ∀ t ∈ Icc 0 T, ∀ y, ‖y - s n t‖ ≤ ρ → y ∈ S n)
    (hh : 0 < h) (hsteps : steps * h = T) (hsmall : B * h / 2 * (Real.exp (LV * T) - 1) ≤ ρ)
    (hLf : 0 ≤ Lf) (hLs : 0 ≤ Ls) (hκ : 0 ≤ κ)
    (hf : ∀ n ∈ K, ∀ x x', ‖f x n - f x' n‖ ≤ Lf * ‖x - x'‖)
    (hs : ∀ n ∈ K, ∀ n' ∈ K, ‖s n T - s n' T‖ ≤ Ls * ‖n - n'‖)
    (hinv : ∀ n ∈ K, ∀ n' ∈ K, ‖n - n'‖ ≤ κ * ‖f (s n T) n - f (s n' T) n'‖)
    {n nHat : N} (hn : n ∈ K) (hnHat : nHat ∈ K) {u : X} (hu : u = f (s n T) n)
    (hsolver : ‖f (eulerIterates (V nHat) h (s nHat 0) steps) nHat - u‖ ≤ εinv) :
    ‖(eulerIterates (V nHat) h (s nHat 0) steps - u) - (s n T - u)‖ ≤
      (1 + Ls * κ * Lf) * (B / 2 * (Real.exp (LV * T) - 1) * h) + Ls * κ * εinv := by
  -- The Euler scheme approximates every terminal state within `C_s h`.
  have happrox : ∀ m ∈ K, ‖eulerIterates (V m) h (s m 0) steps - s m T‖ ≤
      B / 2 * (Real.exp (LV * T) - 1) * h := fun m hm ↦ by
    have hstepsT : (steps : ℝ) * h ≤ T := hsteps.le
    have herr := euler_error_le_mul (hlip m hm) (hsol m hm) (hB m hm) (htube m hm) hh hsmall
      hstepsT
    rwa [hsteps] at herr
  exact theorem6_bound (sT := fun m ↦ s m T) (sHat := fun m ↦ eulerIterates (V m) h (s m 0) steps)
    hLf hLs hκ happrox hf hs hinv hn hnHat hu hsolver

end Rates

/-! ## Sanity check -/

/-- **Sanity check.** The hypotheses of `theorem6_euler` (and the shared hypotheses of
`theorem6_bound` and `theorem6_rate`) hold in a non-degenerate example: the mechanism
`f(x, n) = n`, the flow `∂ₜ s = s` with `s(n, t) = n eᵗ` on `[0, 1]`, noise values `K = [-1, 1]`,
any step `h > 0`, the noise value `n = 1/2`, and an exact inverse solver. The terminal map
`s_T(n) = n e` is `e`-Lipschitz and not constant, `g_T(n) = n` has a 1-Lipschitz inverse, and the
velocity bound is `B = e`. -/
theorem theorem6_euler_sanity {h : ℝ} (hh : 0 < h) :
    let f : ℝ → ℝ → ℝ := fun _ m ↦ m
    let s : ℝ → ℝ → ℝ := fun m t ↦ m * Real.exp t
    let K := Icc (-1 : ℝ) 1
    (∀ m ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (s m) (id (s m t)) (Icc 0 1) t) ∧
      (∀ m ∈ K, LipschitzOnWith 1 (id : ℝ → ℝ) univ) ∧
      (∀ m ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, ‖id (s m t)‖ ≤ Real.exp 1) ∧
      (∀ m ∈ K, ∀ x x', ‖f x m - f x' m‖ ≤ 0 * ‖x - x'‖) ∧
      (∀ m ∈ K, ∀ m' ∈ K, ‖s m 1 - s m' 1‖ ≤ Real.exp 1 * ‖m - m'‖) ∧
      (∀ m ∈ K, ∀ m' ∈ K, ‖m - m'‖ ≤ 1 * ‖f (s m 1) m - f (s m' 1) m'‖) ∧
      (1 / 2 : ℝ) ∈ K ∧ ‖f (s (1 / 2) 1) (1 / 2) - f (s (1 / 2) 1) (1 / 2)‖ ≤ 0 ∧ 0 < h ∧
      s 1 1 ≠ s 0 1 := by
  intro f s K
  refine ⟨fun m _ t _ ↦ ((Real.hasDerivAt_exp t).const_mul m).hasDerivWithinAt,
    fun _ _ ↦ LipschitzWith.id.lipschitzOnWith, fun m hm t ht ↦ ?_, fun _ _ x x' ↦ by simp [f],
    fun m _ m' _ ↦ ?_, fun m _ m' _ ↦ by simp [f], ⟨by norm_num, by norm_num⟩, by simp, hh,
    by simp [s, Real.exp_ne_zero]⟩
  · -- `|m eᵗ| ≤ e` for `|m| ≤ 1` and `t ≤ 1`.
    rw [id_eq, norm_mul, Real.norm_of_nonneg (Real.exp_pos t).le]
    have hm1 : ‖m‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; exact ⟨hm.1, hm.2⟩
    calc ‖m‖ * Real.exp t ≤ 1 * Real.exp 1 := by
          gcongr
          exact ht.2
      _ = Real.exp 1 := one_mul _
  · -- `s(m, 1) - s(m', 1) = (m - m') e`.
    rw [show s m 1 - s m' 1 = (m - m') * Real.exp 1 by simp only [s]; ring, norm_mul,
      Real.norm_of_nonneg (Real.exp_pos 1).le, mul_comm]

end Nonlinear

end ConstructiveAbstraction
