import LeanInterp.SpectralHomogenization.RefitSpectrum

/-!
# Co-presence of differences, and the visibility map at balance

**Co-presence decays faster with more differences** (target T6). Refit a model on `m` of its own
samples. The chance `D_d(p)` that `d` independent draws are all distinct is an exact eigenfunction
of the refit operator, with eigenvalue `∏_{j<d} (1 - j/m)`. The eigenvalue falls quickly with `d`.
So the co-presence of many differences dies long before any single difference does. This is the
spectral-homogenization result `LeanInterp.SpectralHomogenization.retrain_orderDiversity`, read
for this folder; `d = 2` is the library's `retrain_giniSimpson_iterate`.

**The visibility map at balance** (target T7). A device reweights `k` structures by
`exp(-β core)`, where the core of a structure is its current share `l i`. One step maps `l` to
`V_β(l)_i = l i e^{-β l i} / ∑_j l j e^{-β l j}`. At the uniform state `l = 1/k`, every
mass-keeping direction `h` (with `∑ h = 0`) is multiplied by `1 - β/k`. So balance is stable for
`β < 2k`, and past `β = 2k` the multiplier drops below `-1` and balance repels with alternating
sign.

## Main declarations

* `coPresence_refit`: `E D_d(p_t) = (∏_{j<d} (1 - j/m))^t D_d(p₀)` (T6).
* `visibilityMap`, `hasDerivAt_visibilityMap_uniform`: the multiplier `1 - β/k` (T7).
-/

namespace LeanInterp.QueerSpectral

open Finset Real LeanInterp.BehaviorDynamics LeanInterp.SpectralHomogenization

/-! ### Co-presence -/

/-- **Co-presence of `d` differences decays at rate `∏_{j<d} (1 - j/m)`** (target T6). After `t`
refit rounds on `m` samples, the expected chance that `d` draws are all distinct is
`(∏_{j<d} (1 - j/m))^t` times its starting value. -/
theorem coPresence_refit {n m : ℕ} (hm : 0 < m) (d t : ℕ) {p : Fin n → ℝ} (hp : ∑ i, p i = 1) :
    retrainExpect m t (orderDiversity d) p =
      (∏ j ∈ range d, (1 - (j : ℝ) / m)) ^ t * orderDiversity d p := by
  rw [retrainExpect_orderDiversity hm d t hp, refitEigenvalue_eq_prod hm]

/-- Sanity for T6: the uniform model on three names, refit on three samples, keeps the chance
that three draws are all distinct at `2/9` of its value per round. -/
theorem coPresence_refit_example :
    retrainExpect 3 1 (orderDiversity 3) (fun _ : Fin 3 => 1 / 3) =
      (2 / 9) * orderDiversity 3 (fun _ : Fin 3 => (1 : ℝ) / 3) := by
  rw [coPresence_refit (by norm_num) 3 1 (by simp)]
  simp only [pow_one]
  congr 1
  simp [prod_range_succ]
  norm_num

/-! ### The visibility map at balance -/

/-- **The visibility map**: reweight each structure by `exp(-β l i)`, where `l i` is its current
share, and renormalize. -/
noncomputable def visibilityMap {k : ℕ} (β : ℝ) (l : Fin k → ℝ) (i : Fin k) : ℝ :=
  l i * exp (-β * l i) / ∑ j, l j * exp (-β * l j)

/-- **The visibility map multiplies every mass-keeping direction by `1 - β/k` at balance**
(target T7). Let `k > 0` and `∑ h = 0`. Along the line `t ↦ 1/k + t h` through the uniform state,
the `i`-th share of `V_β` has derivative `(1 - β/k) h i` at `t = 0`. -/
theorem hasDerivAt_visibilityMap_uniform {k : ℕ} (hk : 0 < k) (β : ℝ) {h : Fin k → ℝ}
    (hsum : ∑ j, h j = 0) (i : Fin k) :
    HasDerivAt (fun t => visibilityMap β (fun j => 1 / k + t * h j) i) ((1 - β / k) * h i) 0 := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hE : exp (-β * (1 / k)) ≠ 0 := (exp_pos _).ne'
  -- Each weight along the line, and their sum.
  have hcomp : ∀ j, HasDerivAt (fun t : ℝ => (1 / k + t * h j) * exp (-β * (1 / k + t * h j)))
      (exp (-β * (1 / k)) * (1 - β * (1 / k)) * h j) 0 := fun j => by
    have hline : HasDerivAt (fun t : ℝ => 1 / k + t * h j) (1 * h j) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).mul_const (h j)).const_add _
    rw [one_mul] at hline
    have hexp := (hline.const_mul (-β)).exp
    convert hline.mul hexp using 1
    simp only [zero_mul, add_zero]
    ring
  have hZ : HasDerivAt (fun t : ℝ => ∑ j, (1 / k + t * h j) * exp (-β * (1 / k + t * h j)))
      (∑ j, exp (-β * (1 / k)) * (1 - β * (1 / k)) * h j) 0 :=
    HasDerivAt.fun_sum fun j _ => hcomp j
  have hZ0 : (∑ j : Fin k, (1 / k + 0 * h j) * exp (-β * (1 / k + 0 * h j))) =
      k * (1 / k * exp (-β * (1 / k))) := by
    simp only [zero_mul, add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hZne : (∑ j : Fin k, (1 / k + 0 * h j) * exp (-β * (1 / k + 0 * h j))) ≠ 0 := by
    rw [hZ0]
    exact mul_ne_zero hkR (mul_ne_zero (one_div_ne_zero hkR) hE)
  have hderivZ : ∑ j, exp (-β * (1 / k)) * (1 - β * (1 / k)) * h j = 0 := by
    rw [← mul_sum, hsum, mul_zero]
  have hq := (hcomp i).div hZ hZne
  rw [hderivZ, hZ0, zero_mul, add_zero, mul_zero, sub_zero] at hq
  convert hq using 1
  · funext t
    simp only [visibilityMap, Pi.div_apply]
  · field_simp

/-- Sanity for T7: three structures at balance and the direction `h = (1, -1, 0)`, which keeps
mass. At `β = 3` the multiplier is `0`. -/
theorem visibilityMap_hypotheses :
    (0 : ℕ) < 3 ∧ ∑ j, ![(1 : ℝ), -1, 0] j = 0 ∧ (1 - (3 : ℝ) / (3 : ℕ)) = 0 := by
  refine ⟨by norm_num, by simp [Fin.sum_univ_three], by norm_num⟩

end LeanInterp.QueerSpectral
