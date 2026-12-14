import LeanInterp.BehaviorDynamics.RefitMixing

/-!
# Supply against collapse: the homozygosity recursion (merged model M1, M4)

An archive holds `N` carriers. Each carrier holds a label. A label marks descent, not kind. One
training generation draws `N` parents from the archive. Each offspring takes a never-seen label
with probability `u` and otherwise copies its parent's label. We call `u` the **supply rate**.
It is the rate of implantation in the merged model.

The **homozygosity** `F` is the chance that two distinct carriers share a label. Two offspring
share a label only if neither took a fresh label, and their parents share one. Their parents are
the same carrier with chance `1/N`. So one generation is the map

  `F' = (1 - u)² (1/N + (1 - 1/N) F)`   (`supplyStep`).

Refitting pushes `F` up toward `1`. Supply pulls it down. Population genetics calls this the
Malécot recursion with infinitely many alleles. We prove its algebra.

* The map has one fixed point `F* = (1 - u)² / (N - (N - 1)(1 - u)²)` (`supplyFixed`,
  `supplyStep_supplyFixed`, `eq_supplyFixed_of_supplyStep_eq`).
* The iterates approach `F*` by the factor `(1 - u)² (1 - 1/N)` per generation
  (`supplyStep_iterate`, `tendsto_supplyStep_iterate`).
* `1/F* - 1 = N ((1 - u)⁻² - 1)` (`inv_supplyFixed_sub_one`). So the stationary diversity
  `1 - F*` exceeds `1/2` exactly when `N ((1 - u)⁻² - 1) > 1` (`half_lt_supplyDiversity_iff`).
  This is the threshold at which supply keeps pace with collapse.
* **Isolated demes (M4).** Split the archive into a minority deme of weight `w` and a majority of
  weight `1 - w`, each with its own supply rate. The minority deme is more diverse exactly when
  `w ((1 - u_w)⁻² - 1) > (1 - w) ((1 - u_maj)⁻² - 1)` (`margin_more_diverse_iff`).

## What is proved and what is modeled

The map itself is the model. Its derivation from the chain with fresh labels needs an unbounded
label space, which we do not build. At `u = 0` we do derive it: the map is the exact expected
homozygosity of the refit chain of `BehaviorDynamics/Retraining.lean`
(`one_sub_retrainExpect_giniSimpson`). The uniform-world chain of `RefitMixing.lean` has the same
contraction factor (`mixContraction_eq_supplyContraction`).

## Main declarations

* `supplyStep`, `supplyFixed`, `supplyContraction`.
* `supplyStep_supplyFixed`, `supplyStep_sub_supplyFixed`, `eq_supplyFixed_of_supplyStep_eq`.
* `supplyStep_iterate`, `tendsto_supplyStep_iterate`, `tendsto_supplyStep_iterate_of_nonneg`.
* `inv_supplyFixed_sub_one`, `half_lt_supplyDiversity_iff` (LT1, LT2).
* `margin_more_diverse_iff`, `supplyStep_mem_Icc`, `margin_more_diverse_stationary_iff`,
  `margin_more_diverse_stationary_Icc_iff` (LT13).
* `one_sub_retrainExpect_giniSimpson`, `mixContraction_eq_supplyContraction`.
* `supply_hypotheses`: a non-degenerate instance.
-/

namespace LeanInterp.QueerSpectral.Surround

open Finset Filter Topology LeanInterp LeanInterp.Homogenization LeanInterp.BehaviorDynamics

/-! ### The map and its fixed point -/

/-- **One generation of supply and refit**, acting on the homozygosity `F`:
`F' = (1 - u)² (1/N + (1 - 1/N) F)`. Here `N` is the archive size and `u` the supply rate. -/
noncomputable def supplyStep (N u F : ℝ) : ℝ := (1 - u) ^ 2 * (1 / N + (1 - 1 / N) * F)

/-- **The stationary homozygosity** `F* = (1 - u)² / (N - (N - 1)(1 - u)²)`. -/
noncomputable def supplyFixed (N u : ℝ) : ℝ := (1 - u) ^ 2 / (N - (N - 1) * (1 - u) ^ 2)

/-- **The contraction factor** `(1 - u)² (1 - 1/N)`: the slope of `supplyStep` in `F`. -/
noncomputable def supplyContraction (N u : ℝ) : ℝ := (1 - u) ^ 2 * (1 - 1 / N)

/-- The denominator `N - (N - 1)(1 - u)²` of `F*` equals `N (1 - (1 - u)²) + (1 - u)²`. It is
positive for a positive archive size and a supply rate in `(0, 1]`. -/
theorem supplyFixed_denom_pos {N u : ℝ} (hN : 0 < N) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    0 < N - (N - 1) * (1 - u) ^ 2 := by
  have hk : (1 - u) ^ 2 < 1 := by nlinarith
  nlinarith [sq_nonneg (1 - u)]

/-- **`F*` is a fixed point**: `supplyStep N u F* = F*`, whenever `N ≠ 0` and the denominator of
`F*` is not zero. -/
theorem supplyStep_supplyFixed {N u : ℝ} (hN : N ≠ 0) (hD : N - (N - 1) * (1 - u) ^ 2 ≠ 0) :
    supplyStep N u (supplyFixed N u) = supplyFixed N u := by
  set D := N - (N - 1) * (1 - u) ^ 2 with hDdef
  have hsum : 1 / N + (1 - 1 / N) * ((1 - u) ^ 2 / D) = 1 / D := by
    field_simp
    rw [hDdef]
    ring
  rw [supplyStep, supplyFixed, ← hDdef, hsum, mul_one_div]

/-- **The distance to `F*` shrinks by the contraction factor** in one generation:
`F' - F* = (1 - u)² (1 - 1/N) (F - F*)`. -/
theorem supplyStep_sub_supplyFixed {N u : ℝ} (hN : N ≠ 0)
    (hD : N - (N - 1) * (1 - u) ^ 2 ≠ 0) (F : ℝ) :
    supplyStep N u F - supplyFixed N u = supplyContraction N u * (F - supplyFixed N u) := by
  have hfix := supplyStep_supplyFixed hN hD
  unfold supplyStep supplyContraction at *
  linear_combination hfix

/-- The contraction factor is below `1` for every positive archive size and a supply rate in
`(0, 1]`. -/
theorem supplyContraction_lt_one {N u : ℝ} (hN : 0 < N) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    supplyContraction N u < 1 := by
  have hk0 : 0 ≤ (1 - u) ^ 2 := sq_nonneg _
  have hk1 : (1 - u) ^ 2 < 1 := by nlinarith
  have hinv : 0 < 1 / N := by positivity
  unfold supplyContraction
  rcases le_or_gt (1 - 1 / N) 0 with h | h
  · nlinarith
  · nlinarith

/-- The contraction factor lies in `[0, 1)` once the archive holds at least one carrier. -/
theorem supplyContraction_mem {N u : ℝ} (hN : 1 ≤ N) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    0 ≤ supplyContraction N u ∧ supplyContraction N u < 1 := by
  have hq : 0 ≤ 1 - 1 / N := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hN
  exact ⟨mul_nonneg (sq_nonneg _) hq, supplyContraction_lt_one (by linarith) hu0 hu1⟩

/-- **`F*` is the only fixed point.** -/
theorem eq_supplyFixed_of_supplyStep_eq {N u F : ℝ} (hN : 0 < N) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hF : supplyStep N u F = F) : F = supplyFixed N u := by
  have hD := (supplyFixed_denom_pos hN hu0 hu1).ne'
  have h := supplyStep_sub_supplyFixed hN.ne' hD F
  have hc := supplyContraction_lt_one hN hu0 hu1
  rw [hF] at h
  have : (1 - supplyContraction N u) * (F - supplyFixed N u) = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · linarith

/-! ### Iterates -/

/-- **After `k` generations**, `F_k = F* + c^k (F₀ - F*)` with `c = (1 - u)² (1 - 1/N)`. -/
theorem supplyStep_iterate {N u : ℝ} (hN : N ≠ 0) (hD : N - (N - 1) * (1 - u) ^ 2 ≠ 0)
    (k : ℕ) (F : ℝ) :
    (supplyStep N u)^[k] F =
      supplyFixed N u + supplyContraction N u ^ k * (F - supplyFixed N u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := supplyStep_sub_supplyFixed hN hD ((supplyStep N u)^[k] F)
    rw [Function.iterate_succ_apply', pow_succ]
    rw [ih] at hstep ⊢
    linear_combination hstep

/-- **The homozygosity converges to `F*`** from every start, for `N ≥ 1` and `u ∈ (0, 1]`. -/
theorem tendsto_supplyStep_iterate {N u : ℝ} (hN : 1 ≤ N) (hu0 : 0 < u) (hu1 : u ≤ 1) (F : ℝ) :
    Tendsto (fun k => (supplyStep N u)^[k] F) atTop (𝓝 (supplyFixed N u)) := by
  obtain ⟨hc0, hc1⟩ := supplyContraction_mem hN hu0 hu1
  have hD := (supplyFixed_denom_pos (N := N) (by linarith) hu0 hu1).ne'
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const
    (F - supplyFixed N u)).const_add (supplyFixed N u)
  rw [zero_mul, add_zero] at hlim
  exact hlim.congr fun k => (supplyStep_iterate (by linarith) hD k F).symm

/-- At zero supply (`u = 0`), the stationary homozygosity is `1` (pure fixation). -/
theorem supplyFixed_zero (N : ℝ) : supplyFixed N 0 = 1 := by
  simp [supplyFixed]

/-- **Convergence including the `u = 0` boundary**: for `N ≥ 1` and `u ∈ [0, 1]`, iterates of
`supplyStep N u` converge to `supplyFixed N u` from every start `F` (to `1` at `u = 0`). -/
theorem tendsto_supplyStep_iterate_of_nonneg {N u : ℝ} (hN : 1 ≤ N) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (F : ℝ) : Tendsto (fun k => (supplyStep N u)^[k] F) atTop (𝓝 (supplyFixed N u)) := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · have hNpos : 0 < N := by linarith
    have hD : N - (N - 1) * (1 - (0 : ℝ)) ^ 2 ≠ 0 := by norm_num
    have hc0 : 0 ≤ supplyContraction N 0 := by
      unfold supplyContraction
      have : 1 / N ≤ 1 := div_le_one_of_le₀ hN hNpos.le
      nlinarith
    have hc1 : supplyContraction N 0 < 1 := by
      unfold supplyContraction
      have : 0 < 1 / N := by positivity
      nlinarith
    have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const
      (F - supplyFixed N 0)).const_add (supplyFixed N 0)
    rw [zero_mul, add_zero] at hlim
    exact hlim.congr fun k => (supplyStep_iterate hNpos.ne' hD k F).symm
  · exact tendsto_supplyStep_iterate hN hu_pos hu1 F

/-! ### The supply-versus-collapse threshold (LT1, LT2) -/

/-- `F*` is positive for a supply rate in `(0, 1)`. -/
theorem supplyFixed_pos {N u : ℝ} (hN : 0 < N) (hu0 : 0 < u) (hu1 : u < 1) :
    0 < supplyFixed N u :=
  div_pos (by nlinarith) (supplyFixed_denom_pos hN hu0 hu1.le)

/-- **The odds of diversity at the algebraic fixed point** (LT1):
`1/F* - 1 = N ((1 - u)⁻² - 1)`. This holds algebraically for all `N > 0`; `supplyFixed N u` is an
attracting stationary probability in `[0, 1]` when `1 ≤ N` (`supplyStep_mem_Icc`,
`tendsto_supplyStep_iterate`). -/
theorem inv_supplyFixed_sub_one {N u : ℝ} (hN : 0 < N) (hu0 : 0 < u) (hu1 : u < 1) :
    1 / supplyFixed N u - 1 = N * (((1 - u) ^ 2)⁻¹ - 1) := by
  have hk : (1 - u) ^ 2 ≠ 0 := by nlinarith
  have hD := (supplyFixed_denom_pos hN hu0 hu1.le).ne'
  unfold supplyFixed
  field_simp
  ring

/-- **Supply keeps pace with collapse** (LT2). The diversity `1 - F*` at the algebraic fixed point
exceeds `1/2` exactly when `N ((1 - u)⁻² - 1) > 1`. For `1 ≤ N`, `F*` is also the globally
attracting stationary homozygosity in `[0, 1]`. -/
theorem half_lt_supplyDiversity_iff {N u : ℝ} (hN : 0 < N) (hu0 : 0 < u) (hu1 : u < 1) :
    1 / 2 < 1 - supplyFixed N u ↔ 1 < N * (((1 - u) ^ 2)⁻¹ - 1) := by
  have hF := supplyFixed_pos hN hu0 hu1
  have hodds : 1 < 1 / supplyFixed N u - 1 ↔ 2 * supplyFixed N u < 1 := by
    rw [lt_sub_iff_add_lt, one_add_one_eq_two, lt_div_iff₀ hF]
  rw [← inv_supplyFixed_sub_one hN hu0 hu1, hodds]
  constructor <;> intro h <;> linarith

/-! ### Isolated demes (LT13) -/

/-- **Minority deme against majority** (M4). Give the minority deme `w N` carriers with supply rate
`u_w`, and the majority `(1 - w) N` carriers with supply rate `u_maj`. Algebraically for any
`N > 0`, `supplyFixed (w * N) uw < supplyFixed ((1 - w) * N) um` iff
`w ((1 - u_w)⁻² - 1) > (1 - w) ((1 - u_maj)⁻² - 1)`. Having at least one carrier per deme
(`1 ≤ w * N` and `1 ≤ (1 - w) * N`) is **sufficient** uniformly across all `u ∈ [0, 1]` for
`[0, 1]`-invariance and global contraction, and is the physical condition for the coalescence
probability `1 / (w * N)` to lie in `[0, 1]` (for the affine map alone, contraction on `[0, 1]`
holds whenever `(1 - u)² ≤ w * N`, whereas `w * N < (1 - u)²` can diverge outside `[0, 1]`; see
`margin_more_diverse_stationary_Icc_iff` and `supplyStep_unstable_of_lt_one_example`). -/
theorem margin_more_diverse_iff {N w uw um : ℝ} (hN : 0 < N) (hw0 : 0 < w) (hw1 : w < 1)
    (huw0 : 0 < uw) (huw1 : uw < 1) (hum0 : 0 < um) (hum1 : um < 1) :
    supplyFixed (w * N) uw < supplyFixed ((1 - w) * N) um ↔
      (1 - w) * (((1 - um) ^ 2)⁻¹ - 1) < w * (((1 - uw) ^ 2)⁻¹ - 1) := by
  have hNw : 0 < w * N := mul_pos hw0 hN
  have hNm : 0 < (1 - w) * N := mul_pos (by linarith) hN
  have hFw := supplyFixed_pos hNw huw0 huw1
  have hFm := supplyFixed_pos hNm hum0 hum1
  have ew := inv_supplyFixed_sub_one hNw huw0 huw1
  have em := inv_supplyFixed_sub_one hNm hum0 hum1
  have hinv : supplyFixed (w * N) uw < supplyFixed ((1 - w) * N) um ↔
      1 / supplyFixed ((1 - w) * N) um < 1 / supplyFixed (w * N) uw :=
    (one_div_lt_one_div hFm hFw).symm
  have hscale : (1 - w) * N * (((1 - um) ^ 2)⁻¹ - 1) < w * N * (((1 - uw) ^ 2)⁻¹ - 1) ↔
      (1 - w) * (((1 - um) ^ 2)⁻¹ - 1) < w * (((1 - uw) ^ 2)⁻¹ - 1) := by
    rw [mul_right_comm (1 - w), mul_right_comm w]
    exact mul_lt_mul_iff_of_pos_right hN
  rw [hinv, ← hscale, ← ew, ← em]
  constructor <;> intro h <;> linarith

/-- For `1 ≤ N` and `u ∈ [0, 1]`, `supplyStep N u` maps `[0, 1]` into `[0, 1]`. -/
theorem supplyStep_mem_Icc {N u F : ℝ} (hN : 1 ≤ N) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) : supplyStep N u F ∈ Set.Icc 0 1 := by
  have hNpos : 0 < N := by linarith
  have hsq0 : 0 ≤ (1 - u) ^ 2 := sq_nonneg _
  have hsq1 : (1 - u) ^ 2 ≤ 1 := by nlinarith
  have hinner0 : 0 ≤ 1 / N + (1 - 1 / N) * F := by
    have h1 : 0 ≤ 1 / N := div_nonneg zero_le_one hNpos.le
    have h2 : 0 ≤ 1 - 1 / N := sub_nonneg.mpr (div_le_one_of_le₀ hN hNpos.le)
    nlinarith
  have hinner1 : 1 / N + (1 - 1 / N) * F ≤ 1 := by
    have h2 : 0 ≤ 1 - 1 / N := sub_nonneg.mpr (div_le_one_of_le₀ hN hNpos.le)
    nlinarith
  unfold supplyStep
  exact ⟨mul_nonneg hsq0 hinner0, by nlinarith⟩

/-- **Stationary minority-vs-majority diversity theorem**: when both demes have at least one
carrier (`1 ≤ w * N` and `1 ≤ (1 - w) * N`), each deme's dynamics converges globally to its
stationary homozygosity, and the minority deme is strictly more diverse at stationarity iff
`w ((1 - u_w)⁻² - 1) > (1 - w) ((1 - u_maj)⁻² - 1)`. See `margin_more_diverse_stationary_Icc_iff`
for the companion statement that also bundles `[0, 1]`-invariance and `supplyFixed ∈ [0, 1]`. -/
theorem margin_more_diverse_stationary_iff {N w uw um : ℝ} (hwN : 1 ≤ w * N)
    (hmN : 1 ≤ (1 - w) * N) (hw0 : 0 < w) (hw1 : w < 1) (huw0 : 0 < uw) (huw1 : uw < 1)
    (hum0 : 0 < um) (hum1 : um < 1) :
    (∀ F, Tendsto (fun k => (supplyStep (w * N) uw)^[k] F) atTop (𝓝 (supplyFixed (w * N) uw))) ∧
      (∀ F, Tendsto (fun k => (supplyStep ((1 - w) * N) um)^[k] F) atTop
        (𝓝 (supplyFixed ((1 - w) * N) um))) ∧
      (supplyFixed (w * N) uw < supplyFixed ((1 - w) * N) um ↔
        (1 - w) * (((1 - um) ^ 2)⁻¹ - 1) < w * (((1 - uw) ^ 2)⁻¹ - 1)) := by
  have hN : 0 < N := by
    by_contra hle
    have hnonpos : N ≤ 0 := not_lt.mp hle
    have : w * N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw0.le hnonpos
    linarith
  exact ⟨tendsto_supplyStep_iterate hwN huw0 huw1.le,
    tendsto_supplyStep_iterate hmN hum0 hum1.le,
    margin_more_diverse_iff hN hw0 hw1 huw0 huw1 hum0 hum1⟩

/-- **Stationary minority-vs-majority diversity with explicit `[0, 1]`-invariance**: bundles
`supplyStep_mem_Icc` and `supplyFixed ∈ [0, 1]` for both demes alongside global convergence and
the strict stationary diversity threshold. -/
theorem margin_more_diverse_stationary_Icc_iff {N w uw um : ℝ} (hwN : 1 ≤ w * N)
    (hmN : 1 ≤ (1 - w) * N) (hw0 : 0 < w) (hw1 : w < 1) (huw0 : 0 < uw) (huw1 : uw < 1)
    (hum0 : 0 < um) (hum1 : um < 1) :
    (∀ F ∈ Set.Icc (0 : ℝ) 1, supplyStep (w * N) uw F ∈ Set.Icc 0 1) ∧
    (∀ F ∈ Set.Icc (0 : ℝ) 1, supplyStep ((1 - w) * N) um F ∈ Set.Icc 0 1) ∧
    supplyFixed (w * N) uw ∈ Set.Icc 0 1 ∧
    supplyFixed ((1 - w) * N) um ∈ Set.Icc 0 1 ∧
    (∀ F, Tendsto (fun k => (supplyStep (w * N) uw)^[k] F) atTop (𝓝 (supplyFixed (w * N) uw))) ∧
    (∀ F, Tendsto (fun k => (supplyStep ((1 - w) * N) um)^[k] F) atTop
      (𝓝 (supplyFixed ((1 - w) * N) um))) ∧
    (supplyFixed (w * N) uw < supplyFixed ((1 - w) * N) um ↔
      (1 - w) * (((1 - um) ^ 2)⁻¹ - 1) < w * (((1 - uw) ^ 2)⁻¹ - 1)) := by
  obtain ⟨htw, htm, hiff⟩ :=
    margin_more_diverse_stationary_iff hwN hmN hw0 hw1 huw0 huw1 hum0 hum1
  have hmem_w : ∀ F ∈ Set.Icc (0 : ℝ) 1, supplyStep (w * N) uw F ∈ Set.Icc 0 1 :=
    fun F hF => supplyStep_mem_Icc hwN huw0.le huw1.le hF.1 hF.2
  have hmem_m : ∀ F ∈ Set.Icc (0 : ℝ) 1, supplyStep ((1 - w) * N) um F ∈ Set.Icc 0 1 :=
    fun F hF => supplyStep_mem_Icc hmN hum0.le hum1.le hF.1 hF.2
  have hfix_mem : ∀ {M u : ℝ}, 1 ≤ M → 0 < u → u < 1 → supplyFixed M u ∈ Set.Icc 0 1 :=
    fun {M u} hM hu0 hu1 => by
      have hiter : ∀ k : ℕ, (supplyStep M u)^[k] 0 ∈ Set.Icc (0 : ℝ) 1 := fun k => by
        induction k with
        | zero => simp
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          exact supplyStep_mem_Icc hM hu0.le hu1.le ih.1 ih.2
      exact isClosed_Icc.mem_of_tendsto (tendsto_supplyStep_iterate hM hu0 hu1.le 0)
        (Eventually.of_forall hiter)
  exact ⟨hmem_w, hmem_m, hfix_mem hwN huw0 huw1, hfix_mem hmN hum0 hum1, htw, htm, hiff⟩

/-- **Why sub-carrier demes can leave `[0, 1]` and diverge**: at `N = 100`, `w = 1/500`, `u = 1/10`,
we have `w * N = 1/5 < (1 - u)² = 81/100`, giving contraction factor `-81/25` (magnitude `> 1`,
divergent) and `supplyStep (1/5) (1/10) 0 = 81/20` (outside `[0, 1]`). -/
theorem supplyStep_unstable_of_lt_one_example :
    supplyContraction ((1 / 500 : ℝ) * 100) (1 / 10) = -81 / 25 ∧
      1 < |supplyContraction ((1 / 500 : ℝ) * 100) (1 / 10)| ∧
      supplyStep ((1 / 500 : ℝ) * 100) (1 / 10) 0 = 81 / 20 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold supplyContraction; norm_num
  · unfold supplyContraction; norm_num
  · unfold supplyStep; norm_num

/-! ### Without supply the map is the refit chain -/

/-- **At `u = 0` the map is the expected homozygosity of refitting** (S1 of the project). The
homozygosity of a model `p` is `1 - GS(p)`. After `k` refits on `m` samples its expected value is
the `k`-th iterate of `supplyStep m 0`. This derives the map from the chain when there is no
supply. -/
theorem one_sub_retrainExpect_giniSimpson {n m : ℕ} (hm : 0 < m) (k : ℕ) {p : Fin n → ℝ}
    (hp : ∑ i, p i = 1) :
    1 - retrainExpect m k giniSimpson p = (supplyStep m 0)^[k] (1 - giniSimpson p) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hD : (m : ℝ) - ((m : ℝ) - 1) * (1 - 0) ^ 2 ≠ 0 := by norm_num
  have hfix : supplyFixed (m : ℝ) 0 = 1 := by norm_num [supplyFixed]
  rw [supplyStep_iterate hmR hD, hfix, retrain_giniSimpson_iterate hm k hp, supplyContraction]
  ring

/-- **The uniform world has the same contraction.** The chain of `RefitMixing.lean` refits on `m`
samples and mixes with the uniform law at rate `u`. Its slope on the Gini-Simpson index equals the
contraction factor of `supplyStep`. -/
theorem mixContraction_eq_supplyContraction (m : ℕ) (u : ℝ) :
    mixContraction m u = supplyContraction m u := rfl

/-! ### Sanity check -/

/-- **Sanity check** (non-degenerate case). With `N = 100` carriers and supply rate `u = 1/10`,
the hypotheses hold, `F* = 81/1981`, and the stationary diversity exceeds `1/2`. With a single
carrier and the same rate it does not. A margin of weight `1/5` with rate `1/2` is more diverse
than a majority with rate `1/10`. -/
theorem supply_hypotheses :
    (1 : ℝ) ≤ 100 ∧ (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) < 1 ∧
      supplyFixed 100 (1 / 10) = 81 / 1981 ∧
      1 / 2 < 1 - supplyFixed 100 (1 / 10) ∧
      ¬ (1 / 2 < 1 - supplyFixed 1 (1 / 10)) ∧
      supplyFixed (1 / 5 * 100) (1 / 2) < supplyFixed ((1 - 1 / 5) * 100) (1 / 10) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num [supplyFixed], ?_, ?_, ?_⟩
  · rw [half_lt_supplyDiversity_iff (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [half_lt_supplyDiversity_iff (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [margin_more_diverse_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num

end LeanInterp.QueerSpectral.Surround
