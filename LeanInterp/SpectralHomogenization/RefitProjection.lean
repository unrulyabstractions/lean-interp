import LeanInterp.BehaviorDynamics.RetrainingFixation

/-!
# Iterated refitting projects onto the vertices

We continue the refit chain of `Retraining.lean`: each round draws `m` names from the model and
refits to their empirical frequencies. `RefitSpectrum.lean` found the eigenvalue `1` part of the
refit operator: the affine functions of the model, read off the default behavior. This file shows
that the iterated operator converges to the projection onto that part, with an explicit rate. A
corollary proves that nothing else has eigenvalue `1` (`retrain_fixed_iff_affine`).

The **vertex projection** of an observable `f` is `(Π f)(p) = ∑ᵢ pᵢ f(δᵢ)`, where `δᵢ` is the
point mass on name `i`. It is the affine function that agrees with `f` at the vertices of the
simplex. Under refitting the chain fixes on one name, and name `i` wins with chance `pᵢ`
(`RetrainingFixation.lean`). So `E f(p_t)` tends to `∑ᵢ pᵢ f(δᵢ)`.

The rate comes from a split. On a probability vector `q`, the part `f(q) - (Π f)(q)` vanishes at
every point mass. So it is at most `2‖f‖` times the indicator that `q` is not fixed. The chance of
not being fixed after `k + 1` rounds is at most `(m/2) (1 - 1/m)^k GS(p)`
(`retrain_notFixed_le`). Together:

  `|E f(p_{k+1}) - ∑ᵢ pᵢ f(δᵢ)| ≤ m ‖f‖ (1 - 1/m)^k GS(p)`.

Here `‖f‖` bounds `|f|` on the refit grid, the vectors with shares in `(1/m)ℤ`, which contains the
vertices. Each run becomes peaky, and the ensemble keeps its default: this is the lottery.

## Main declarations

* `vertexProjection`: `∑ᵢ pᵢ f(δᵢ)`.
* `retrainExpect_vertexProjection`: the vertex projection is conserved by refitting.
* `retrainExpect_sub_vertexProjection_le`: **the rate bound** (target S7).
* `tendsto_retrainExpect_vertexProjection`: `E f(p_t) → ∑ᵢ pᵢ f(δᵢ)`.
* `retrainExpect_vanishing_le`, `tendsto_retrainExpect_vanishing`: a statistic that vanishes
  at point masses, such as the Gini-Simpson index or the entropy, tends to `0` in expectation.
* `retrain_fixed_iff_affine`: for `m ≥ 2` the eigenvalue-`1` eigenfunctions of refitting are
  exactly the affine functions `p ↦ ∑ᵢ pᵢ cᵢ` (the eigenvalue-`1` half of target S1(b)).
-/

namespace LeanInterp.SpectralHomogenization

open Finset Filter Topology LeanInterp LeanInterp.Homogenization LeanInterp.BehaviorDynamics

variable {n m : ℕ}

/-! ### The vertex projection -/

/-- **The vertex projection** of an observable `f`: `∑ᵢ pᵢ f(δᵢ)`, the affine function that
agrees with `f` at every point mass `δᵢ`. -/
noncomputable def vertexProjection (f : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ) : ℝ :=
  ∑ i, p i * f (Pi.single i 1)

/-- At a point mass the vertex projection is the value of `f` there. -/
theorem vertexProjection_single (f : (Fin n → ℝ) → ℝ) (j : Fin n) :
    vertexProjection f (Pi.single j 1) = f (Pi.single j 1) := by
  simp only [vertexProjection, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
    mem_univ, ↓reduceIte]

/-- **Refitting conserves the vertex projection**: `E (Π f)(p_k) = (Π f)(p₀)`. It is an affine
function of the shares, and every share is a martingale. -/
theorem retrainExpect_vertexProjection (hm : 0 < m) (k : ℕ) (f : (Fin n → ℝ) → ℝ)
    {p : Fin n → ℝ} (hp : ∑ i, p i = 1) :
    retrainExpect m k (vertexProjection f) p = vertexProjection f p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [retrainExpect_succ]
    simp only [fun z => ih (sum_sampledMessage hm z), vertexProjection, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [← mul_assoc, ← sum_mul, sampled_mean hp hm i]

/-! ### Values on the refit grid -/

open scoped Classical in
/-- **The observable cut down to the refit grid**: `f` on the empirical frequency vectors of
`m` draws, and `0` elsewhere. After one round the chain lives on this grid, so the cut changes no
expected value (`retrainExpect_gridCut`). -/
noncomputable def gridCut (m : ℕ) (f : (Fin n → ℝ) → ℝ) (q : Fin n → ℝ) : ℝ :=
  if ∃ z : Fin m → Fin n, q = sampledMessage z then f q else 0

/-- On a refit the cut observable is the observable. -/
theorem gridCut_sampledMessage (f : (Fin n → ℝ) → ℝ) (z : Fin m → Fin n) :
    gridCut m f (sampledMessage z) = f (sampledMessage z) :=
  ite_eq_left ⟨z, rfl⟩

/-- **After at least one round only the grid matters**:
`E (gridCut f)(p_{k+1}) = E f(p_{k+1})`. -/
theorem retrainExpect_gridCut (k : ℕ) (f : (Fin n → ℝ) → ℝ) :
    retrainExpect m (k + 1) (gridCut m f) = retrainExpect m (k + 1) f := by
  have hstep : retrainStep m (gridCut m f) = retrainStep m f := funext fun p =>
    sum_congr rfl fun z _ => by rw [gridCut_sampledMessage]
  rw [retrainExpect_succ', retrainExpect_succ', hstep]

/-- A bound on the grid bounds the cut observable everywhere. -/
theorem abs_gridCut_le {f : (Fin n → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ z : Fin m → Fin n, |f (sampledMessage z)| ≤ C) (q : Fin n → ℝ) :
    |gridCut m f q| ≤ C := by
  unfold gridCut
  split_ifs with h
  · obtain ⟨z, rfl⟩ := h
    exact hf z
  · simpa using hC

/-! ### The rate -/

/-- **The off-vertex part is at most `2C` times the indicator of not being fixed.** Let `|g| ≤ C`
everywhere. On a probability vector `q`, `g(q) - (Π g)(q)` vanishes when `q` is a point mass and
is at most `C + C` in size otherwise. -/
theorem abs_sub_vertexProjection_le {g : (Fin n → ℝ) → ℝ} {C : ℝ} (hg : ∀ q, |g q| ≤ C)
    {q : Fin n → ℝ} (hq : IsProbabilityVector q) :
    |g q - vertexProjection g q| ≤ 2 * C * notFixed q := by
  by_cases hfix : IsPointMass q
  · obtain ⟨j, hj⟩ := hfix
    have hfix' : notFixed q = 0 := ite_eq_left ⟨j, hj⟩
    rw [hfix', mul_zero, IsPointMass.eq_single hq hj, vertexProjection_single, sub_self,
      abs_zero]
  · have hnot : notFixed q = 1 := ite_eq_right hfix
    have hproj : |vertexProjection g q| ≤ C := by
      calc |vertexProjection g q| ≤ ∑ i, |q i * g (Pi.single i 1)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, q i * C := sum_le_sum fun i _ => by
            rw [abs_mul, abs_of_nonneg (hq.1 i)]
            exact mul_le_mul_of_nonneg_left (hg _) (hq.1 i)
        _ = C := by rw [← sum_mul, hq.2, one_mul]
    rw [hnot, mul_one]
    calc |g q - vertexProjection g q| ≤ |g q| + |vertexProjection g q| := abs_sub _ _
      _ ≤ C + C := add_le_add (hg q) hproj
      _ = 2 * C := by ring

/-- **Iterated refitting converges to the vertex projection at a geometric rate** (target S7).
Let `|f| ≤ C` on the refit grid of `m ≥ 2` draws. Then after `k + 1` rounds,
`|E f(p_{k+1}) - ∑ᵢ pᵢ f(δᵢ)| ≤ m C (1 - 1/m)^k GS(p₀)`. -/
theorem retrainExpect_sub_vertexProjection_le (hm : 2 ≤ m) (k : ℕ) {f : (Fin n → ℝ) → ℝ}
    {C : ℝ} (hf : ∀ z : Fin m → Fin n, |f (sampledMessage z)| ≤ C) {p : Fin n → ℝ}
    (hp : IsProbabilityVector p) :
    |retrainExpect m (k + 1) f p - vertexProjection f p| ≤
      m * C * (1 - 1 / m) ^ k * giniSimpson p := by
  have hm0 : 0 < m := by omega
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hp.2
    · exact hn
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf fun _ => ⟨0, hn⟩)
  set g := gridCut m f
  have hg : ∀ q, |g q| ≤ C := abs_gridCut_le hC hf
  have hvert : vertexProjection g = vertexProjection f := funext fun q =>
    sum_congr rfl fun i _ => by
      rw [← sampledMessage_const hm0 i]
      exact congrArg _ (gridCut_sampledMessage f _)
  -- Split `g` into its vertex projection and the rest.
  have hsplit : retrainExpect m (k + 1) f p =
      retrainExpect m (k + 1) (fun q => g q - vertexProjection g q) p + vertexProjection f p := by
    rw [← retrainExpect_gridCut, ← hvert, ← retrainExpect_vertexProjection hm0 (k + 1) g hp.2,
      ← retrainExpect_add]
    simp only [sub_add_cancel]
    rfl
  have hup := retrainExpect_mono hm0 (k + 1)
    (f := fun q => g q - vertexProjection g q) (g := fun q => 2 * C * notFixed q)
    (fun q hq => (abs_le.1 (abs_sub_vertexProjection_le hg hq)).2) hp
  have hlow := retrainExpect_mono hm0 (k + 1)
    (f := fun q => -(2 * C) * notFixed q) (g := fun q => g q - vertexProjection g q)
    (fun q hq => by linarith [(abs_le.1 (abs_sub_vertexProjection_le hg hq)).1]) hp
  rw [retrainExpect_const_mul] at hup hlow
  have hfix := retrain_notFixed_le hm k hp
  have hbound : 2 * C * retrainExpect m (k + 1) notFixed p ≤
      m * C * (1 - 1 / m) ^ k * giniSimpson p := by
    calc 2 * C * retrainExpect m (k + 1) notFixed p
        ≤ 2 * C * ((m / 2) * (1 - 1 / m) ^ k * giniSimpson p) :=
          mul_le_mul_of_nonneg_left hfix (by positivity)
      _ = m * C * (1 - 1 / m) ^ k * giniSimpson p := by ring
  rw [hsplit, add_sub_cancel_right, abs_le]
  constructor <;> linarith

/-- **`E f(p_t)` tends to the vertex projection** for `m ≥ 2` and `f` bounded on the grid. -/
theorem tendsto_retrainExpect_vertexProjection (hm : 2 ≤ m) {f : (Fin n → ℝ) → ℝ} {C : ℝ}
    (hf : ∀ z : Fin m → Fin n, |f (sampledMessage z)| ≤ C) {p : Fin n → ℝ}
    (hp : IsProbabilityVector p) :
    Tendsto (fun t => retrainExpect m t f p) atTop (𝓝 (vertexProjection f p)) := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hr0 : 0 ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hm1.le
  have hr1 : 1 - 1 / (m : ℝ) < 1 := by
    have : 0 < 1 / (m : ℝ) := by positivity
    linarith
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
    (m * C) |>.mul_const (giniSimpson p)
  rw [mul_zero, zero_mul] at hlim
  rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun k => norm_nonneg _)
    (fun k => retrainExpect_sub_vertexProjection_le hm k hf hp) hlim

/-- **A statistic that vanishes at point masses dies at the same rate.** Let `F(δᵢ) = 0` for
every name and `|F| ≤ C` on the grid. Then `|E F(p_{k+1})| ≤ m C (1 - 1/m)^k GS(p₀)`. Examples
are the Gini-Simpson index, the entropy of the profile, the expected deviance and `1 - κ`. -/
theorem retrainExpect_vanishing_le (hm : 2 ≤ m) (k : ℕ) {F : (Fin n → ℝ) → ℝ} {C : ℝ}
    (hF : ∀ i, F (Pi.single i 1) = 0) (hf : ∀ z : Fin m → Fin n, |F (sampledMessage z)| ≤ C)
    {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    |retrainExpect m (k + 1) F p| ≤ m * C * (1 - 1 / m) ^ k * giniSimpson p := by
  have hzero : vertexProjection F p = 0 := by simp [vertexProjection, hF]
  simpa [hzero] using retrainExpect_sub_vertexProjection_le hm k hf hp

/-- **A statistic that vanishes at point masses tends to `0` in expectation.** -/
theorem tendsto_retrainExpect_vanishing (hm : 2 ≤ m) {F : (Fin n → ℝ) → ℝ} {C : ℝ}
    (hF : ∀ i, F (Pi.single i 1) = 0) (hf : ∀ z : Fin m → Fin n, |F (sampledMessage z)| ≤ C)
    {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    Tendsto (fun t => retrainExpect m t F p) atTop (𝓝 0) := by
  have h := tendsto_retrainExpect_vertexProjection hm hf hp
  have hzero : vertexProjection F p = 0 := by simp [vertexProjection, hF]
  rwa [hzero] at h

/-! ### The eigenvalue-`1` functions are the affine ones -/

/-- **A function fixed by one round is fixed by every number of rounds.** If `Q f = f` on every
probability vector, then `E f(p_k) = f(p)` for every `k`. -/
theorem retrainExpect_of_fixed (hm : 0 < m) {f : (Fin n → ℝ) → ℝ}
    (hf : ∀ q, IsProbabilityVector q → retrainStep m f q = f q) (k : ℕ) {p : Fin n → ℝ}
    (hp : IsProbabilityVector p) : retrainExpect m k f p = f p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [retrainExpect_succ]
    simp only [fun z => ih (sampledMessage_isProbabilityVector hm z)]
    exact hf p hp

/-- **A function fixed by refitting is its own vertex projection** (the eigenvalue-`1` half of
target S1(b)). Let `m ≥ 2` and `Q f = f` on every probability vector. Then `E f(p_t) = f(p)` for
every `t`, while `E f(p_t)` tends to `∑ᵢ pᵢ f(δᵢ)` (`tendsto_retrainExpect_vertexProjection`). So
`f(p) = ∑ᵢ pᵢ f(δᵢ)`. -/
theorem eq_vertexProjection_of_retrain_fixed (hm : 2 ≤ m) {f : (Fin n → ℝ) → ℝ}
    (hf : ∀ q, IsProbabilityVector q → retrainStep m f q = f q) {p : Fin n → ℝ}
    (hp : IsProbabilityVector p) : f p = vertexProjection f p := by
  -- A bound on the finite grid: the sum of `|f|` over all samples.
  have hC : ∀ z : Fin m → Fin n, |f (sampledMessage z)| ≤ ∑ w, |f (sampledMessage w)| :=
    fun z => single_le_sum (f := fun w => |f (sampledMessage w)|)
      (fun w _ => abs_nonneg _) (mem_univ z)
  have hlim := tendsto_retrainExpect_vertexProjection hm hC hp
  have hconst : (fun t => retrainExpect m t f p) = fun _ => f p :=
    funext fun t => retrainExpect_of_fixed (by omega) hf t hp
  rw [hconst] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- **The eigenvalue-`1` eigenfunctions of refitting are exactly the affine functions of the
model** (the eigenvalue-`1` half of target S1(b), split from the open triangular form
`RetrainMonomialTriangular`). For `m ≥ 2`, one round fixes `f` on the simplex iff
`f(p) = ∑ᵢ pᵢ cᵢ` for some weights `c`. Such an `f` is a linear functional of the default
behavior, the expected readout under `p`. The forward half is
`eq_vertexProjection_of_retrain_fixed` with `cᵢ = f(δᵢ)`. The backward half is the conservation
of the vertex projection (`retrainExpect_vertexProjection`). This is the classical fact that
the neutral Wright-Fisher chain has only the affine functions as harmonic functions (Feller 1951;
Ewens 2004). -/
theorem retrain_fixed_iff_affine (hm : 2 ≤ m) {f : (Fin n → ℝ) → ℝ} :
    (∀ p, IsProbabilityVector p → retrainStep m f p = f p) ↔
      ∃ c : Fin n → ℝ, ∀ p, IsProbabilityVector p → f p = ∑ i, p i * c i := by
  have hm0 : 0 < m := by omega
  constructor
  · intro hf
    exact ⟨fun i => f (Pi.single i 1),
      fun p hp => eq_vertexProjection_of_retrain_fixed hm hf hp⟩
  · rintro ⟨c, hc⟩ p hp
    -- On the grid, `f` is the affine function `∑ᵢ qᵢ cᵢ`, whose mean is conserved.
    have hgrid : retrainStep m f p = retrainStep m (fun q => ∑ i, q i * c i) p :=
      sum_congr rfl fun z _ => by rw [hc _ (sampledMessage_isProbabilityVector hm0 z)]
    have hvert : ∀ q : Fin n → ℝ,
        vertexProjection (fun q => ∑ i, q i * c i) q = ∑ i, q i * c i := fun q => by
      simp only [vertexProjection, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
        mem_univ, ↓reduceIte]
    have hkeep := retrainExpect_vertexProjection hm0 1 (fun q => ∑ i, q i * c i) hp.2
    simp only [funext hvert] at hkeep
    rw [hgrid, hc p hp]
    exact hkeep

/-! ### Sanity check -/

/-- The Gini-Simpson index of a point mass is `0`. -/
theorem giniSimpson_single (i : Fin n) : giniSimpson (Pi.single i (1 : ℝ)) = 0 := by
  simp [giniSimpson, Pi.single_apply, ite_pow]

/-- On a probability vector the Gini-Simpson index lies in `[0, 1]`. -/
theorem abs_giniSimpson_le_one {q : Fin n → ℝ} (hq : IsProbabilityVector q) :
    |giniSimpson q| ≤ 1 := by
  have hsq : 0 ≤ ∑ i, q i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rw [abs_of_nonneg (giniSimpson_nonneg hq), giniSimpson]
  linarith

/-- **Sanity check for the hypotheses** of the rate bound: they hold in a non-degenerate case.
With `m = 2` draws on two names, the Gini-Simpson index vanishes at the point masses, is bounded
by `C = 1` on the grid, and is positive at the fair pair. -/
theorem refitProjection_hypotheses :
    IsProbabilityVector fairPair ∧ (∀ i : Fin 2, giniSimpson (Pi.single i (1 : ℝ)) = 0) ∧
      (∀ z : Fin 2 → Fin 2, |giniSimpson (sampledMessage z)| ≤ 1) ∧
      0 < giniSimpson fairPair :=
  ⟨fairPair_isProbabilityVector, giniSimpson_single,
    fun z => abs_giniSimpson_le_one (sampledMessage_isProbabilityVector (by norm_num) z),
    retrain_hypotheses.2.1⟩

/-- **Sanity check for `retrain_fixed_iff_affine`**: both sides of the equivalence are met in a
non-degenerate case, and the statement separates. With `m = 2` draws on two names, the share of
name `0` is fixed by one round, while the Gini-Simpson index is not fixed at the fair pair: one
round sends `1/2` to `1/4`. -/
theorem retrain_fixed_iff_affine_sanity :
    (∀ p : Fin 2 → ℝ, IsProbabilityVector p → retrainStep 2 (fun q => q 0) p = p 0) ∧
      retrainStep 2 giniSimpson fairPair ≠ giniSimpson fairPair := by
  refine ⟨(retrain_fixed_iff_affine le_rfl).2 ⟨Pi.single 0 1, fun p _ => ?_⟩, ?_⟩
  · simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  · rw [retrain_giniSimpson fairPair_isProbabilityVector.2 (by norm_num), retrain_fairPair.1]
    norm_num

end LeanInterp.SpectralHomogenization
