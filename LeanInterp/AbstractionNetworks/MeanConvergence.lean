import LeanInterp.AbstractionNetworks.Diffusion
import LeanInterp.AbstractionNetworks.MeanConvergenceSpectral
import LeanInterp.AbstractionNetworks.Examples

/-!
# The mean dynamics converges for all nonnegative shares

D'Acunto, Di Lorenzo and Barbarossa, Section 6.6, the mean part of Theorem 25 (Equations 82 to 84).

Every agent keeps a share `a_i > 0` of its own mean and takes nonnegative shares of what its
edges send: the embedded coarse mean `V_e µ_j` and the abstracted fine mean `V_eᵀ µ_i`. The shares
at each node sum to one (Equation 34). We prove that the means converge from every start.

The proof has two steps.

* **No growth.** An embedding `V_e` keeps lengths and an abstraction `V_eᵀ` shortens them, because
  `V_e` is a Stiefel matrix. Each new mean is a convex combination of such vectors, so the largest
  length over the nodes never grows. The powers of the step are therefore bounded.
* **Averaging.** With `a` below every keep share, the step is `a I + (1 - a) T`, where `T` is the
  step for rescaled shares. Such an averaged, power-bounded map has convergent powers
  (`tendsto_pow_apply_of_averaged`).

The theorem does not need connectivity. It settles `MeanDynamicsConverges`. It says nothing about
the limit; the paper's description of the limit (Equation 36) is wrong (`Chain`).

## Main declarations

* `CausalAbstractionNetwork.meanStepLinear`: the mean step as a linear map.
* `CausalAbstractionNetwork.norm_meanStep_apply_le`: the largest node length does not grow.
* `CausalAbstractionNetwork.meanStep_averaged`: the step is `a I + (1 - a) T`.
* `CausalAbstractionNetwork.meanStep_converges`: convergence from every start.
* `meanDynamicsConverges`: the open statement `MeanDynamicsConverges` is true.
* `Examples.TwoNodes.unequalShares`, `Examples.TwoNodes.meanStep_converges_sanity`: the hypotheses
  hold for shares that are not heat shares.
-/

namespace AbstractionNetworks

open Module Filter Topology
open scoped Matrix RealInnerProductSpace

namespace CausalAbstractionNetwork

variable {N E : Type*} [Fintype N] [Fintype E] [DecidableEq N] {G : CausalAbstractionNetwork N E}

/-! ## Embeddings keep lengths, abstractions shorten them -/

/-- Abstracting an embedded vector gives it back, for a Stiefel embedding. -/
theorem toEuclideanLin_transpose_apply {m n : ℕ} {V : Matrix (Fin m) (Fin n) ℝ} (hV : IsStiefel V)
    (y : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin Vᵀ (Matrix.toEuclideanLin V y) = y := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.ofLp_toLpLin, hV.transpose_mulVec_mulVec]

/-- A Stiefel embedding keeps lengths: `‖V y‖ = ‖y‖`. -/
theorem norm_toEuclideanLin_of_isStiefel {m n : ℕ} {V : Matrix (Fin m) (Fin n) ℝ}
    (hV : IsStiefel V) (y : EuclideanSpace ℝ (Fin n)) : ‖Matrix.toEuclideanLin V y‖ = ‖y‖ := by
  have hinner : ‖Matrix.toEuclideanLin V y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← LinearMap.adjoint_inner_right, adjoint_toEuclideanLin, toEuclideanLin_transpose_apply hV]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hinner

/-- The abstraction of a Stiefel embedding shortens lengths: `‖Vᵀ x‖ ≤ ‖x‖`. Indeed
`‖Vᵀ x‖² = ⟪V Vᵀ x, x⟫ ≤ ‖V Vᵀ x‖ ‖x‖ = ‖Vᵀ x‖ ‖x‖`. -/
theorem norm_toEuclideanLin_transpose_le {m n : ℕ} {V : Matrix (Fin m) (Fin n) ℝ}
    (hV : IsStiefel V) (x : EuclideanSpace ℝ (Fin m)) : ‖Matrix.toEuclideanLin Vᵀ x‖ ≤ ‖x‖ := by
  set z := Matrix.toEuclideanLin Vᵀ x
  have hsq : ‖z‖ ^ 2 ≤ ‖z‖ * ‖x‖ := by
    have h1 : ‖z‖ ^ 2 = ⟪Matrix.toEuclideanLin V z, x⟫ := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, adjoint_toEuclideanLin,
        Matrix.transpose_transpose, real_inner_comm]
    rw [h1, ← norm_toEuclideanLin_of_isStiefel hV z]
    exact real_inner_le_norm _ _
  nlinarith [norm_nonneg z, norm_nonneg x]

/-! ## The mean step as a linear map -/

/-- The mean step of Equations 82 to 84 is linear in the means. -/
noncomputable def meanStepLinear (W : MeanWeights G) :
    G.toSheaf.Cochain0 →ₗ[ℝ] G.toSheaf.Cochain0 where
  toFun := meanStep W
  map_add' x y := by
    have hkeep : (WithLp.toLp 2 fun i ↦ W.keep i • x i + W.keep i • y i : G.toSheaf.Cochain0) =
        (WithLp.toLp 2 fun i ↦ W.keep i • x i) + WithLp.toLp 2 fun i ↦ W.keep i • y i := rfl
    simp only [meanStep, PiLp.add_apply, map_add, smul_add, PiLp.single_add,
      Finset.sum_add_distrib]
    rw [hkeep]
    abel
  map_smul' c x := by
    have hkeep : (WithLp.toLp 2 fun i ↦ W.keep i • c • x i : G.toSheaf.Cochain0) =
        c • WithLp.toLp 2 fun i ↦ W.keep i • x i := by
      refine PiLp.ext fun i ↦ ?_
      simp [smul_comm c]
    have hedge : ∀ (v : N) (s : ℝ) (w : Stalk (G.dim v)),
        (PiLp.single 2 v (s • c • w) : G.toSheaf.Cochain0) = c • PiLp.single 2 v (s • w) := by
      intro v s w
      rw [smul_comm s c, G.toSheaf.single_smul]
    simp only [meanStep, PiLp.smul_apply, map_smul, hedge, ← smul_add, ← Finset.smul_sum,
      RingHom.id_apply]
    rw [hkeep, smul_add]

omit [Fintype N] in
/-- The linear mean step is the mean step. -/
@[simp] theorem meanStepLinear_apply (W : MeanWeights G) (x : G.toSheaf.Cochain0) :
    meanStepLinear W x = meanStep W x := rfl

/-! ## The largest node length does not grow -/

omit [Fintype N] [Fintype E] in
/-- A vector placed at node `v` has, at node `i`, the length of the vector when `v = i` and length
zero otherwise. -/
theorem norm_single_apply_le (v i : N) (a : Stalk (G.dim v)) {c : ℝ} (ha : ‖a‖ ≤ c) :
    ‖(PiLp.single 2 v a : G.toSheaf.Cochain0) i‖ ≤ if v = i then c else 0 := by
  by_cases h : v = i
  · subst h; simpa using ha
  · rw [PiLp.single_eq_of_ne' 2 h, norm_zero]
    simp [h]

omit [Fintype N] in
/-- **The mean step does not lengthen the means.** If every node mean has length at most `c`, so
does every node mean after one step. The new mean is a convex combination of the old mean, of
embedded coarse means (same length) and of abstracted fine means (shorter). -/
theorem norm_meanStep_apply_le [Finite N] (hG : G.IsConsistent) (W : MeanWeights G)
    (hkeep : ∀ v, 0 ≤ W.keep v) (hdown : ∀ e, 0 ≤ W.down e) (hup : ∀ e, 0 ≤ W.up e)
    {x : G.toSheaf.Cochain0} {c : ℝ} (hx : ∀ i, ‖x i‖ ≤ c) (i : N) : ‖meanStep W x i‖ ≤ c := by
  have := Fintype.ofFinite N
  have hfine : ∀ e, ‖(PiLp.single 2 (G.fine e) (W.down e • Matrix.toEuclideanLin (G.embedding e)
      (x (G.coarse e))) : G.toSheaf.Cochain0) i‖ ≤ if G.fine e = i then W.down e * c else 0 := by
    intro e
    refine norm_single_apply_le _ _ _ ?_
    rw [norm_smul, Real.norm_of_nonneg (hdown e), norm_toEuclideanLin_of_isStiefel (hG e)]
    exact mul_le_mul_of_nonneg_left (hx _) (hdown e)
  have hcoarse : ∀ e, ‖(PiLp.single 2 (G.coarse e) (W.up e • Matrix.toEuclideanLin
      (G.embedding e)ᵀ (x (G.fine e))) : G.toSheaf.Cochain0) i‖ ≤
        if G.coarse e = i then W.up e * c else 0 := by
    intro e
    refine norm_single_apply_le _ _ _ ?_
    rw [norm_smul, Real.norm_of_nonneg (hup e)]
    exact mul_le_mul_of_nonneg_left ((norm_toEuclideanLin_transpose_le (hG e) _).trans (hx _))
      (hup e)
  have hsum := W.sum_eq_one i
  rw [Finset.sum_filter, Finset.sum_filter] at hsum
  calc ‖meanStep W x i‖
      ≤ W.keep i * c + ∑ e, ((if G.fine e = i then W.down e * c else 0) +
          if G.coarse e = i then W.up e * c else 0) := by
        simp only [meanStep, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [PiLp.toLp_apply, norm_smul, Real.norm_of_nonneg (hkeep i)]
          exact mul_le_mul_of_nonneg_left (hx i) (hkeep i)
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
          exact (norm_add_le _ _).trans (add_le_add (hfine e) (hcoarse e))
    _ = c := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul]
        rw [Finset.sum_filter, Finset.sum_filter]
        linear_combination c * hsum

/-- **The powers of the mean step are bounded.** Each node mean stays within the length `‖x‖` of
the start, so the whole cochain stays within `√|N| ‖x‖`. -/
theorem isPowerBounded_meanStep (hG : G.IsConsistent) (W : MeanWeights G)
    (hkeep : ∀ v, 0 ≤ W.keep v) (hdown : ∀ e, 0 ≤ W.down e) (hup : ∀ e, 0 ≤ W.up e) :
    IsPowerBounded (meanStepLinear W) := by
  refine ⟨Real.sqrt (Fintype.card N), fun t x ↦ ?_⟩
  have hnode : ∀ i, ‖((meanStepLinear W) ^ t) x i‖ ≤ ‖x‖ := by
    induction t with
    | zero => exact fun i ↦ PiLp.norm_apply_le x i
    | succ t ih =>
      intro i
      rw [pow_succ', mul_apply_eq_comp, meanStepLinear_apply]
      exact norm_meanStep_apply_le hG W hkeep hdown hup ih i
  rw [PiLp.norm_eq_of_L2]
  calc Real.sqrt (∑ i, ‖((meanStepLinear W) ^ t) x i‖ ^ 2)
      ≤ Real.sqrt (∑ _i : N, ‖x‖ ^ 2) := by
        gcongr with i
        exact hnode i
    _ = Real.sqrt (Fintype.card N) * ‖x‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
          Real.sqrt_sq (norm_nonneg x)]

/-! ## The mean step is averaged -/

/-- The shares rescaled by `1 - a` after removing `a` from every keep share. -/
noncomputable def MeanWeights.rescale (W : MeanWeights G) (a : ℝ) (ha : a < 1) :
    MeanWeights G where
  keep v := (W.keep v - a) / (1 - a)
  down e := W.down e / (1 - a)
  up e := W.up e / (1 - a)
  sum_eq_one v := by
    have hb : (1 - a) ≠ 0 := (sub_pos.2 ha).ne'
    rw [← Finset.sum_div, ← Finset.sum_div]
    field_simp
    linear_combination W.sum_eq_one v

omit [Fintype N] in
/-- **The mean step is averaged:** `M = a I + (1 - a) T`, where `T` is the mean step for the
rescaled shares. -/
theorem meanStep_averaged (W : MeanWeights G) {a : ℝ} (ha : a < 1) :
    meanStepLinear W = a • 1 + (1 - a) • meanStepLinear (W.rescale a ha) := by
  have hb : (1 - a) ≠ 0 := (sub_pos.2 ha).ne'
  refine LinearMap.ext fun x ↦ ?_
  have hkeep : (WithLp.toLp 2 fun i ↦ W.keep i • x i : G.toSheaf.Cochain0) =
      a • x + (1 - a) • WithLp.toLp 2 fun i ↦ ((W.keep i - a) / (1 - a)) • x i := by
    refine PiLp.ext fun i ↦ ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_smul, ← add_smul]
    congr 1
    field_simp
    ring
  have hscale : ∀ (v : N) (s : ℝ) (w : Stalk (G.dim v)),
      (1 - a) • (PiLp.single 2 v ((s / (1 - a)) • w) : G.toSheaf.Cochain0) =
        PiLp.single 2 v (s • w) := by
    intro v s w
    rw [← G.toSheaf.single_smul, smul_smul, mul_div_cancel₀ s hb]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    meanStepLinear_apply, meanStep, MeanWeights.rescale, smul_add, Finset.smul_sum, hscale]
  rw [hkeep]
  abel

omit [Fintype N] in
/-- Below positive keep shares there is a common share `a` with `0 < a < 1`. -/
theorem exists_averaging_share [Finite N] (W : MeanWeights G) (hkeep : ∀ v, 0 < W.keep v)
    (hdown : ∀ e, 0 ≤ W.down e) (hup : ∀ e, 0 ≤ W.up e) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ v, a ≤ W.keep v := by
  have := Fintype.ofFinite N
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨1 / 2, by norm_num, by norm_num, fun v ↦ hN.elim v⟩
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_min_image Finset.univ W.keep Finset.univ_nonempty
  have hle : W.keep v₀ ≤ 1 := by
    have h := W.sum_eq_one v₀
    have h1 := Finset.sum_nonneg fun e (_ : e ∈ Finset.univ.filter (G.fine · = v₀)) ↦ hdown e
    have h2 := Finset.sum_nonneg fun e (_ : e ∈ Finset.univ.filter (G.coarse · = v₀)) ↦ hup e
    linarith
  refine ⟨W.keep v₀ / 2, by linarith [hkeep v₀], by linarith, fun v ↦ ?_⟩
  linarith [hv₀ v (Finset.mem_univ v), hkeep v₀]

omit [Fintype N] in
/-- **The mean dynamics converges** (the mean part of Theorem 25, without the limit). In a
consistent network with positive keep shares and nonnegative edge shares, the means `M^t x`
converge from every start `x`. Connectivity is not needed. -/
theorem meanStep_converges [Finite N] (hG : G.IsConsistent) (W : MeanWeights G)
    (hkeep : ∀ v, 0 < W.keep v) (hdown : ∀ e, 0 ≤ W.down e) (hup : ∀ e, 0 ≤ W.up e)
    (x : G.toSheaf.Cochain0) : ∃ y, Tendsto (fun t : ℕ ↦ (meanStep W)^[t] x) atTop (𝓝 y) := by
  have := Fintype.ofFinite N
  obtain ⟨a, ha0, ha1, hle⟩ := exists_averaging_share W hkeep hdown hup
  have hb : 0 < 1 - a := sub_pos.2 ha1
  have hT := isPowerBounded_meanStep hG (W.rescale a ha1)
    (fun v ↦ div_nonneg (sub_nonneg.2 (hle v)) hb.le) (fun e ↦ div_nonneg (hdown e) hb.le)
    (fun e ↦ div_nonneg (hup e) hb.le)
  have hM := isPowerBounded_meanStep hG W (fun v ↦ (hkeep v).le) hdown hup
  obtain ⟨y, hy⟩ := tendsto_pow_apply_of_averaged ha0 ha1 (meanStep_averaged W ha1) hM hT x
  refine ⟨y, hy.congr fun t ↦ ?_⟩
  rw [pow_apply_eq_iterate]
  rfl

end CausalAbstractionNetwork

/-- **`MeanDynamicsConverges` holds.** The open statement of `Diffusion.lean` is a consequence of
`CausalAbstractionNetwork.meanStep_converges`, which does not even use connectivity. -/
theorem meanDynamicsConverges : CausalAbstractionNetwork.MeanDynamicsConverges := by
  intro N E _ _ _ G W hG _ hkeep hdown hup x
  exact CausalAbstractionNetwork.meanStep_converges hG W hkeep hdown hup x

/-! ## Sanity: shares that are not heat shares -/

namespace Examples.TwoNodes

open CausalAbstractionNetwork

/-- Unequal shares on the two-node network: the fine agent keeps `3/4` and takes `1/4` of the
embedded coarse mean; the coarse agent keeps `1/3` and takes `2/3` of the abstracted fine mean.
The two edge shares differ, so these are not heat shares. -/
noncomputable def unequalShares : MeanWeights network where
  keep
    | .fine => 3 / 4
    | .coarse => 1 / 3
  down _ := 1 / 4
  up _ := 2 / 3
  sum_eq_one v := by
    cases v <;> simp [network] <;> norm_num

/-- **The hypotheses of `meanStep_converges` hold non-degenerately.** The two-node network is
consistent and connected, the keep shares are positive, the edge shares are positive and unequal,
and the means converge from every start. -/
theorem meanStep_converges_sanity :
    network.IsConsistent ∧ network.toSheaf.graph.Connected ∧
      (∀ v, 0 < unequalShares.keep v) ∧ (∀ e, 0 < unequalShares.down e) ∧
      (∀ e, 0 < unequalShares.up e) ∧ unequalShares.down () ≠ unequalShares.up () ∧
      ∀ x, ∃ y, Tendsto (fun t : ℕ ↦ (meanStep unequalShares)^[t] x) atTop (𝓝 y) := by
  have hkeep : ∀ v, 0 < unequalShares.keep v := by
    rintro (_ | _) <;> simp [unequalShares]
  refine ⟨consistent, connected, hkeep, fun _ ↦ by norm_num [unequalShares],
    fun _ ↦ by norm_num [unequalShares], by norm_num [unequalShares], fun x ↦ ?_⟩
  exact meanStep_converges consistent unequalShares hkeep (fun _ ↦ by norm_num [unequalShares])
    (fun _ ↦ by norm_num [unequalShares]) x

end Examples.TwoNodes

end AbstractionNetworks
