import LeanInterp.CategoricalPhenomenology.Components

/-!
# Three embedded states: witnesses for Section 3.2 (Prentner)

We embed three states in the plane, as the toy model of Section 3.2 embeds its states by PCA:
`x₀ ↦ (1, 0)`, `x₁ ↦ (3, 4)` and `x₂ ↦ (0, 1)`. The cosine similarities are `3/5` between `x₀`
and `x₁`, `4/5` between `x₁` and `x₂`, and `0` between `x₀` and `x₂`. Every object below is the
similarity graph of these vectors, so it meets every hypothesis of Section 3.2.

* At `τ = 1/2` the graph is the path with edges `{x₀, x₁}` and `{x₁, x₂}`. It is connected, so
  `β₀ = 1`. Its inclusion category has no colimit and is not filtered, since the graph is not
  complete. So `β₀ = 1` does not mark a colimit taken inside the inclusion category. It does
  mark that the cliques glue to one connected object, the reading of `TotalCategory.lean`.
* From `τ = 7/10` down to `τ = 1/2` the edge `{x₀, x₁}` appears. So no restriction functor `F_res`
  fixes the cliques of the higher threshold, and the maximal clique `{x₀}` at `7/10` is not
  maximal at `1/2`.

## Main declarations

* `planeStates`, `cosineSim_planeStates_01`, `cosineSim_planeStates_12`,
  `cosineSim_planeStates_02`: the vectors and their similarities.
* `pathGraph_connected`, `pathGraph_betti0`, `pathGraph_ne_top`.
* `pathGraph_no_colimit`, `pathGraph_not_filtered`: connected, yet no colimit.
* `plane_no_restriction_functor`, `plane_maximal_not_preserved`.
-/

namespace LeanInterp.CategoricalPhenomenology

open CategoryTheory Limits
open scoped RealInnerProductSpace

/-- Three states embedded in the plane: `(1, 0)`, `(3, 4)` and `(0, 1)`. -/
noncomputable def planeStates : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1, 0], !₂[3, 4], !₂[0, 1]]

/-- The vector `(3, 4)` has length `5`. -/
theorem norm_planeStates_one : ‖planeStates 1‖ = 5 := by
  rw [EuclideanSpace.norm_eq]
  simp only [planeStates, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.sum_univ_two,
    PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
  rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- The vectors `(1, 0)` and `(0, 1)` have length `1`. -/
theorem norm_planeStates_zero_two : ‖planeStates 0‖ = 1 ∧ ‖planeStates 2‖ = 1 := by
  constructor <;>
  · rw [EuclideanSpace.norm_eq]
    simp [planeStates, Fin.sum_univ_two]

/-- The similarity of `x₀` and `x₁` is `3/5`. -/
theorem cosineSim_planeStates_01 : cosineSim (planeStates 0) (planeStates 1) = 3 / 5 := by
  rw [cosineSim, norm_planeStates_one, norm_planeStates_zero_two.1]
  simp [planeStates, PiLp.inner_apply, Fin.sum_univ_two]

/-- The similarity of `x₁` and `x₂` is `4/5`. -/
theorem cosineSim_planeStates_12 : cosineSim (planeStates 1) (planeStates 2) = 4 / 5 := by
  rw [cosineSim, norm_planeStates_one, norm_planeStates_zero_two.2]
  simp [planeStates, PiLp.inner_apply, Fin.sum_univ_two]

/-- The similarity of `x₀` and `x₂` is `0`: the vectors are orthogonal. -/
theorem cosineSim_planeStates_02 : cosineSim (planeStates 0) (planeStates 2) = 0 := by
  simp [cosineSim, planeStates, PiLp.inner_apply, Fin.sum_univ_two]

/-- The similarity graph of the three states at a threshold `τ`. -/
noncomputable abbrev planeGraph (τ : ℝ) : SimpleGraph (Fin 3) := simGraph planeStates τ

/-- At `τ = 1/2`, `x₀` and `x₁` are joined. -/
theorem planeGraph_half_adj01 : (planeGraph (1 / 2)).Adj 0 1 :=
  ⟨by decide, by rw [cosineSim_planeStates_01]; norm_num⟩

/-- At every `τ ≤ 4/5`, `x₁` and `x₂` are joined. -/
theorem planeGraph_adj12 {τ : ℝ} (hτ : τ ≤ 4 / 5) : (planeGraph τ).Adj 1 2 :=
  ⟨by decide, by rw [cosineSim_planeStates_12]; exact hτ⟩

/-- At every `τ > 0`, `x₀` and `x₂` are not joined. -/
theorem planeGraph_not_adj02 {τ : ℝ} (hτ : 0 < τ) : ¬ (planeGraph τ).Adj 0 2 := by
  rintro ⟨-, h⟩
  rw [cosineSim_planeStates_02] at h
  linarith

/-- At `τ = 7/10`, `x₀` and `x₁` are not joined. -/
theorem planeGraph_seventenths_not_adj01 : ¬ (planeGraph (7 / 10)).Adj 0 1 := by
  rintro ⟨-, h⟩
  rw [cosineSim_planeStates_01] at h
  norm_num at h

/-- **The path at `τ = 1/2` is connected.** -/
theorem pathGraph_connected : (planeGraph (1 / 2)).Connected := by
  have h01 := planeGraph_half_adj01.reachable
  have h12 := (planeGraph_adj12 (τ := 1 / 2) (by norm_num)).reachable
  have h0 : ∀ v, (planeGraph (1 / 2)).Reachable 0 v := by
    intro v
    fin_cases v
    · rfl
    · exact h01
    · exact h01.trans h12
  exact SimpleGraph.Connected.mk fun u v => (h0 u).symm.trans (h0 v)

/-- So `β₀ = 1` at `τ = 1/2`. -/
theorem pathGraph_betti0 : betti0 (planeGraph (1 / 2)) = 1 :=
  SimpleGraph.card_connectedComponent_eq_one_iff.mpr pathGraph_connected

/-- The path at `τ = 1/2` is not complete: `x₀` and `x₂` are not joined. -/
theorem pathGraph_ne_top : planeGraph (1 / 2) ≠ ⊤ := fun h =>
  planeGraph_not_adj02 (by norm_num : (0 : ℝ) < 1 / 2) (h ▸ (by decide : (⊤ : SimpleGraph
    (Fin 3)).Adj 0 2))

/-- **Finding: `β₀ = 1` does not mark a colimit inside the category** (Section 3.2.4 and
Fig. 9). At `τ = 1/2` the graph is connected, yet the inclusion category has no colimit: no clique
contains both `{x₀, x₁}` and `{x₁, x₂}`. -/
theorem pathGraph_no_colimit : ¬ HasColimit (𝟭 (Clique (planeGraph (1 / 2)))) :=
  fun h => pathGraph_ne_top (hasColimit_id_iff_eq_top.mp h)

/-- At `τ = 1/2` the inclusion category is not filtered in the nLab sense. The total category of
all thresholds is (`plane_total_filtered`). -/
theorem pathGraph_not_filtered : ¬ IsFiltered (Clique (planeGraph (1 / 2))) :=
  fun h => pathGraph_ne_top (isFiltered_iff_eq_top.mp h)

/-- Lowering the threshold from `7/10` to `1/2` adds edges. -/
theorem planeGraph_le : planeGraph (7 / 10) ≤ planeGraph (1 / 2) :=
  simGraph_anti planeStates (by norm_num)

/-- **Finding: no restriction functor `F_res : C_low → C_high`** (Eq. 3.2). For the thresholds
`7/10` and `1/2`, no functor from the cliques at `1/2` to the cliques at `7/10` fixes each clique
at `7/10`. -/
theorem plane_no_restriction_functor :
    ¬ ∃ R : Clique (planeGraph (1 / 2)) ⥤ Clique (planeGraph (7 / 10)),
      ∀ s, R.obj ((inclusionFunctor planeGraph_le).obj s) = s :=
  no_restriction_functor planeGraph_le planeGraph_half_adj01 planeGraph_seventenths_not_adj01

/-- At `τ = 7/10` the state `x₀` has no neighbour. -/
theorem planeGraph_seventenths_isolated (b : Fin 3) : ¬ (planeGraph (7 / 10)).Adj 0 b := by
  fin_cases b
  · exact (planeGraph (7 / 10)).loopless.irrefl 0
  · exact planeGraph_seventenths_not_adj01
  · exact planeGraph_not_adj02 (by norm_num)

/-- **Maximal cliques need not stay maximal under `F_inc`** (Fig. 10). The clique `{x₀}` is
maximal at `τ = 7/10` and not maximal at `τ = 1/2`. -/
theorem plane_maximal_not_preserved :
    IsMax (Clique.singleton (planeGraph (7 / 10)) 0) ∧
      ¬ IsMax (Clique.singleton (planeGraph (1 / 2)) 0) :=
  ⟨isMax_singleton planeGraph_seventenths_isolated, not_isMax_singleton planeGraph_half_adj01⟩

end LeanInterp.CategoricalPhenomenology
