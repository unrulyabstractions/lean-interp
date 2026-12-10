import LeanInterp.CausalAbstraction.Examples.MaximumModels

/-!
# Example 4: marginalization and variable merge are constructive abstractions

Example 4 claims that each step of the decomposition gives "a model that is a constructive
abstraction of the previous model under the corresponding operation". This file proves the
claim for the first two steps, for every aligned intervention of Remark 32.

* `marginal_abstracts_network`: the marginalized model `M₁` is a constructive abstraction of the
  network `M` under the marginalization of `Y₃` (Definition 36). The low-level output reads
  `Y₃ = ReLU(x₁ + x₂)`, and `M₁` reads `x₁ + x₂` instead. These agree because the inputs are
  positive, as the example stipulates.
* `merged_abstracts_marginal`: the merged model `M₂` is a constructive abstraction of `M₁` under
  the variable merge of `Y₁` and `Y₂` (Definition 37).

The domain of `ω^π` includes interventions on hidden and output neurons, with any real value.
The proofs cover all of them.

Two general facts describe which interventions are aligned and what `ω^π` does with them. Under a
marginalization an aligned intervention leaves the forgotten variables alone and keeps its values
(`marginalization_interventionMap`). Under a variable merge it fixes each cell completely or not
at all, and the merged value is the cell's setting (`variableMerge_interventionMap`).
-/

namespace CausalAbstraction

namespace Alignment

universe u v u'

variable {V : Type u} {Val : V → Type v} [∀ X, Nonempty (Val X)]

/-- Under the marginalization of `S`, a low-level variable lies in the cell of the kept variable
`X` exactly when it is `X`. -/
theorem marginalization_cell_eq_some {S : Set V} {XL : V} {X : {X // X ∉ S}} :
    (marginalization (Val := Val) S).cell XL = some X ↔ XL = X.val := by
  classical
  simp only [marginalization]
  split_ifs with h
  · simp only [false_iff]
    rintro rfl
    exact X.property h
  · constructor
    · intro hX; cases hX; rfl
    · intro hX; subst hX; rfl

/-- **Aligned interventions under a marginalization.** An intervention in the domain of `ω^π`
leaves the forgotten variables alone, and `ω^π` keeps its value on every other variable. -/
theorem marginalization_interventionMap {S : Set V} {xL : PartialSetting Val}
    {xH : PartialSetting fun X : {X // X ∉ S} ↦ Val X.val}
    (h : (marginalization S).interventionMap xL = some xH) :
    (∀ X ∈ S, xL X = none) ∧ ∀ X, xH X = xL X.val := by
  classical
  unfold interventionMap at h
  split_ifs at h with hal
  cases h
  refine ⟨fun X hX ↦ hal.right.left X (by simp [marginalization, hX]), fun X ↦ ?_⟩
  have hfix : (marginalization S).FixesCell xL X ↔ xL X.val ≠ none := by
    refine ⟨fun hf ↦ hf X.val (marginalization_cell_eq_some.2 rfl), fun hn XL hXL ↦ ?_⟩
    rwa [marginalization_cell_eq_some.1 hXL]
  dsimp only
  split_ifs with hf
  · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (hfix.1 hf)
    simp [marginalization, PartialSetting.overwrite, hx]
  · exact (not_not.1 (mt hfix.2 hf)).symm

/-- **Aligned interventions under a variable merge.** An intervention in the domain of `ω^π`
either leaves the whole cell of `Y` alone, and then `ω^π` does not fix `Y`; or it fixes the whole
cell, and then `ω^π` fixes `Y` to the setting of the cell. -/
theorem variableMerge_interventionMap {W : Type u'} {p : V → W} {hp : Function.Surjective p}
    {xL : PartialSetting Val} {xH : PartialSetting (MergedVal (Val := Val) p)}
    (h : (variableMerge (Val := Val) p hp).interventionMap xL = some xH) (Y : W) :
    (xH Y = none ∧ ∀ X, p X = Y → xL X = none) ∨
      ∃ w, xH Y = some w ∧ ∀ X : {X // p X = Y}, xL X.val = some (w X) := by
  classical
  unfold interventionMap at h
  split_ifs at h with hal
  cases h
  have hcell : ∀ X, (variableMerge (Val := Val) p hp).cell X = some Y ↔ p X = Y := fun X ↦
    ⟨fun hX ↦ Option.some_injective _ hX, fun hX ↦ congrArg some hX⟩
  dsimp only
  split_ifs with hfix
  · refine Or.inr ⟨_, rfl, fun X ↦ ?_⟩
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (hfix X.val ((hcell _).2 X.property))
    simp [PartialSetting.overwrite, hx]
  · refine Or.inl ⟨rfl, fun X hX ↦ ?_⟩
    exact ((hal.right.right Y).left.resolve_left hfix) X ((hcell X).2 hX)

end Alignment

namespace Examples.Example4

/-! ## Marginalization (Definition 36) -/

/-- On positive inputs the forgotten neuron `Y₃ = ReLU(x₁ + x₂)` equals `x₁ + x₂`. -/
theorem relu_add_pos (a b : Pos) : relu (a.val + b.val) = a.val + b.val :=
  max_eq_left (add_pos a.property b.property).le

/-- **Example 4, marginalization step.** The marginalized model `M₁` is a constructive abstraction
of the network `M` under the marginalization of `Y₃`: for every aligned intervention `x_L`,
`τ^π(Solve(M_{x_L})) = Solve(M₁_{ω^π(x_L)})`. -/
theorem marginal_abstracts_network :
    IsConstructiveAbstraction network marginalModel (Alignment.marginalization {NetVar.y3}) := by
  intro xL xH h
  obtain ⟨hy3, hxH⟩ := Alignment.marginalization_interventionMap h
  rw [solutionsCorrespond_iff_of_unique (existsUnique_network xL) (existsUnique_marginal _),
    solve_network, solve_marginal, Alignment.tau_eq_some]
  have hy3' : xL .y3 = none := hy3 .y3 rfl
  rintro ⟨X, hX⟩
  cases X <;> first
  | exact (not_kept_y3 hX).elim
  | simp [Alignment.marginalization, runNetwork, runMarginal, hxH, hy3', relu_add_pos,
      add_assoc]

/-! ## Variable merge (Definition 37) -/

/-- The variable merge of `Y₁` and `Y₂` into `Y*`. -/
noncomputable abbrev merge : Alignment KeptVal MergedVal :=
  Alignment.variableMerge mergeCell mergeCell_surjective

/-- What `ω^π` does on a single-neuron cell: the high-level intervention, read through the cell's
equivalence, is the low-level intervention on that neuron. -/
theorem merge_single {xL : PartialSetting KeptVal} {xH : PartialSetting MergedVal}
    (h : merge.interventionMap xL = some xH) (Y : MergedVar) (X₀ : KeptVar)
    (e : MergedVal Y ≃ KeptVal X₀) (h₀ : mergeCell X₀ = Y)
    (he : ∀ w, e w = w ⟨X₀, h₀⟩) : (xH Y).map e = xL X₀ := by
  rcases Alignment.variableMerge_interventionMap h Y with ⟨hY, hL⟩ | ⟨w, hY, hL⟩
  · rw [hY, hL X₀ h₀]; rfl
  · rw [hY, hL ⟨X₀, h₀⟩, Option.map_some, he]

/-- What `ω^π` does on the cell `{Y₁, Y₂}`: both neurons are fixed together, to the pair that the
high-level intervention gives `Y*`, or both are left alone. -/
theorem merge_pair {xL : PartialSetting KeptVal} {xH : PartialSetting MergedVal}
    (h : merge.interventionMap xL = some xH) (d : ℝ × ℝ) :
    ((xH .ystar).map cellY).getD d =
      ((xL (keep .y1)).getD d.1, (xL (keep .y2)).getD d.2) := by
  rcases Alignment.variableMerge_interventionMap h .ystar with ⟨hY, hL⟩ | ⟨w, hY, hL⟩
  · rw [hY, hL (keep .y1) rfl, hL (keep .y2) rfl]; rfl
  · rw [hY, hL ⟨keep .y1, rfl⟩, hL ⟨keep .y2, rfl⟩]; rfl

/-- **Example 4, variable-merge step.** The merged model `M₂` is a constructive abstraction of the
marginalized model `M₁` under the variable merge of `Y₁` and `Y₂`: for every aligned intervention
`x_L`, `τ^π(Solve(M₁_{x_L})) = Solve(M₂_{ω^π(x_L)})`. -/
theorem merged_abstracts_marginal :
    IsConstructiveAbstraction marginalModel mergedModel merge := by
  intro xL xH h
  rw [solutionsCorrespond_iff_of_unique (existsUnique_marginal xL) (existsUnique_merged _),
    solve_marginal, solve_merged, Alignment.tau_eq_some]
  have h1 := merge_single h .x1 (keep .x1) cellX₁ rfl fun _ ↦ rfl
  have h2 := merge_single h .x2 (keep .x2) cellX₂ rfl fun _ ↦ rfl
  have hz := merge_single h .z (keep .z) cellZ rfl fun _ ↦ rfl
  have hy := merge_pair h
  intro Y
  refine congrArg some ?_
  cases Y
  · apply cellX₁.injective
    rw [cellX₁_read, cellX₁_runMerged, h1]
    rfl
  · apply cellX₂.injective
    rw [cellX₂_read, cellX₂_runMerged, h2]
    rfl
  · apply cellY.injective
    rw [cellY_read, cellY_runMerged, cellX₁_runMerged, cellX₂_runMerged, h1, h2, hy]
    rfl
  · apply cellZ.injective
    rw [cellZ_read, cellZ_runMerged, cellY_runMerged, cellX₁_runMerged, cellX₂_runMerged, h1, h2,
      hy, hz]
    rfl

end Examples.Example4

end CausalAbstraction
