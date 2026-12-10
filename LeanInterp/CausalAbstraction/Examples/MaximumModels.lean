import LeanInterp.CausalAbstraction.Examples.Maximum
import LeanInterp.CausalAbstraction.Interchange

/-!
# Example 4: the three models of the maximum network (Geiger et al., Section 2.3.3)

Example 4 starts from a small ReLU network `M` that computes the maximum of two positive numbers.
It then builds a chain of simpler models, one per elementary alignment of Proposition 40. This
file defines the first three models of the chain and computes their runs. The file
`MaximumAbstraction.lean` proves that each model abstracts the previous one, and
`MaximumValueMerge.lean` treats the last step.

* **The network `M`.** Inputs `X₁, X₂` take positive real values and default to `1`. The hidden
  neurons are `Y₁ = ReLU(x₁ - x₂)`, `Y₂ = ReLU(x₂ - x₁)` and `Y₃ = ReLU(x₁ + x₂)`. The output is
  `Z = (y₁ + y₂ + y₃) / 2`. On every input it outputs `max(x₁, x₂)` (`solve_inputs_z`).
* **The marginalized model `M₁`** forgets `Y₃`. Its variables are those of `M` other than `Y₃`,
  exactly as in the alignment `Alignment.marginalization {Y₃}`. Its output mechanism is
  `Z = (y₁ + y₂ + x₁ + x₂) / 2`.
* **The merged model `M₂`** merges `Y₁` and `Y₂` into one variable `Y*`, as in the alignment
  `Alignment.variableMerge mergeCell`. A value of `Y*` is a setting of the cell `{Y₁, Y₂}`, so it
  is a pair of reals. Its mechanism is `Y* = (ReLU(x₁ - x₂), ReLU(x₂ - x₁))` and the output is
  `Z = (y*₁ + y*₂ + x₁ + x₂) / 2`.

The values of a merged variable are settings of its cell: functions on a subtype. We read them
through four equivalences (`cellX₁`, `cellX₂`, `cellZ`, `cellY`) with positive reals, reals and
pairs of reals.

Every hard intervention gives each model exactly one solution, computed layer by layer
(`solve_network`, `solve_marginal`, `solve_merged`).
-/

namespace CausalAbstraction.Examples.Example4

/-! ## The network `M` -/

/-- The positive real numbers: the values of the input neurons. -/
abbrev Pos := {x : ℝ // 0 < x}

/-- The default input value `1`. -/
def one : Pos := ⟨1, one_pos⟩

/-- The neurons of the network `M`. -/
inductive NetVar
  | x1 | x2 | y1 | y2 | y3 | z
  deriving DecidableEq

/-- Inputs take positive reals; hidden and output neurons take reals. -/
abbrev NetVal : NetVar → Type
  | .x1 | .x2 => Pos
  | .y1 | .y2 | .y3 | .z => ℝ

/-- Every neuron has a value. -/
instance : (X : NetVar) → Nonempty (NetVal X)
  | .x1 | .x2 => ⟨one⟩
  | .y1 | .y2 | .y3 | .z => ⟨(0 : ℝ)⟩

/-- **The network `M` of Example 4.** The inputs default to `1`. The hidden layer is
`ReLU([x₁, x₂] W)` with `W = [[1, -1, 1], [-1, 1, 1]]`, and the output is `(y₁ + y₂ + y₃) / 2`. -/
noncomputable def network : CausalModel NetVal :=
  ⟨fun
    | .x1 | .x2 => fun _ ↦ one
    | .y1 => fun v ↦ relu ((v .x1).val - (v .x2).val)
    | .y2 => fun v ↦ relu ((v .x2).val - (v .x1).val)
    | .y3 => fun v ↦ relu ((v .x1).val + (v .x2).val)
    | .z => fun v ↦ (v .y1 + v .y2 + v .y3) / 2⟩

/-- The run of `M` under the hard intervention `i`, computed layer by layer. -/
noncomputable def runNetwork (i : PartialSetting NetVal) : TotalSetting NetVal :=
  let a : Pos := (i .x1).getD one
  let b : Pos := (i .x2).getD one
  let e : ℝ := (i .y1).getD (relu (a.val - b.val))
  let f : ℝ := (i .y2).getD (relu (b.val - a.val))
  let g : ℝ := (i .y3).getD (relu (a.val + b.val))
  let o : ℝ := (i .z).getD ((e + f + g) / 2)
  fun | .x1 => a | .x2 => b | .y1 => e | .y2 => f | .y3 => g | .z => o

/-- The layer of each neuron: inputs `0`, hidden `1`, output `2`. -/
def NetVar.layer : NetVar → ℕ
  | .x1 | .x2 => 0
  | .y1 | .y2 | .y3 => 1
  | .z => 2

/-- The network is recursive: each mechanism reads only neurons of a lower layer. -/
theorem network_isRecursive : network.IsRecursive := by
  refine ⟨fun A B ↦ A.layer < B.layer, (measure NetVar.layer).wf, ?_⟩
  intro X v w h
  cases X
  · rfl
  · rfl
  all_goals simp only [network]
  · rw [h .x1 (by decide), h .x2 (by decide)]
  · rw [h .x1 (by decide), h .x2 (by decide)]
  · rw [h .x1 (by decide), h .x2 (by decide)]
  · rw [h .y1 (by decide), h .y2 (by decide), h .y3 (by decide)]

/-- The layer-by-layer run solves the network under any hard intervention. -/
theorem runNetwork_mem (i : PartialSetting NetVal) :
    runNetwork i ∈ (network.intervene (hard i)).solutions := by
  rw [mem_solutions_hard]
  refine ⟨fun X x hX ↦ ?_, fun X hX ↦ ?_⟩ <;> cases X <;> simp [runNetwork, hX, network]

/-- Every hard intervention gives the network exactly one solution. -/
theorem existsUnique_network (i : PartialSetting NetVal) :
    ∃! v, v ∈ (network.intervene (hard i)).solutions :=
  CausalModel.existsUnique_solution _ (network_isRecursive.hard i)

/-- The solution of the network under `i` is the layer-by-layer run. -/
theorem solve_network (i : PartialSetting NetVal) :
    (network.intervene (hard i)).solve = runNetwork i :=
  CausalModel.solve_eq _ (existsUnique_network i) (runNetwork_mem i)

/-- The input intervention `X₁ := a`, `X₂ := b`. -/
def inputs (a b : Pos) : PartialSetting NetVal :=
  .single .x1 (a : NetVal .x1) * .single .x2 (b : NetVal .x2)

/-- **The network computes the maximum** (Example 4): on the input `(a, b)` the output neuron
holds `max(a, b)`. -/
theorem solve_inputs_z (a b : Pos) :
    (network.intervene (hard (inputs a b))).solve .z = max a.val b.val := by
  rw [solve_network, ← network_output a.property b.property]
  simp [runNetwork, inputs, PartialSetting.mul_apply, PartialSetting.single, networkOutput]

/-! ## The marginalized model `M₁` -/

/-- The neurons kept by the marginalization of `Y₃` (Definition 36). -/
abbrev KeptVar := {X : NetVar // X ∉ ({.y3} : Set NetVar)}

/-- A kept neuron has the values it had in `M`. -/
abbrev KeptVal (X : KeptVar) : Type := NetVal X.val

/-- The kept neuron `X`, for `X ≠ Y₃`. -/
abbrev keep (X : NetVar) (h : X ≠ .y3 := by decide) : KeptVar := ⟨X, h⟩

/-- Every kept neuron has a value. -/
instance (X : KeptVar) : Nonempty (KeptVal X) := inferInstanceAs (Nonempty (NetVal X.val))

/-- The neuron `Y₃` is not kept. -/
theorem not_kept_y3 (h : NetVar.y3 ∉ ({.y3} : Set NetVar)) : False := h rfl

/-- **The marginalized model `M₁` of Example 4.** It drops `Y₃` and replaces it in the output
mechanism by its value `x₁ + x₂` on positive inputs: `Z = (y₁ + y₂ + x₁ + x₂) / 2`. -/
noncomputable def marginalModel : CausalModel KeptVal :=
  ⟨fun ⟨X, hX⟩ ↦ match X, hX with
    | .x1, _ | .x2, _ => fun _ ↦ one
    | .y1, _ => fun v ↦ relu ((v (keep .x1)).val - (v (keep .x2)).val)
    | .y2, _ => fun v ↦ relu ((v (keep .x2)).val - (v (keep .x1)).val)
    | .y3, h => (not_kept_y3 h).elim
    | .z, _ => fun v ↦
        (v (keep .y1) + v (keep .y2) + (v (keep .x1)).val + (v (keep .x2)).val) / 2⟩

/-- The run of `M₁` under the hard intervention `i`, computed layer by layer. -/
noncomputable def runMarginal (i : PartialSetting KeptVal) : TotalSetting KeptVal :=
  let a : Pos := (i (keep .x1)).getD one
  let b : Pos := (i (keep .x2)).getD one
  let e : ℝ := (i (keep .y1)).getD (relu (a.val - b.val))
  let f : ℝ := (i (keep .y2)).getD (relu (b.val - a.val))
  let o : ℝ := (i (keep .z)).getD ((e + f + a.val + b.val) / 2)
  fun ⟨X, hX⟩ ↦ match X, hX with
    | .x1, _ => a | .x2, _ => b | .y1, _ => e | .y2, _ => f
    | .y3, h => (not_kept_y3 h).elim
    | .z, _ => o

/-- `M₁` is recursive: each mechanism reads only neurons of a lower layer. -/
theorem marginalModel_isRecursive : marginalModel.IsRecursive := by
  refine ⟨fun A B ↦ A.val.layer < B.val.layer, (measure fun A : KeptVar ↦ A.val.layer).wf, ?_⟩
  rintro ⟨X, hX⟩ v w h
  have lower : ∀ Y (hY : Y ≠ .y3), Y.layer < X.layer → v (keep Y hY) = w (keep Y hY) :=
    fun Y hY hlt ↦ h (keep Y hY) hlt
  cases X
  · rfl
  · rfl
  · simp only [marginalModel]; rw [lower .x1 _ (by decide), lower .x2 _ (by decide)]
  · simp only [marginalModel]; rw [lower .x1 _ (by decide), lower .x2 _ (by decide)]
  · exact (not_kept_y3 hX).elim
  · simp only [marginalModel]
    rw [lower .x1 _ (by decide), lower .x2 _ (by decide), lower .y1 _ (by decide),
      lower .y2 _ (by decide)]

/-- The layer-by-layer run solves `M₁` under any hard intervention. -/
theorem runMarginal_mem (i : PartialSetting KeptVal) :
    runMarginal i ∈ (marginalModel.intervene (hard i)).solutions := by
  rw [mem_solutions_hard]
  refine ⟨fun ⟨X, hX⟩ x hx ↦ ?_, fun ⟨X, hX⟩ hx ↦ ?_⟩ <;> cases X <;>
    first
    | exact (not_kept_y3 hX).elim
    | simp [runMarginal, hx, marginalModel]

/-- Every hard intervention gives `M₁` exactly one solution. -/
theorem existsUnique_marginal (i : PartialSetting KeptVal) :
    ∃! v, v ∈ (marginalModel.intervene (hard i)).solutions :=
  CausalModel.existsUnique_solution _ (marginalModel_isRecursive.hard i)

/-- The solution of `M₁` under `i` is the layer-by-layer run. -/
theorem solve_marginal (i : PartialSetting KeptVal) :
    (marginalModel.intervene (hard i)).solve = runMarginal i :=
  CausalModel.solve_eq _ (existsUnique_marginal i) (runMarginal_mem i)

/-! ## The merged model `M₂` -/

/-- The variables of `M₂`: the inputs, the merged hidden variable `Y*`, and the output. -/
inductive MergedVar
  | x1 | x2 | ystar | z
  deriving DecidableEq, Fintype

/-- The partition of Definition 37: `Y₁` and `Y₂` form the cell of `Y*`. Every other neuron is a
cell of its own. (`Y₃` is not a kept neuron; its image is irrelevant.) -/
def mergeCellOf : NetVar → MergedVar
  | .x1 => .x1 | .x2 => .x2 | .y1 | .y2 | .y3 => .ystar | .z => .z

/-- The partition of the kept neurons into the cells of `M₂`. -/
def mergeCell (X : KeptVar) : MergedVar := mergeCellOf X.val

/-- Every variable of `M₂` has a non-empty cell. -/
theorem mergeCell_surjective : Function.Surjective mergeCell := by
  intro Y
  cases Y
  · exact ⟨keep .x1, rfl⟩
  · exact ⟨keep .x2, rfl⟩
  · exact ⟨keep .y1, rfl⟩
  · exact ⟨keep .z, rfl⟩

/-- The values of a variable of `M₂`: settings of its cell (Definition 37). -/
abbrev MergedVal := Alignment.MergedVal (Val := KeptVal) mergeCell

/-- Every variable of `M₂` has a value. -/
instance (Y : MergedVar) : Nonempty (MergedVal Y) := ⟨fun _ ↦ Classical.arbitrary _⟩

/-- A cell with one neuron `X₀`: its settings are the values of `X₀`. -/
def singleCell (Y : MergedVar) (X₀ : KeptVar) (h₀ : mergeCell X₀ = Y)
    (huniq : ∀ X, mergeCell X = Y → X = X₀) : MergedVal Y ≃ KeptVal X₀ where
  toFun w := w ⟨X₀, h₀⟩
  invFun a X := (huniq X.val X.property).symm ▸ a
  left_inv w := by
    funext ⟨X, hX⟩
    obtain rfl := huniq X hX
    rfl
  right_inv _ := rfl

/-- The cell of `X₁` is `{X₁}`: its settings are positive reals. -/
def cellX₁ : MergedVal .x1 ≃ Pos :=
  singleCell .x1 (keep .x1) rfl fun ⟨X, _⟩ h ↦ by cases X <;> first | rfl | cases h

/-- The cell of `X₂` is `{X₂}`: its settings are positive reals. -/
def cellX₂ : MergedVal .x2 ≃ Pos :=
  singleCell .x2 (keep .x2) rfl fun ⟨X, _⟩ h ↦ by cases X <;> first | rfl | cases h

/-- The cell of `Z` is `{Z}`: its settings are reals. -/
def cellZ : MergedVal .z ≃ ℝ :=
  singleCell .z (keep .z) rfl fun ⟨X, _⟩ h ↦ by cases X <;> first | rfl | cases h

/-- Build a setting of the cell `{Y₁, Y₂}` from the values of `Y₁` and `Y₂`. -/
def pairSetting (s : ℝ × ℝ) : MergedVal .ystar := fun ⟨⟨X, hX⟩, hp⟩ ↦
  match X, hX, hp with
  | .y1, _, _ => s.1
  | .y2, _, _ => s.2
  | .y3, h, _ => (not_kept_y3 h).elim
  | .x1, _, h | .x2, _, h | .z, _, h => by cases h

/-- The cell of `Y*` is `{Y₁, Y₂}`: its settings are pairs of reals `(y₁, y₂)`. -/
def cellY : MergedVal .ystar ≃ ℝ × ℝ where
  toFun w := (w ⟨keep .y1, rfl⟩, w ⟨keep .y2, rfl⟩)
  invFun := pairSetting
  left_inv w := by
    funext ⟨⟨X, hX⟩, hp⟩
    cases X <;> first | rfl | exact (not_kept_y3 hX).elim | cases hp
  right_inv _ := rfl

/-- **The merged model `M₂` of Example 4.** The merged variable is
`Y* = (ReLU(x₁ - x₂), ReLU(x₂ - x₁))` and the output is `Z = (y*₁ + y*₂ + x₁ + x₂) / 2`. -/
noncomputable def mergedModel : CausalModel MergedVal :=
  ⟨fun
    | .x1 => fun _ ↦ cellX₁.symm one
    | .x2 => fun _ ↦ cellX₂.symm one
    | .ystar => fun v ↦ cellY.symm (relu ((cellX₁ (v .x1)).val - (cellX₂ (v .x2)).val),
        relu ((cellX₂ (v .x2)).val - (cellX₁ (v .x1)).val))
    | .z => fun v ↦ cellZ.symm (((cellY (v .ystar)).1 + (cellY (v .ystar)).2 +
        (cellX₁ (v .x1)).val + (cellX₂ (v .x2)).val) / 2)⟩

/-- The run of `M₂` under the hard intervention `i`, computed layer by layer. -/
noncomputable def runMerged (i : PartialSetting MergedVal) : TotalSetting MergedVal :=
  let a : Pos := ((i .x1).map cellX₁).getD one
  let b : Pos := ((i .x2).map cellX₂).getD one
  let s : ℝ × ℝ := ((i .ystar).map cellY).getD (relu (a.val - b.val), relu (b.val - a.val))
  let o : ℝ := ((i .z).map cellZ).getD ((s.1 + s.2 + a.val + b.val) / 2)
  fun | .x1 => cellX₁.symm a | .x2 => cellX₂.symm b | .ystar => cellY.symm s | .z => cellZ.symm o

/-- Reading the cell of `X₁` off a setting of the kept neurons gives the value of `X₁`. -/
theorem cellX₁_read (v : TotalSetting KeptVal) : cellX₁ (fun X ↦ v X.val) = v (keep .x1) := rfl

/-- Reading the cell of `X₂` off a setting of the kept neurons gives the value of `X₂`. -/
theorem cellX₂_read (v : TotalSetting KeptVal) : cellX₂ (fun X ↦ v X.val) = v (keep .x2) := rfl

/-- Reading the cell of `Y*` off a setting of the kept neurons gives the pair `(y₁, y₂)`. -/
theorem cellY_read (v : TotalSetting KeptVal) :
    cellY (fun X ↦ v X.val) = (v (keep .y1), v (keep .y2)) := rfl

/-- Reading the cell of `Z` off a setting of the kept neurons gives the value of `Z`. -/
theorem cellZ_read (v : TotalSetting KeptVal) : cellZ (fun X ↦ v X.val) = v (keep .z) := rfl

/-- The input `X₁` in the run of `M₂`. -/
theorem cellX₁_runMerged (i : PartialSetting MergedVal) :
    cellX₁ (runMerged i .x1) = ((i .x1).map cellX₁).getD one :=
  cellX₁.apply_symm_apply _

/-- The input `X₂` in the run of `M₂`. -/
theorem cellX₂_runMerged (i : PartialSetting MergedVal) :
    cellX₂ (runMerged i .x2) = ((i .x2).map cellX₂).getD one :=
  cellX₂.apply_symm_apply _

/-- The merged variable `Y*` in the run of `M₂`. -/
theorem cellY_runMerged (i : PartialSetting MergedVal) :
    cellY (runMerged i .ystar) = ((i .ystar).map cellY).getD
      (relu ((cellX₁ (runMerged i .x1)).val - (cellX₂ (runMerged i .x2)).val),
        relu ((cellX₂ (runMerged i .x2)).val - (cellX₁ (runMerged i .x1)).val)) := by
  rw [cellX₁_runMerged, cellX₂_runMerged]
  exact cellY.apply_symm_apply _

/-- The output `Z` in the run of `M₂`. -/
theorem cellZ_runMerged (i : PartialSetting MergedVal) :
    cellZ (runMerged i .z) = ((i .z).map cellZ).getD
      (((cellY (runMerged i .ystar)).1 + (cellY (runMerged i .ystar)).2 +
        (cellX₁ (runMerged i .x1)).val + (cellX₂ (runMerged i .x2)).val) / 2) := by
  rw [cellX₁_runMerged, cellX₂_runMerged, cellY_runMerged, cellX₁_runMerged, cellX₂_runMerged]
  exact cellZ.apply_symm_apply _

/-- The layer of each variable of `M₂`. -/
def MergedVar.layer : MergedVar → ℕ
  | .x1 | .x2 => 0
  | .ystar => 1
  | .z => 2

/-- `M₂` is recursive: each mechanism reads only variables of a lower layer. -/
theorem mergedModel_isRecursive : mergedModel.IsRecursive := by
  refine ⟨fun A B ↦ A.layer < B.layer, (measure MergedVar.layer).wf, ?_⟩
  intro X v w h
  cases X
  · rfl
  · rfl
  · simp only [mergedModel]; rw [h .x1 (by decide), h .x2 (by decide)]
  · simp only [mergedModel]; rw [h .x1 (by decide), h .x2 (by decide), h .ystar (by decide)]

/-- The layer-by-layer run solves `M₂` under any hard intervention. -/
theorem runMerged_mem (i : PartialSetting MergedVal) :
    runMerged i ∈ (mergedModel.intervene (hard i)).solutions := by
  rw [mem_solutions_hard]
  refine ⟨fun X x hx ↦ ?_, fun X hx ↦ ?_⟩ <;> cases X <;> simp [runMerged, hx, mergedModel]

/-- Every hard intervention gives `M₂` exactly one solution. -/
theorem existsUnique_merged (i : PartialSetting MergedVal) :
    ∃! v, v ∈ (mergedModel.intervene (hard i)).solutions :=
  CausalModel.existsUnique_solution _ (mergedModel_isRecursive.hard i)

/-- The solution of `M₂` under `i` is the layer-by-layer run. -/
theorem solve_merged (i : PartialSetting MergedVal) :
    (mergedModel.intervene (hard i)).solve = runMerged i :=
  CausalModel.solve_eq _ (existsUnique_merged i) (runMerged_mem i)

/-- The only solution of `M₂` under `i` is the layer-by-layer run. -/
theorem solutions_merged (i : PartialSetting MergedVal) :
    (mergedModel.intervene (hard i)).solutions = {runMerged i} := by
  ext v
  exact ⟨fun hv ↦ (existsUnique_merged i).unique hv (runMerged_mem i),
    fun hv ↦ hv ▸ runMerged_mem i⟩

end CausalAbstraction.Examples.Example4
