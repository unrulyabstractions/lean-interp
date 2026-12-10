import LeanInterp.CausalAbstraction.Examples.MaximumAbstraction

/-!
# Example 4: the value merge step

The last step of Example 4 merges the values of `Y* = (y₁, y₂)` into one bit, "is `x₁ ≥ x₂`?".
The paper's value-merged model has the mechanisms `Y* = 1[x₁ ≥ x₂]` and
`Z = y* · x₁ + (1 - y*) · x₂` (`valueModel`). The paper says that this model is a constructive
abstraction of the merged model `M₂`. We find that this cannot hold in the sense of
Definition 33, and we prove what does hold.

**What fails.** No value merge into a set with at most two values is a constructive abstraction of
`M₂`, whatever the high-level model (`valueMerge_not_constructive`). The argument uses only the
interventions in the domain of `ω^π` (Remark 32).
* The input `X₁ := 1 + a` with `a = 0, 1, 2` makes `Y* = (a, 0)`. Equation (3) for these inputs
  forces the value-merge map `δ` to be defined at these three points.
* Two of the three points get the same bit. Fixing `Y*` to either point is an aligned
  intervention, and both go to the same high-level intervention.
* The low-level outputs differ: `Z = (a + 2) / 2` with the default inputs `1, 1`. The high-level
  model gives one output for both, so Equation (3) fails for one of them.

The hypotheses on `δ` are weaker than the example's: `δ` must be defined on every value of `X₁`
and one-to-one on the values of `Z`. The example's maps are the identity on `X₁`, `X₂` and `Z`.

**What holds.** The paper's model agrees with `M₂` on every input intervention when the bit is read
as `1[y₂ = 0]` (`valueModel_agrees_on_inputs`). With the paper's map `δ(y₁, y₂) = 1[y₁ ≥ 0]` it
does not: that map is `1` on every value that `Y*` takes, so it misreads the input `(1, 2)`
(`paper_readout_fails`).
-/

namespace CausalAbstraction

namespace Alignment

universe u v v'

variable {V : Type u} {Val : V → Type v} [∀ X, Nonempty (Val X)] {Val' : V → Type v'}

/-- Under a value merge, `ω^π` reads every fixed value through `δ`. -/
theorem valueMerge_interventionMap_eq {δ : ∀ X, Val X → Option (Val' X)}
    {hδ : ∀ X (y : Val' X), ∃ x, δ X x = some y} {xL : PartialSetting Val}
    {xH : PartialSetting Val'} (h : (valueMerge δ hδ).interventionMap xL = some xH) (X : V) :
    xH X = (xL X).bind (δ X) := by
  classical
  unfold interventionMap at h
  split_ifs at h with hal
  cases h
  dsimp only
  cases hX : xL X with
  | none =>
    have hnot : ¬ (valueMerge δ hδ).FixesCell xL X := fun hf ↦ hf X rfl hX
    simp [hnot]
  | some x =>
    have hfix : (valueMerge δ hδ).FixesCell xL X := by
      intro XL hXL
      cases hXL
      simp [hX]
    simp only [hfix, ↓reduceIte]
    simp [valueMerge, PartialSetting.overwrite, hX]

/-- Under a value merge, a finitely supported intervention whose values `δ` reads is aligned, and
`ω^π` reads each of its values through `δ`. -/
theorem valueMerge_interventionMap_of_defined {δ : ∀ X, Val X → Option (Val' X)}
    {hδ : ∀ X (y : Val' X), ∃ x, δ X x = some y} {xL : PartialSetting Val}
    (hfin : xL.support.Finite) (hdef : ∀ X x, xL X = some x → (δ X x).isSome) :
    (valueMerge δ hδ).interventionMap xL = some fun X ↦ (xL X).bind (δ X) := by
  classical
  have hcell : ∀ XL X, (valueMerge δ hδ).cell XL = some X ↔ XL = X :=
    fun _ _ ↦ Option.some_inj
  have hal : (valueMerge δ hδ).IsAligned xL := by
    refine ⟨hfin, fun XL h ↦ (Option.some_ne_none _ h).elim, fun X ↦ ⟨?_, fun hf ↦ ?_⟩⟩
    · by_cases hX : xL X = none
      · exact Or.inr fun XL hXL ↦ by rwa [(hcell XL X).1 hXL]
      · exact Or.inl fun XL hXL ↦ by rwa [(hcell XL X).1 hXL]
    · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (hf X ((hcell X X).2 rfl))
      simpa [valueMerge, PartialSetting.overwrite, hx] using hdef X x hx
  obtain ⟨xH, hxH⟩ : ∃ xH, (valueMerge δ hδ).interventionMap xL = some xH :=
    ⟨_, by unfold interventionMap; simp only [hal, ↓reduceIte]; rfl⟩
  rw [hxH]
  exact congrArg some (funext (valueMerge_interventionMap_eq hxH))

end Alignment

/-- Equation (3) forces `τ` to be defined on every solution of the intervened low-level model. -/
theorem SolutionsCorrespond.exists_tau {V : Type*} {Val : V → Type*} {V' : Type*}
    {Val' : V' → Type*} {τ : TotalSetting Val → Option (TotalSetting Val')}
    {M : CausalModel Val} {I : Interventional Val} {M' : CausalModel Val'}
    {I' : Interventional Val'} (h : SolutionsCorrespond τ M I M' I') {v : TotalSetting Val}
    (hv : v ∈ (M.intervene I).solutions) : ∃ u, τ v = some u := by
  have hmem : τ v ∈ τ '' (M.intervene I).solutions := Set.mem_image_of_mem τ hv
  rw [h] at hmem
  obtain ⟨u, -, hu⟩ := hmem
  exact ⟨u, hu.symm⟩

namespace Examples.Example4

/-! ## The paper's value-merged model -/

/-- The values after the value merge: the inputs keep positive reals, `Y*` becomes a bit, and the
output keeps reals. -/
abbrev BitVal : MergedVar → Type
  | .x1 | .x2 => Pos
  | .ystar => Bool
  | .z => ℝ

/-- Every variable of the value-merged model has a value. -/
instance : (Y : MergedVar) → Nonempty (BitVal Y)
  | .x1 | .x2 => ⟨one⟩
  | .ystar => ⟨true⟩
  | .z => ⟨(0 : ℝ)⟩

/-- The bit `y*` as the real number `1` or `0`. -/
def bitToReal (b : Bool) : ℝ := if b then 1 else 0

/-- **The paper's value-merged model.** `Y* = 1[x₁ ≥ x₂]` and `Z = y* · x₁ + (1 - y*) · x₂`. -/
noncomputable def valueModel : CausalModel BitVal :=
  ⟨fun
    | .x1 | .x2 => fun _ ↦ one
    | .ystar => fun v ↦ decide ((v .x2).val ≤ (v .x1).val)
    | .z => fun v ↦
        bitToReal (v .ystar) * (v .x1).val + (1 - bitToReal (v .ystar)) * (v .x2).val⟩

/-- The run of the value-merged model under the hard intervention `i`. -/
noncomputable def runValue (i : PartialSetting BitVal) : TotalSetting BitVal :=
  let a : Pos := (i .x1).getD one
  let b : Pos := (i .x2).getD one
  let c : Bool := (i .ystar).getD (decide (b.val ≤ a.val))
  let o : ℝ := (i .z).getD (bitToReal c * a.val + (1 - bitToReal c) * b.val)
  fun | .x1 => a | .x2 => b | .ystar => c | .z => o

/-- The value-merged model is recursive: each mechanism reads only variables of a lower layer. -/
theorem valueModel_isRecursive : valueModel.IsRecursive := by
  refine ⟨fun A B ↦ A.layer < B.layer, (measure MergedVar.layer).wf, ?_⟩
  intro X v w h
  cases X
  · rfl
  · rfl
  · simp only [valueModel]; rw [h .x1 (by decide), h .x2 (by decide)]
  · simp only [valueModel]; rw [h .x1 (by decide), h .x2 (by decide), h .ystar (by decide)]

/-- The run solves the value-merged model under any hard intervention. -/
theorem runValue_mem (i : PartialSetting BitVal) :
    runValue i ∈ (valueModel.intervene (hard i)).solutions := by
  rw [mem_solutions_hard]
  refine ⟨fun X x hx ↦ ?_, fun X hx ↦ ?_⟩ <;> cases X <;> simp [runValue, hx, valueModel]

/-- Every hard intervention gives the value-merged model exactly one solution. -/
theorem existsUnique_value (i : PartialSetting BitVal) :
    ∃! v, v ∈ (valueModel.intervene (hard i)).solutions :=
  CausalModel.existsUnique_solution _ (valueModel_isRecursive.hard i)

/-- The solution of the value-merged model under `i` is the run. -/
theorem solve_value (i : PartialSetting BitVal) :
    (valueModel.intervene (hard i)).solve = runValue i :=
  CausalModel.solve_eq _ (existsUnique_value i) (runValue_mem i)

/-! ## Two value-merge maps -/

open Classical in
/-- The value merge that works on inputs: keep `X₁`, `X₂`, `Z`, and read `Y* = (y₁, y₂)` as the bit
`1[y₂ = 0]`, which is `1[x₁ ≥ x₂]` on the values the network produces. -/
noncomputable def readOrder : (Y : MergedVar) → MergedVal Y → Option (BitVal Y)
  | .x1, w => some (cellX₁ w)
  | .x2, w => some (cellX₂ w)
  | .ystar, w => some (decide ((cellY w).2 = 0))
  | .z, w => some (cellZ w)

open Classical in
/-- The paper's value merge: read `Y* = (y₁, y₂)` as the bit `1[y₁ ≥ 0]`. -/
noncomputable def readPaper : (Y : MergedVar) → MergedVal Y → Option (BitVal Y)
  | .x1, w => some (cellX₁ w)
  | .x2, w => some (cellX₂ w)
  | .ystar, w => some (decide (0 ≤ (cellY w).1))
  | .z, w => some (cellZ w)

/-- `readOrder` reaches every high-level value (Definition 38 asks `δ` to be surjective). -/
theorem readOrder_surjective : ∀ Y (y : BitVal Y), ∃ w, readOrder Y w = some y
  | .x1, y => ⟨cellX₁.symm y, by simp [readOrder]⟩
  | .x2, y => ⟨cellX₂.symm y, by simp [readOrder]⟩
  | .ystar, true => ⟨cellY.symm (0, 0), by simp [readOrder]⟩
  | .ystar, false => ⟨cellY.symm (0, 1), by simp [readOrder]⟩
  | .z, y => ⟨cellZ.symm y, by simp [readOrder]⟩

/-- `readPaper` reaches every high-level value. -/
theorem readPaper_surjective : ∀ Y (y : BitVal Y), ∃ w, readPaper Y w = some y
  | .x1, y => ⟨cellX₁.symm y, by simp [readPaper]⟩
  | .x2, y => ⟨cellX₂.symm y, by simp [readPaper]⟩
  | .ystar, true => ⟨cellY.symm (0, 0), by simp [readPaper]⟩
  | .ystar, false => ⟨cellY.symm (-1, 0), by simp [readPaper]⟩
  | .z, y => ⟨cellZ.symm y, by simp [readPaper]⟩

/-- The value merge of Definition 38 with the map `readOrder`. -/
noncomputable abbrev orderMerge : Alignment MergedVal BitVal :=
  Alignment.valueMerge readOrder readOrder_surjective

/-- The value merge of Definition 38 with the paper's map `readPaper`. -/
noncomputable abbrev paperMerge : Alignment MergedVal BitVal :=
  Alignment.valueMerge readPaper readPaper_surjective

/-! ## What holds: agreement on inputs -/

/-- `bitToReal 1[b ≤ a]` is the order bit of `Maximum.lean`. -/
theorem bitToReal_decide (a b : ℝ) : bitToReal (decide (b ≤ a)) = order a b := by
  unfold bitToReal order
  split_ifs <;> simp_all

/-- **Example 4, value merge on inputs.** The paper's value-merged model agrees with `M₂` on every
aligned input intervention, when `Y*` is read as `1[y₂ = 0]`: Equation (3) holds for every
aligned `x_L` that fixes neither `Y*` nor `Z`. -/
theorem valueModel_agrees_on_inputs {xL : PartialSetting MergedVal} {xH : PartialSetting BitVal}
    (h : orderMerge.interventionMap xL = some xH) (hy : xL .ystar = none) (hz : xL .z = none) :
    SolutionsCorrespond orderMerge.tau mergedModel (hard xL) valueModel (hard xH) := by
  have hH := Alignment.valueMerge_interventionMap_eq h
  have h1 : xH .x1 = (xL .x1).map cellX₁ := by rw [hH]; cases xL .x1 <;> rfl
  have h2 : xH .x2 = (xL .x2).map cellX₂ := by rw [hH]; cases xL .x2 <;> rfl
  have hy' : xH .ystar = none := by rw [hH, hy]; rfl
  have hz' : xH .z = none := by rw [hH, hz]; rfl
  rw [solutionsCorrespond_iff_of_unique (existsUnique_merged xL) (existsUnique_value xH),
    solve_merged, solve_value, Alignment.tau_eq_some]
  intro Y
  cases Y
  · change some (cellX₁ (runMerged xL .x1)) = some (runValue xH .x1)
    rw [cellX₁_runMerged]
    simp [runValue, h1]
  · change some (cellX₂ (runMerged xL .x2)) = some (runValue xH .x2)
    rw [cellX₂_runMerged]
    simp [runValue, h2]
  · change some (decide ((cellY (runMerged xL .ystar)).snd = 0)) = some (runValue xH .ystar)
    rw [cellY_runMerged, cellX₁_runMerged, cellX₂_runMerged, hy]
    simp only [runValue, h1, h2, hy', Option.map_none, Option.getD_none, Option.some.injEq]
    generalize ((xL .x1).map cellX₁).getD one = a
    generalize ((xL .x2).map cellX₂).getD one = b
    simp [valueMerge_reads_order]
  · change some (cellZ (runMerged xL .z)) = some (runValue xH .z)
    rw [cellZ_runMerged, cellY_runMerged, cellX₁_runMerged, cellX₂_runMerged, hy, hz]
    simp only [runValue, h1, h2, hy', hz', Option.map_none, Option.getD_none, Option.some.injEq]
    generalize ((xL .x1).map cellX₁).getD one = a
    generalize ((xL .x2).map cellX₂).getD one = b
    rw [marginalized_output a.property b.property, bitToReal_decide, valueMerged_output]

/-- The paper's map misreads one input. On the input `X₂ := 2` (with `X₁` at its default `1`)
the paper's map reads `Y*` as `1`, while the high-level model computes `1[1 ≥ 2] = 0`. -/
theorem paper_readout_fails :
    let xL : PartialSetting MergedVal := .single .x2 (cellX₂.symm ⟨2, two_pos⟩)
    ∃ xH, paperMerge.interventionMap xL = some xH ∧
      ¬ SolutionsCorrespond paperMerge.tau mergedModel (hard xL) valueModel (hard xH) := by
  intro xL
  obtain ⟨xH, hmap⟩ : ∃ xH, paperMerge.interventionMap xL = some xH :=
    ⟨_, Alignment.valueMerge_interventionMap_of_defined (Set.toFinite _)
      (fun X x _ ↦ by cases X <;> rfl)⟩
  refine ⟨xH, hmap, fun hc ↦ ?_⟩
  have hH := Alignment.valueMerge_interventionMap_eq hmap
  have h1 : xH .x1 = none := by rw [hH]; simp [xL]
  have h2 : xH .x2 = some ⟨2, two_pos⟩ := by rw [hH]; simp [xL, readPaper]
  have hy : xH .ystar = none := by rw [hH]; simp [xL]
  rw [solutionsCorrespond_iff_of_unique (existsUnique_merged xL) (existsUnique_value _),
    solve_merged, solve_value, Alignment.tau_eq_some] at hc
  have hY := hc .ystar
  change some (decide (0 ≤ (cellY (runMerged xL .ystar)).fst)) = some (runValue xH .ystar) at hY
  have hrelu : ∀ t, 0 ≤ relu t := fun t ↦ le_max_right t 0
  rw [cellY_runMerged] at hY
  simp [xL, runValue, h1, h2, hy, one, hrelu] at hY

/-! ## What fails: no value merge into a bit is a constructive abstraction -/

/-- The setting `(a, 0)` of the cell `{Y₁, Y₂}`. -/
noncomputable def pairPoint (a : Fin 3) : MergedVal .ystar := cellY.symm ((a : ℝ), 0)

/-- The input `X₁ := 1 + a`, with `X₂` at its default `1`. -/
noncomputable def shiftedInput (a : Fin 3) : PartialSetting MergedVal :=
  .single .x1 (cellX₁.symm ⟨1 + a, by positivity⟩)

/-- On the input `X₁ := 1 + a`, the network sets `Y* = (a, 0)`. -/
theorem runMerged_shiftedInput (a : Fin 3) :
    runMerged (shiftedInput a) .ystar = pairPoint a := by
  apply cellY.injective
  rw [cellY_runMerged, cellX₁_runMerged, cellX₂_runMerged]
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  simp [shiftedInput, pairPoint, PartialSetting.single, relu, one, ha]

/-- Fixing `Y* := (a, 0)` with the default inputs `1, 1` gives the output `(a + 2) / 2`. -/
theorem runMerged_pairPoint (a : Fin 3) :
    cellZ (runMerged (.single .ystar (pairPoint a)) .z) = ((a : ℝ) + 0 + 1 + 1) / 2 := by
  rw [cellZ_runMerged, cellY_runMerged, cellX₁_runMerged, cellX₂_runMerged]
  simp [pairPoint, PartialSetting.single, one]

/-- **Example 4, value merge (correction).** Take any value merge whose map `δ` sends `Y*` into a
set with at most two values, is defined on every value of `X₁`, and is one-to-one on the values of
`Z`. Then no high-level model `H` is a constructive abstraction of `M₂` under it. In particular
the paper's value-merged model is not one (`valueModel_not_constructive`). -/
theorem valueMerge_not_constructive {ValH : MergedVar → Type}
    [Fintype (ValH .ystar)] (hcard : Fintype.card (ValH .ystar) ≤ 2)
    (δ : ∀ Y, MergedVal Y → Option (ValH Y)) (hδ : ∀ Y (y : ValH Y), ∃ w, δ Y w = some y)
    (hx1 : ∀ w, (δ .x1 w).isSome)
    (hz : ∀ w w' c, δ .z w = some c → δ .z w' = some c → w = w') (H : CausalModel ValH) :
    ¬ IsConstructiveAbstraction mergedModel H (Alignment.valueMerge δ hδ) := by
  intro hCA
  -- Equation (3) on the input `X₁ := 1 + a` forces `δ` to read the point `(a, 0)`.
  have hdef : ∀ a, (δ .ystar (pairPoint a)).isSome := by
    intro a
    have hmap := Alignment.valueMerge_interventionMap_of_defined (δ := δ) (hδ := hδ)
      (xL := shiftedInput a) (Set.toFinite _) (fun X x hx ↦ by
        cases X
        · exact hx1 x
        all_goals simp [shiftedInput, PartialSetting.single] at hx)
    obtain ⟨u, hu⟩ := (hCA _ _ hmap).exists_tau (runMerged_mem _)
    have hY := (Alignment.tau_eq_some _).1 hu .ystar
    change δ .ystar (runMerged (shiftedInput a) .ystar) = _ at hY
    rw [runMerged_shiftedInput] at hY
    simp [hY]
  -- Two of the three points get the same bit.
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun a ↦ (δ .ystar (pairPoint a)).get (hdef a)) (by simp only [Fintype.card_fin]; omega)
  have hδab : δ .ystar (pairPoint a) = δ .ystar (pairPoint b) := by
    rw [← Option.some_get (hdef a), ← Option.some_get (hdef b)]
    exact congrArg some heq
  -- Fixing `Y*` to either point is aligned and goes to the same high-level intervention.
  have hmap : ∀ c, (Alignment.valueMerge δ hδ).interventionMap (.single .ystar (pairPoint c)) =
      some fun Y ↦ ((PartialSetting.single MergedVar.ystar (pairPoint c)) Y).bind (δ Y) :=
    fun c ↦ Alignment.valueMerge_interventionMap_of_defined (Set.toFinite _) (fun X x hx ↦ by
      cases X
      case ystar => rw [PartialSetting.single_same] at hx; cases hx; exact hdef c
      all_goals simp [PartialSetting.single] at hx)
  have hsame : (fun Y ↦ ((PartialSetting.single MergedVar.ystar (pairPoint a)) Y).bind (δ Y)) =
      fun Y ↦ ((PartialSetting.single MergedVar.ystar (pairPoint b)) Y).bind (δ Y) := by
    funext Y
    cases Y <;> simp [PartialSetting.single, hδab]
  have hca := hCA _ _ (hmap a)
  have hcb := hCA _ _ (hmap b)
  rw [hsame] at hca
  -- The two low-level runs translate to the same high-level setting.
  have htau := hca.trans hcb.symm
  rw [solutions_merged, solutions_merged, Set.image_singleton, Set.image_singleton,
    Set.singleton_eq_singleton_iff] at htau
  obtain ⟨u, hu⟩ := hca.exists_tau (runMerged_mem _)
  have hza := (Alignment.tau_eq_some _).1 hu .z
  have hzb := (Alignment.tau_eq_some _).1 (htau ▸ hu) .z
  -- But their outputs differ.
  have hrun := congrArg cellZ (hz _ _ _ hza hzb)
  rw [runMerged_pairPoint, runMerged_pairPoint] at hrun
  have hval : ((a : ℕ) : ℝ) = (b : ℕ) := by linarith
  exact hab (Fin.ext (Nat.cast_injective hval))

/-- The hypotheses of `valueMerge_not_constructive` hold for the map `readOrder`, so no high-level
model abstracts `M₂` under it. -/
theorem orderMerge_not_constructive (H : CausalModel BitVal) :
    ¬ IsConstructiveAbstraction mergedModel H orderMerge :=
  valueMerge_not_constructive (by simp) readOrder readOrder_surjective (fun _ ↦ rfl)
    (fun _ _ _ hw hw' ↦ cellZ.injective
      ((Option.some_injective _ hw).trans (Option.some_injective _ hw').symm)) H

/-- The paper's value-merged model is not a constructive abstraction of `M₂` under either map. -/
theorem valueModel_not_constructive :
    ¬ IsConstructiveAbstraction mergedModel valueModel orderMerge ∧
      ¬ IsConstructiveAbstraction mergedModel valueModel paperMerge :=
  ⟨orderMerge_not_constructive valueModel,
    valueMerge_not_constructive (by simp) readPaper readPaper_surjective (fun _ ↦ rfl)
      (fun _ _ _ hw hw' ↦ cellZ.injective
        ((Option.some_injective _ hw).trans (Option.some_injective _ hw').symm)) valueModel⟩

end Examples.Example4

end CausalAbstraction
