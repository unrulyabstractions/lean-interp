import LeanInterp.CausalAbstraction.Examples.BubbleSortPrinted
import LeanInterp.CausalAbstraction.ConstructiveAbstraction
import LeanInterp.CausalAbstraction.Approximate

/-!
# Marginalizing the bubble sort model (Geiger et al., Section 2.7, Figure 5b)

Section 2.7 abstracts the bubble sort model in steps. The first step forgets how each pass is
implemented: it **marginalizes** (Definition 36) the carried values `Y` and the comparisons `Z`
and keeps only the list entries `X`. In the resulting model (Figure 5b), each entry of row `r + 1`
is computed directly from row `r`.

We prove that this works when the mechanism of an entry is one pass of bubble sort, in the
corrected form `Min(x_{i+1}, Max(x_1, …, x_i))`: the marginalized model `marginalModel` is a
**constructive abstraction** (Definition 33) of the corrected model of `BubbleSortModel.lean`,
for every aligned hard intervention (`marginalModel_abstracts`). The mechanism printed in the paper
cannot work: any high-level model that uses it on the input `[3, 1, 2]` fails Equation (3)
(`printed_marginal_not_abstraction`).

The later steps of Section 2.7 merge each column into one variable whose values are infinite
sequences (Figure 5c), and then replace each sequence by its limit (Figure 5d). The paper does
not give the mechanisms of these models; it says only that the merged model is cyclic and that the
final model maps unsorted inputs to sorted outputs. We prove the content of the last claim on the
corrected model: every column of a run is eventually constant, with the sorted entry as its limit
(`solve_input_row_sorted`).

## Main declarations

* `forgotten`, `EVar`: the marginalized variables `Y` and `Z`, and the kept entries.
* `marginalModel`: the model of Figure 5b with the corrected mechanism.
* `marginalization_interventionMap`: the aligned interventions of a marginalization.
* `marginalModel_abstracts`: Figure 5b is a constructive abstraction of Figure 5a.
* `printed_marginal_not_abstraction`: the printed mechanism of Figure 5b is not.
-/

namespace CausalAbstraction.Examples.BubbleSort

open BVar

/-! ## Aligned interventions of a marginalization -/

section Marginalization

variable {V : Type*} {Val : V → Type*} [∀ X, Nonempty (Val X)] {S : Set V}

variable (S) in
/-- The part of a low-level partial setting on the kept variables. -/
def keptPart (xL : PartialSetting Val) : PartialSetting (fun X : {X // X ∉ S} ↦ Val X.val) :=
  fun X ↦ xL X.val

/-- A low-level variable lies in the cell of a kept variable `X` exactly when it is `X`. -/
theorem marginalization_cell_eq_some {XL : V} {XH : {X // X ∉ S}} :
    (Alignment.marginalization (Val := Val) S).cell XL = some XH ↔ XL = XH.val := by
  classical
  by_cases h : XL ∈ S
  · simp only [Alignment.marginalization, h, dite_true, reduceCtorEq, false_iff]
    exact fun e ↦ XH.property (e ▸ h)
  · simp only [Alignment.marginalization, h, dite_false, Option.some.injEq]
    exact ⟨fun e ↦ e ▸ rfl, fun e ↦ Subtype.ext e⟩

/-- A low-level variable is forgotten exactly when it lies in `S`. -/
theorem marginalization_cell_eq_none {XL : V} :
    (Alignment.marginalization (Val := Val) S).cell XL = none ↔ XL ∈ S := by
  classical
  by_cases h : XL ∈ S <;> simp [Alignment.marginalization, h]

/-- A low-level intervention fixes the cell of a kept variable exactly when it fixes that
variable. -/
theorem marginalization_fixesCell {xL : PartialSetting Val} {XH : {X // X ∉ S}} :
    (Alignment.marginalization (Val := Val) S).FixesCell xL XH ↔ xL XH.val ≠ none :=
  ⟨fun h ↦ h XH.val (marginalization_cell_eq_some.2 rfl),
    fun h _ hXL ↦ marginalization_cell_eq_some.1 hXL ▸ h⟩

/-- **The aligned interventions of a marginalization.** A finite low-level intervention that
leaves the forgotten variables alone is aligned, and it stands for the same intervention on the
kept variables. -/
theorem marginalization_interventionMap {xL : PartialSetting Val} (hfin : xL.support.Finite)
    (hS : ∀ X ∈ S, xL X = none) :
    (Alignment.marginalization (Val := Val) S).interventionMap xL = some (keptPart S xL) := by
  have hal : (Alignment.marginalization (Val := Val) S).IsAligned xL := by
    refine ⟨hfin, fun XL h ↦ hS XL (marginalization_cell_eq_none.1 h), fun XH ↦ ⟨?_, ?_⟩⟩
    · by_cases h : xL XH.val = none
      · exact Or.inr fun _ hXL ↦ marginalization_cell_eq_some.1 hXL ▸ h
      · exact Or.inl (marginalization_fixesCell.2 h)
    · intro _
      rfl
  rw [Alignment.interventionMap, ite_eq_left hal]
  congr 1
  funext XH
  by_cases h : xL XH.val = none
  · rw [ite_eq_right (fun hf ↦ marginalization_fixesCell.1 hf h)]
    exact h.symm
  · rw [ite_eq_left (marginalization_fixesCell.2 h)]
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 h
    change some ((xL XH.val).getD _) = xL XH.val
    rw [ha]
    rfl

/-- Every aligned intervention of a marginalization leaves the forgotten variables alone and
stands for the same intervention on the kept variables. -/
theorem marginalization_interventionMap_eq {xL : PartialSetting Val}
    {xH : PartialSetting (fun X : {X // X ∉ S} ↦ Val X.val)}
    (h : (Alignment.marginalization (Val := Val) S).interventionMap xL = some xH) :
    (∀ X ∈ S, xL X = none) ∧ xH = keptPart S xL := by
  have hal : (Alignment.marginalization (Val := Val) S).IsAligned xL := by
    by_contra hn
    simp [Alignment.interventionMap, hn] at h
  have hS : ∀ X ∈ S, xL X = none := fun X hX ↦ hal.2.1 X (marginalization_cell_eq_none.2 hX)
  rw [marginalization_interventionMap hal.1 hS] at h
  exact ⟨hS, (Option.some_injective _ h).symm⟩

/-- The map `τ` of a marginalization restricts a total setting to the kept variables. -/
theorem marginalization_tau (v : TotalSetting Val) :
    (Alignment.marginalization (Val := Val) S).tau v = some fun X : {X // X ∉ S} ↦ v X.val :=
  (Alignment.tau_eq_some _).2 fun _ ↦ rfl

end Marginalization

/-! ## The marginalized model -/

/-- The marginalized variables: every carried value `Y` and every comparison `Z`. -/
def forgotten : Set BVar := {X | ∀ r c, X ≠ x r c}

/-- The kept variables: the list entries `x r c`. -/
abbrev EVar := {X : BVar // X ∉ forgotten}

/-- The kept variable for the list entry at row `r` and column `c`. -/
def entry (r c : ℕ) : EVar := ⟨x r c, fun h ↦ h r c rfl⟩

/-- Row `r` of a high-level setting. -/
def highRow (v : TotalSetting (fun X : EVar ↦ BVal X.val)) (r : ℕ) : ℕ → Option ℕ :=
  fun c ↦ v (entry r c)

/-- **The marginalized model of Figure 5b**, with the corrected mechanism. Inputs are `⊥` by
default, and each later entry is one pass of bubble sort over the row before. -/
def marginalModel : CausalModel (fun X : EVar ↦ BVal X.val) :=
  ⟨fun
    | ⟨x 0 _, _⟩ => fun _ ↦ none
    | ⟨x (r + 1) c, _⟩ => fun v ↦ passSeq (highRow v r) c
    | ⟨y _ _, h⟩ => absurd (fun _ _ e ↦ BVar.noConfusion e) h
    | ⟨z _ _, h⟩ => absurd (fun _ _ e ↦ BVar.noConfusion e) h⟩

/-- The carried values up to column `c` read only the entries up to column `c`. -/
theorem carrySeq_congr {s t : ℕ → Option ℕ} {c : ℕ} (h : ∀ k ≤ c, s k = t k) :
    carrySeq s c = carrySeq t c := by
  induction c with
  | zero => exact h 0 le_rfl
  | succ c ih =>
    simp only [carrySeq]
    rw [ih fun k hk ↦ h k (by omega), h (c + 1) le_rfl]

/-- Column `c` of a pass reads only the entries up to column `c + 1`. -/
theorem passSeq_congr {s t : ℕ → Option ℕ} {c : ℕ} (h : ∀ k ≤ c + 1, s k = t k) :
    passSeq s c = passSeq t c := by
  simp only [passSeq]
  rw [carrySeq_congr fun k hk ↦ h k (by omega), h (c + 1) le_rfl]

/-- The rank of a kept entry: `2 r + c` for row `r` and column `c`. -/
def entryRank (X : EVar) : ℕ :=
  match X.val with
  | x r c => 2 * r + c
  | _ => 0

/-- **The marginalized model is recursive**, so every hard intervention gives it exactly one
solution. -/
theorem marginalModel_isRecursive : marginalModel.IsRecursive := by
  refine ⟨fun A B ↦ entryRank A < entryRank B, (measure entryRank).wf, ?_⟩
  rintro ⟨X, hX⟩ v w h
  cases X with
  | x r c =>
    cases r with
    | zero => rfl
    | succ r =>
      exact passSeq_congr fun k hk ↦ h (entry r k) (by simp only [entryRank, entry]; omega)
  | y r c => exact absurd (fun _ _ e ↦ BVar.noConfusion e) hX
  | z r c => exact absurd (fun _ _ e ↦ BVar.noConfusion e) hX

/-! ## Figure 5b abstracts Figure 5a -/

/-- The restriction of a low-level solution to the list entries solves the marginalized model
under the same intervention. -/
theorem restrict_mem_marginal {xL : PartialSetting BVal} (hS : ∀ X ∈ forgotten, xL X = none)
    {v : TotalSetting BVal} (hv : v ∈ (model.intervene (hard xL)).solutions) :
    (fun X : EVar ↦ v X.val) ∈
      (marginalModel.intervene (hard (keptPart forgotten xL))).solutions := by
  have hsol := (mem_solutions_hard model xL v).1 hv
  have honly : FixesOnlyEntries xL := fun r c ↦
    ⟨hS _ fun _ _ e ↦ BVar.noConfusion e, hS _ fun _ _ e ↦ BVar.noConfusion e⟩
  rw [mem_solutions_hard]
  refine ⟨fun X a hX ↦ hsol.1 X.val a hX, ?_⟩
  rintro ⟨X, hX⟩ hfree
  cases X with
  | x r c =>
    cases r with
    | zero => exact hsol.2 _ hfree
    | succ r => exact row_of_solution honly hv r c hfree
  | y r c => exact absurd (fun _ _ e ↦ BVar.noConfusion e) hX
  | z r c => exact absurd (fun _ _ e ↦ BVar.noConfusion e) hX

/-- **Figure 5b is a constructive abstraction of Figure 5a** (Definition 33, Equation 3), with the
corrected mechanisms on both sides. For every aligned hard intervention, the low-level solution,
restricted to the list entries, is the solution of the marginalized model. -/
theorem marginalModel_abstracts :
    IsConstructiveAbstraction model marginalModel (Alignment.marginalization forgotten) := by
  intro xL xH h
  obtain ⟨hS, rfl⟩ := marginalization_interventionMap_eq h
  rw [solutionsCorrespond_iff_of_unique (model_existsUnique_solution xL)
    ((marginalModel_isRecursive.hard _).existsUnique_solution), marginalization_tau,
    Option.some.injEq]
  have hv := CausalModel.solve_mem _ (model_existsUnique_solution xL).exists
  exact (CausalModel.solve_eq _ ((marginalModel_isRecursive.hard _).existsUnique_solution)
    (restrict_mem_marginal hS hv)).symm

/-! ## The printed mechanism of Figure 5b -/

/-- **The printed mechanism of Figure 5b is not a constructive abstraction.** Take any high-level
model on the list entries whose mechanism for the second entry of row `2` is the printed one,
`Min(x_3, Max(x_2, Min(x_1, x_2)))`, whenever the inputs are defined. Then Equation (3) fails for
the input `[3, 1, 2]`: the low-level run puts `2` there and the printed mechanism computes `1`. -/
theorem printed_marginal_not_abstraction (H : CausalModel (fun X : EVar ↦ BVal X.val))
    (hH : ∀ v a b c, v (entry 0 0) = some a → v (entry 0 1) = some b →
      v (entry 0 2) = some c → H.mech (entry 1 1) v = some (min c (max b (min a b)))) :
    ¬ IsConstructiveAbstraction model H (Alignment.marginalization forgotten) := by
  intro habs
  set xL := inputIntervention [3, 1, 2]
  have hfin : xL.support.Finite := by
    apply (Set.toFinite ({x 0 0, x 0 1, x 0 2} : Set BVar)).subset
    intro X hX
    rw [PartialSetting.mem_support] at hX
    rcases X with ⟨_ | r, c⟩ | ⟨r, c⟩ | ⟨r, c⟩
    · rcases c with _ | _ | _ | c
      · simp
      · simp
      · simp
      · exact absurd (by simp [xL, inputIntervention]) hX
    all_goals exact absurd rfl hX
  have hS : ∀ X ∈ forgotten, xL X = none := by
    rintro (⟨r, c⟩ | ⟨r, c⟩ | ⟨r, c⟩) hX
    · exact absurd rfl (hX r c)
    all_goals rfl
  have hcorr := habs xL _ (marginalization_interventionMap hfin hS)
  have hτ : (Alignment.marginalization forgotten).tau (run [3, 1, 2]) ∈
      some '' (H.intervene (hard (keptPart forgotten xL))).solutions :=
    hcorr ▸ Set.mem_image_of_mem _ (run_mem [3, 1, 2])
  rw [marginalization_tau] at hτ
  obtain ⟨vH, hvH, hsome⟩ := hτ
  obtain rfl : vH = fun X : EVar ↦ run [3, 1, 2] X.val := Option.some_injective _ hsome
  have hrun : ∀ c, run [3, 1, 2] (x 0 c) = ([3, 1, 2] : List ℕ)[c]? := solve_input_row _ 0
  have h11 := (mem_solutions_hard H _ _).1 hvH |>.2 (entry 1 1) rfl
  rw [hH _ 3 1 2 (hrun 0) (hrun 1) (hrun 2)] at h11
  have hlow : run [3, 1, 2] (x 1 1) = some 2 := printedMarginalRow_wrong.2.2
  exact absurd (hlow.symm.trans h11) (by decide)

/-- **The printed mechanism, made total.** A high-level model that uses the printed recursion of
Figure 5b on every row, reading blanks as `0`. It meets the hypothesis of
`printed_marginal_not_abstraction`, so that theorem is not vacuous. -/
def printedMarginalModel : CausalModel (fun X : EVar ↦ BVal X.val) :=
  ⟨fun
    | ⟨x 0 _, _⟩ => fun _ ↦ none
    | ⟨x (r + 1) c, _⟩ => fun v ↦ some (printedMarginalRow (fun k ↦ (highRow v r k).getD 0) c)
    | ⟨y _ _, h⟩ => absurd (fun _ _ e ↦ BVar.noConfusion e) h
    | ⟨z _ _, h⟩ => absurd (fun _ _ e ↦ BVar.noConfusion e) h⟩

/-- The total printed model is not a constructive abstraction of the bubble sort model. -/
theorem printedMarginalModel_not_abstraction :
    ¬ IsConstructiveAbstraction model printedMarginalModel
      (Alignment.marginalization forgotten) := by
  refine printed_marginal_not_abstraction _ fun v a b c ha hb hc ↦ ?_
  change some (printedMarginalRow (fun k ↦ (v (entry 0 k)).getD 0) 1) = _
  simp only [printedMarginalRow, ha, hb, hc, Option.getD_some]

end CausalAbstraction.Examples.BubbleSort
