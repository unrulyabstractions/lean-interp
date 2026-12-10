import LeanInterp.CompositionalAbstraction.Causal.Distributed

/-!
# Interventions on parallel mechanism channels (Lorenz and Tull, Example 41 and Section 5.5.2)

A hard intervention changes a model in a simple way: it overwrites the intervened variables after
every update. Example 41 states this for the parallel mechanism channel `F_M` (Equation (39)):
the channel of the intervened model is `F_M` followed by "overwrite `S` with `s`".

Section 5.5.2 combines this with model induction. A model `L` on low-level variables is
re-described through a bijection `ρ` as a model `M = ρ(L)`. A Do-intervention `Do(S' = p)` on
`M` pulls back along `ρ` to an intervention on `L`, the **distributed Do-intervention**
`Ddo(S' = p, ρ)`. Its parallel channel is `ρ⁻¹ ∘ (overwrite S' with p) ∘ ρ ∘ F_L`
(Equation (45)). The same formula, with the overwrite of an interchange intervention, gives the
**distributed interchange interventions** of Equation (46).

We define the distributed intervention directly by the formula (45), as a map on mechanisms in
the sense of Geiger et al. (an `Interventional`). The paper defines it as the model induced by
`ρ⁻¹` from the intervened model `M_{Do(S' = p)}`. The two agree on the input-output behaviour:
running `L` under the distributed intervention is running `M` under the original one and reading
the result back through `ρ⁻¹` (`distributed_solve`). This is the half of Proposition 43 that the
composite of Section 5.5.2 needs, and it needs no assumption that `ρ⁻¹` respects the
intervened model.

## Main declarations

* `OpenModel.hardIntervened`: a model after a hard intervention.
* `OpenModel.parallel_hardIntervened`, `parallel_doIntervened`: Equation (39), for
  Do-interventions. `Causal/InterchangeParallel.lean` treats interchange interventions.
* `distributedDo`: the distributed intervention `ρ⁻¹(x)` of a hard intervention `x` on `ρ(L)`.
* `distributedDo_parallel`, `distributed_parallel`: Equations (45) and (46).
* `distributedDo_mul`: pulling back along `ρ` respects composition of interventions.
* `existsUnique_solution_distributed`, `distributed_solve`: the run of `L` under `ρ⁻¹(x)` is unique,
  and it is `ρ⁻¹` of the run of `ρ(L)` under `x`.

`IsoConstructive.lean` packages `distributed_solve` as an exact transformation and composes it
with constructive abstraction.
-/

namespace CompositionalAbstraction.Causal

open CategoryTheory CausalAbstraction OpenModel

universe u

/-! ## Basic facts about fixing variables -/

namespace OpenModel

variable {V : Type u} {Val : V → Type u}

/-- Fixing two disjoint sets of variables gives the same partial setting in either order. -/
theorem fix_mul_comm {A B : Set V} (h : Disjoint A B) (a : Setting Val A) (b : Setting Val B) :
    fix A a * fix B b = fix B b * fix A a := by
  funext X
  simp only [PartialSetting.mul_apply]
  by_cases hA : X ∈ A
  · rw [fix_of_mem _ hA, fix_of_not_mem _ (Set.disjoint_left.1 h hA)]
    rfl
  · rw [fix_of_not_mem _ hA]
    cases fix B b X <;> rfl

/-- Fixing the empty set of variables fixes nothing. -/
theorem fix_eq_one_of_empty {A : Set V} (hA : A = ∅) (a : Setting Val A) : fix A a = 1 := by
  funext X
  have hX : X ∉ A := by rw [hA]; exact Set.notMem_empty X
  rw [fix_of_not_mem _ hX]
  rfl

/-! ## Equation (39): hard interventions on the parallel channel -/

variable (M : OpenModel Val)

/-- The model `M` after the hard intervention `x`, as an open model with the same inputs and
outputs. It is still recursive, because a hard intervention only removes dependencies. -/
def hardIntervened (x : PartialSetting Val) : OpenModel Val where
  model := M.model.intervene (hard x)
  inputs := M.inputs
  outputs := M.outputs
  recursive := M.recursive.hard x

/-- **Equation (39), general form.** A hard intervention `x` that leaves the inputs alone changes
the parallel mechanism channel by overwriting: `F_{M_x} = (overwrite with x) ∘ F_M`. -/
theorem parallel_hardIntervened {x : PartialSetting Val} (hx : ∀ X ∈ M.inputs, x X = none) :
    (M.hardIntervened x).parallel = x.overwrite ∘ M.parallel := by
  funext v X
  simp only [parallel, hardIntervened, Function.comp_apply, PartialSetting.overwrite,
    CausalModel.intervene_mech]
  by_cases hX : X ∈ M.inputs
  · simp only [hX, ↓reduceIte, hx X hX, Option.getD_none]
  · simp only [hX, ↓reduceIte]
    cases hxX : x X with
    | none => rw [hard_apply_of_none hxX]; rfl
    | some a => rw [hard_apply_of_some hxX]; rfl

/-- **Equation (39), Do-interventions.** `F_{M_{Do(S = s)}}` is `F_M` followed by setting `S` to
`s`, for any set `S` of non-inputs. -/
theorem parallel_doIntervened {S : Set V} (hS : S ⊆ M.inputsᶜ) (s : Setting Val S) :
    (M.hardIntervened (fix S s)).parallel = (fix S s).overwrite ∘ M.parallel :=
  M.parallel_hardIntervened fun _ hX ↦ fix_of_not_mem _ fun hXS ↦ hS hXS hX

end OpenModel

/-! ## Distributed interventions (Section 5.5.2) -/

/-- Read a split isomorphism backwards on inputs: the inputs of `ρ⁻¹ w` are `ρ_in⁻¹` of the inputs
of `w`. -/
theorem SplitIso.split_in_symm {V V' : Type u} {Val : V → Type u} {Val' : V' → Type u}
    {Vin : Set V} {Win : Set V'} {ρ : TotalSetting Val ≃ TotalSetting Val'}
    (s : SplitIso Vin Win ρ) (w : TotalSetting Val') :
    TotalSetting.toSetting Vin (ρ.symm w) = s.rhoIn.symm (TotalSetting.toSetting Win w) := by
  rw [Equiv.eq_symm_apply, ← s.split_in, Equiv.apply_symm_apply]

/-- Read a split isomorphism backwards on non-inputs. -/
theorem SplitIso.split_out_symm {V V' : Type u} {Val : V → Type u} {Val' : V' → Type u}
    {Vin : Set V} {Win : Set V'} {ρ : TotalSetting Val ≃ TotalSetting Val'}
    (s : SplitIso Vin Win ρ) (w : TotalSetting Val') :
    TotalSetting.toSetting Vinᶜ (ρ.symm w) = s.rhoOut.symm (TotalSetting.toSetting Winᶜ w) := by
  rw [Equiv.eq_symm_apply, ← s.split_out, Equiv.apply_symm_apply]

variable {VL VM : Type u} {ValL : VL → Type u} {ValM : VM → Type u}

open Classical in
/-- **The distributed intervention** `ρ⁻¹(x)` on `L` of a hard intervention `x` on the variables
of `ρ(L)` (Section 5.5.2). With `x = Do(S' = p)` it is the distributed Do-intervention
`Ddo(S' = p, ρ)`; with `x` an interchange intervention it is a distributed interchange
intervention `DInt`. It replaces the mechanism of every non-input `X` of `L` by "apply all
mechanisms in parallel, translate with `ρ`, overwrite with `x`, translate back with `ρ⁻¹`, and
read `X`", which is Equation (45). Input mechanisms are kept, so that `ρ⁻¹(1) = 1`
(`distributedDo_one`). -/
noncomputable def distributedDo (L : OpenModel ValL) (ρ : TotalSetting ValL ≃ TotalSetting ValM)
    (x : PartialSetting ValM) : Interventional ValL :=
  ⟨fun F X v ↦ if X ∈ L.inputs then F X v else
    ρ.symm (x.overwrite (ρ fun Y ↦ if Y ∈ L.inputs then v Y else F Y v)) X⟩

variable (L : OpenModel ValL) (ρ : TotalSetting ValL ≃ TotalSetting ValM)

/-- The distributed intervention of the empty intervention changes nothing. -/
theorem distributedDo_one : distributedDo L ρ 1 = 1 := by
  ext F X v
  by_cases hX : X ∈ L.inputs
  · simp [distributedDo, hX]
  · have hone : ∀ w : TotalSetting ValM, PartialSetting.overwrite 1 w = w := fun _ ↦ rfl
    simp [distributedDo, hX, hone]

variable {Win : Set VM} {s : SplitIso L.inputs Win ρ} {x : PartialSetting ValM}

open Classical in
/-- **Equations (45) and (46), for any mechanisms.** If `x` leaves the inputs of `ρ(L)` alone, the
parallel channel of the mechanisms `F` after `ρ⁻¹(x)` is `ρ⁻¹ ∘ (overwrite with x) ∘ ρ`
applied to the parallel channel of `F`. -/
theorem distributedDo_parallel (s : SplitIso L.inputs Win ρ) (hx : ∀ Y ∈ Win, x Y = none)
    (F : Mechanisms ValL) (v : TotalSetting ValL) :
    (fun X ↦ if X ∈ L.inputs then v X else (distributedDo L ρ x).apply F X v) =
      ρ.symm (x.overwrite (ρ fun Y ↦ if Y ∈ L.inputs then v Y else F Y v)) := by
  set P : TotalSetting ValL := fun Y ↦ if Y ∈ L.inputs then v Y else F Y v with hP
  funext X
  by_cases hX : X ∈ L.inputs
  · simp only [hX, ↓reduceIte]
    have hin := congrFun (s.split_in_symm (x.overwrite (ρ P))) ⟨X, hX⟩
    have hover : TotalSetting.toSetting Win (x.overwrite (ρ P)) =
        TotalSetting.toSetting Win (ρ P) := by
      funext Y
      simp [TotalSetting.toSetting, PartialSetting.overwrite, hx Y Y.property]
    have hpar : TotalSetting.toSetting L.inputs P = TotalSetting.toSetting L.inputs v := by
      funext Y
      simp [hP, TotalSetting.toSetting, Y.property]
    rw [hover, s.split_in, hpar, Equiv.symm_apply_apply] at hin
    exact hin.symm
  · simp only [hX, ↓reduceIte, distributedDo, hP]

open Classical in
/-- **Equations (45) and (46).** If `x` leaves the inputs of `ρ(L)` alone, the parallel channel of
`L` under `ρ⁻¹(x)` is `ρ⁻¹ ∘ (overwrite with x) ∘ ρ ∘ F_L`. The left side is written out, since
the intervened model need not be recursive in general. -/
theorem distributed_parallel (s : SplitIso L.inputs Win ρ) (hx : ∀ Y ∈ Win, x Y = none)
    (v : TotalSetting ValL) :
    (fun X ↦ if X ∈ L.inputs then v X else
      (L.model.intervene (distributedDo L ρ x)).mech X v) =
      ρ.symm (x.overwrite (ρ (L.parallel v))) :=
  distributedDo_parallel L ρ s hx L.model.mech v

/-- **Distributed interventions compose like the original ones.** Pulling back along `ρ` respects
composition: `ρ⁻¹(x) * ρ⁻¹(y) = ρ⁻¹(x * y)`, as long as `x` leaves the inputs of `ρ(L)` alone. So
the distributed interventions are closed under composition whenever the original ones are. -/
theorem distributedDo_mul (s : SplitIso L.inputs Win ρ) (hx : ∀ Y ∈ Win, x Y = none)
    (y : PartialSetting ValM) :
    distributedDo L ρ x * distributedDo L ρ y = distributedDo L ρ (x * y) := by
  classical
  ext F X v
  rw [Interventional.mul_apply]
  by_cases hX : X ∈ L.inputs
  · simp [distributedDo, hX]
  · have hinner := distributedDo_parallel L ρ s hx F v
    simp only [distributedDo, hX, ↓reduceIte] at hinner ⊢
    rw [hinner, Equiv.apply_symm_apply, PartialSetting.overwrite_mul]

variable [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValM X)]

omit [∀ X, Nonempty (ValL X)] in
/-- The solutions of `ρ(L)` under the hard intervention "inputs `w`, then `x`" are the settings
`u` with inputs `w` that the channel "apply `F_{ρ(L)}`, then overwrite with `x`" fixes. -/
theorem mem_solutions_induce_iff (hL : L.Respects ρ s) (hx : ∀ Y ∈ Win, x Y = none)
    (w : Setting ValM Win) (u : TotalSetting ValM) :
    u ∈ ((L.induce hL).model.intervene (hard (fix Win w * x))).solutions ↔
      TotalSetting.toSetting Win u = w ∧ x.overwrite ((L.induce hL).parallel u) = u := by
  rw [mem_solutions_hard]
  constructor
  · rintro ⟨hagree, hmech⟩
    refine ⟨funext fun Y ↦ hagree Y _ ?_, funext fun Y ↦ ?_⟩
    · rw [PartialSetting.mul_apply, hx Y Y.property, fix_of_mem _ Y.property]
      rfl
    · by_cases hY : Y ∈ Win
      · simp [PartialSetting.overwrite, hx Y hY, parallel, induce, hY]
      · have hfix : (fix Win w * x) Y = x Y := by
          rw [PartialSetting.mul_apply, fix_of_not_mem _ hY]
          cases x Y <;> rfl
        cases hxY : x Y with
        | none =>
          have hmechY := hmech Y (hfix.trans hxY)
          simp only [PartialSetting.overwrite, hxY, Option.getD_none, parallel, induce, hY,
            ↓reduceIte]
          exact hmechY.symm
        | some a =>
          simp only [PartialSetting.overwrite, hxY, Option.getD_some]
          exact (hagree Y a (hfix.trans hxY)).symm
  · rintro ⟨hin, hfixed⟩
    refine ⟨fun Y a hY ↦ ?_, fun Y hY ↦ ?_⟩
    · by_cases hYW : Y ∈ Win
      · rw [PartialSetting.mul_apply, hx Y hYW, fix_of_mem _ hYW] at hY
        cases hY
        exact congrFun hin ⟨Y, hYW⟩
      · rw [PartialSetting.mul_apply, fix_of_not_mem _ hYW] at hY
        have hxY : x Y = some a := by cases hxY : x Y <;> simp_all
        have := congrFun hfixed Y
        simp only [PartialSetting.overwrite, hxY, Option.getD_some] at this
        exact this.symm
    · have hYW : Y ∉ Win := fun hYW ↦ by
        rw [PartialSetting.mul_apply, hx Y hYW, fix_of_mem _ hYW] at hY
        cases hY
      have hxY : x Y = none := by
        rw [PartialSetting.mul_apply, fix_of_not_mem _ hYW] at hY
        cases hxY : x Y <;> simp_all
      have := congrFun hfixed Y
      simp only [PartialSetting.overwrite, hxY, Option.getD_none, parallel, induce, hYW,
        ↓reduceIte] at this
      exact this.symm

omit [∀ X, Nonempty (ValL X)] in
/-- The solutions of `L` under "`ρ⁻¹(x)`, then inputs `i`" are the settings `v` with inputs `i`
whose image `ρ v` the channel "apply `F_{ρ(L)}`, then overwrite with `x`" fixes. -/
theorem mem_solutions_distributed_iff (hL : L.Respects ρ s) (hx : ∀ Y ∈ Win, x Y = none)
    (i : Setting ValL L.inputs) (v : TotalSetting ValL) :
    v ∈ (L.model.intervene (distributedDo L ρ x * hard (fix L.inputs i))).solutions ↔
      TotalSetting.toSetting L.inputs v = i ∧
        x.overwrite ((L.induce hL).parallel (ρ v)) = ρ v := by
  have hchan : (L.induce hL).parallel (ρ v) = ρ (L.parallel v) := by
    rw [induce_parallel, inducedChannel, Equiv.symm_apply_apply]
  rw [CausalModel.intervene_mul, mem_solutions_hard, hchan]
  have hpar := distributed_parallel L ρ s hx v
  constructor
  · rintro ⟨hagree, hmech⟩
    have hin : TotalSetting.toSetting L.inputs v = i :=
      funext fun X ↦ hagree X _ (fix_of_mem _ X.property)
    refine ⟨hin, ?_⟩
    rw [← Equiv.symm_apply_eq, ← hpar]
    funext X
    by_cases hX : X ∈ L.inputs
    · simp only [hX, ↓reduceIte]
    · simp only [hX, ↓reduceIte]
      exact (hmech X (fix_of_not_mem _ hX)).symm
  · rintro ⟨hin, hfixed⟩
    rw [← Equiv.symm_apply_eq, ← hpar] at hfixed
    refine ⟨fun X a hX ↦ ?_, fun X hX ↦ ?_⟩
    · have hXin : X ∈ L.inputs := by
        by_contra hXin
        rw [fix_of_not_mem _ hXin] at hX
        cases hX
      rw [fix_of_mem _ hXin] at hX
      cases hX
      exact congrFun hin ⟨X, hXin⟩
    · have hXin : X ∉ L.inputs := fun hXin ↦ by rw [fix_of_mem _ hXin] at hX; cases hX
      have := congrFun hfixed X
      simp only [hXin, ↓reduceIte] at this
      exact this.symm

omit [∀ X, Nonempty (ValL X)] in
/-- The solutions of `L` under `ρ⁻¹(x)` with inputs `i` are the settings that `ρ` sends to the run
of `ρ(L)` under `x` with inputs `ρ_in(i)`. -/
theorem mem_solutions_distributed_iff_run (hL : L.Respects ρ s) (hx : ∀ Y ∈ Win, x Y = none)
    (i : Setting ValL L.inputs) (v : TotalSetting ValL) :
    v ∈ (L.model.intervene (distributedDo L ρ x * hard (fix L.inputs i))).solutions ↔
      ρ v = (L.induce hL).run (fix Win (s.rhoIn i) * x) := by
  set w := (L.induce hL).run (fix Win (s.rhoIn i) * x) with hw
  have hwsol := (L.induce hL).run_mem_solutions (fix Win (s.rhoIn i) * x)
  rw [mem_solutions_distributed_iff L ρ hL hx]
  constructor
  · rintro ⟨hin, hfix⟩
    refine ((L.induce hL).run_eq_of_mem ?_).symm
    refine (mem_solutions_induce_iff L ρ hL hx _ _).2 ⟨?_, hfix⟩
    rw [s.split_in, hin]
  · intro hv
    obtain ⟨hin, hfix⟩ := (mem_solutions_induce_iff L ρ hL hx _ _).1 hwsol
    rw [hw] at hv
    rw [hv]
    refine ⟨?_, hfix⟩
    rw [← hv, s.split_in] at hin
    exact s.rhoIn.injective hin

omit [∀ X, Nonempty (ValL X)] in
/-- **The intervened low-level model has exactly one solution**, namely `ρ⁻¹` of the run of
`ρ(L)` under `x` with inputs `ρ_in(i)`, as long as `x` leaves the inputs of `ρ(L)` alone. -/
theorem existsUnique_solution_distributed (hL : L.Respects ρ s) (hx : ∀ Y ∈ Win, x Y = none)
    (i : Setting ValL L.inputs) :
    ∃! v, v ∈ (L.model.intervene (distributedDo L ρ x * hard (fix L.inputs i))).solutions := by
  have hiff := mem_solutions_distributed_iff_run L ρ hL hx i
  exact ⟨_, (hiff _).2 (Equiv.apply_symm_apply ρ _),
    fun v hv ↦ by rw [← (hiff v).1 hv, Equiv.symm_apply_apply]⟩

/-- **Running a distributed intervention** (the input-output half of Proposition 43 for
Section 5.5.2). If `x` leaves the inputs of `ρ(L)` alone, then running `L` under `ρ⁻¹(x)` with
inputs `i` gives `ρ⁻¹` of the run of `ρ(L)` under `x` with inputs `ρ_in(i)`. The solution is
unique by `existsUnique_solution_distributed`. -/
theorem distributed_solve (hL : L.Respects ρ s) (hx : ∀ Y ∈ Win, x Y = none)
    (i : Setting ValL L.inputs) :
    (L.model.intervene (distributedDo L ρ x * hard (fix L.inputs i))).solve =
      ρ.symm ((L.induce hL).run (fix Win (s.rhoIn i) * x)) :=
  CausalModel.solve_eq _ (existsUnique_solution_distributed L ρ hL hx i)
    ((mem_solutions_distributed_iff_run L ρ hL hx i _).2 (Equiv.apply_symm_apply ρ _))

end CompositionalAbstraction.Causal
