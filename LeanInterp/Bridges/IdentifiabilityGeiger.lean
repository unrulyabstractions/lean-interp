import LeanInterp.CausalAbstraction
import LeanInterp.Identifiability.Interchange

/-!
# Bridge: Méloux et al.'s IIA and Geiger et al.'s constructive abstraction

Méloux, Maniu, Portet and Peyrard (Section 2.3 and Appendix A) test a candidate algorithm with
**interchange intervention accuracy** (IIA, Definition 6). They run the algorithm and the network
on a base input, patch one high-level variable `k` and its group of neurons with their values on
a source input, and count the (base, source) pairs whose outputs agree. Geiger et al. (Definition
33) ask for more: a **constructive abstraction** makes the diagram of Definition 25 commute for
every aligned hard intervention, with any values, on any set of cells.

**The dictionary.** A Geiger causal model `M` with an input intervention `inp x` for each input
`x` is a Méloux system (`toSystem`): it runs on `x` under forced values `o` by solving `M` under
the hard intervention `inp x * o`. A Geiger alignment gives each high-level variable `k` its group
of neurons: Méloux's group is Geiger's cell of `k` (`cellOf`). The network's output is read
through Geiger's partial cell map of the output. We use the general `Identifiability.iia` with
this read-out. It is the IIA of Definition 6 with values in `Option`, since a Geiger cell map may
be undefined.

## Main declarations

* `toSystem`, `asPartial`, `cellOf`: the dictionary.
* `interventionMap_patch`: patching the cell of `k` on top of an aligned input intervention is an
  aligned intervention, and it stands for patching `k` on top of the high-level input.
* `iia_eq_one_of_constructive`: a constructive abstraction has Méloux IIA `1` for every variable,
  when both models have unique solutions under hard interventions, the inputs are aligned and
  each cell is finite.
* `Toy.iia_one_not_constructive`: the converse fails. In a three-neuron network the hidden neuron
  holds one of three codes, and inputs only ever produce two of them. An alignment that reads the
  third code the wrong way has IIA `1` for every variable. It is still not a constructive
  abstraction. No interchange intervention ever drives the hidden neuron to the third code.
* `Toy.iia_eq_one`: in that network IIA is `1` for every reading `r` of the hidden codes. IIA never
  reads `r`, as `Identifiability.iiaOf_eq_of_group_eq` says in general.
* `Toy.isConstructive_iff`: the abstraction is constructive exactly when `r` reads the third code
  as `false`. `Toy.goodRead_hypotheses` checks every hypothesis of the first result on that
  reading.
-/

namespace Bridges.IdentifiabilityGeiger

open CausalAbstraction Identifiability

section General

variable {V : Type*} {Val : V → Type*}

/-- Méloux's forced values, seen as a Geiger partial setting. The two are the same functions. -/
def asPartial (o : ∀ v, Option (Val v)) : PartialSetting Val := o

/-- A forced value reads the same as a partial setting. -/
@[simp] theorem asPartial_apply (o : ∀ v, Option (Val v)) (X : V) : asPartial o X = o X := rfl

variable [∀ X, Nonempty (Val X)]

/-- **A Geiger model as a Méloux system.** On the input `x` under the forced values `o`, solve `M`
under the hard intervention `inp x * o`. Forced values win over the input intervention. -/
noncomputable def toSystem {In : Type*} (M : CausalModel Val) (inp : In → PartialSetting Val) :
    System In V Val where
  run x o := (M.intervene (hard (inp x * asPartial o))).solve

/-- The run of the system is the solution under the input intervention and the forced values. -/
theorem toSystem_run {In : Type*} (M : CausalModel Val) (inp : In → PartialSetting Val) (x : In)
    (o : ∀ v, Option (Val v)) :
    (toSystem M inp).run x o = (M.intervene (hard (inp x * asPartial o))).solve := rfl

/-- With nothing forced, the system reads the solution under the input intervention. -/
theorem toSystem_read {In : Type*} (M : CausalModel Val) (inp : In → PartialSetting Val)
    (x : In) : (toSystem M inp).read x = (M.intervene (hard (inp x))).solve := by
  have h : inp x * asPartial (fun _ ↦ none) = inp x :=
    PartialSetting.ext fun X ↦ by simp [PartialSetting.mul_apply]
  simp only [System.read, toSystem, h]

end General

variable {VL : Type*} {ValL : VL → Type*} {VH : Type*} {ValH : VH → Type*}
  [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)]

/-- The **group** of the high-level variable `k` in Méloux's sense: the neurons in Geiger's cell
of `k`. -/
def cellOf (Al : Alignment ValL ValH) (k : VH) : Set VL := {XL | Al.cell XL = some k}

/-- **Patching a cell is an aligned intervention.** Let `H` be a constructive abstraction of `L`,
with unique solutions under every hard intervention, and let the cell of `k` be finite. Take an
aligned input intervention `inL b` that stands for `inH b`. Patch the cell of `k` with its values
on the source `s`. The result stands for `inH b` with `k` patched to its value on `s`. -/
theorem interventionMap_patch {In : Type*} {L : CausalModel ValL} {H : CausalModel ValH}
    {Al : Alignment ValL ValH} (habs : IsConstructiveAbstraction L H Al)
    (huL : ∀ i : PartialSetting ValL, ∃! v, v ∈ (L.intervene (hard i)).solutions)
    (huH : ∀ i : PartialSetting ValH, ∃! v, v ∈ (H.intervene (hard i)).solutions)
    {inL : In → PartialSetting ValL} {inH : In → PartialSetting ValH}
    (hin : ∀ x, Al.interventionMap (inL x) = some (inH x)) {k : VH} (hfin : (cellOf Al k).Finite)
    (b s : In) :
    Al.interventionMap (inL b * asPartial ((toSystem L inL).patch s (cellOf Al k))) =
      some (inH b * asPartial ((toSystem H inH).patch s {k})) := by
  classical
  set solL := (L.intervene (hard (inL s))).solve
  set solH := (H.intervene (hard (inH s))).solve
  -- the source run reads through every cell map
  have hsrc : ∀ XH, Al.map XH solL = some (solH XH) := by
    have h := (habs _ _ (hin s)).tau_solve (huL _) (huH _)
    exact Alignment.tau_eq_some _ |>.1 h
  -- what the aligned base intervention stands for
  have hb := hin b
  unfold Alignment.interventionMap at hb
  split_ifs at hb with hal
  have hbH : ∀ XH, inH b XH = if Al.FixesCell (inL b) XH then
      Al.map XH ((inL b).overwrite fun _ ↦ Classical.arbitrary _) else none :=
    fun XH ↦ (congrFun (Option.some.inj hb) XH).symm
  set xL := inL b * asPartial ((toSystem L inL).patch s (cellOf Al k))
  have hon : ∀ XL, Al.cell XL = some k → xL XL = some (solL XL) := by
    intro XL h
    simp [xL, PartialSetting.mul_apply, System.patch, cellOf, h, toSystem_read, solL]
  have hoff : ∀ XL, Al.cell XL ≠ some k → xL XL = inL b XL := by
    intro XL h
    simp [xL, PartialSetting.mul_apply, System.patch, cellOf, h]
  -- in particular on the cell of any other variable
  have hoff' : ∀ XH XL, XH ≠ k → Al.cell XL = some XH → xL XL = inL b XL :=
    fun XH XL hXH h ↦ hoff XL (by rw [h]; exact fun e ↦ hXH (Option.some.inj e))
  -- on a cell other than `k`, the patched intervention is the base intervention
  have hfix : ∀ XH, XH ≠ k → (Al.FixesCell xL XH ↔ Al.FixesCell (inL b) XH) := by
    intro XH hXH
    refine forall_congr' fun XL ↦ imp_congr_right fun h ↦ ?_
    rw [hoff' XH XL hXH h]
  have havoid : ∀ XH, XH ≠ k → (Al.AvoidsCell xL XH ↔ Al.AvoidsCell (inL b) XH) := by
    intro XH hXH
    refine forall_congr' fun XL ↦ imp_congr_right fun h ↦ ?_
    rw [hoff' XH XL hXH h]
  have hmapOff : ∀ XH, XH ≠ k → Al.map XH (xL.overwrite fun _ ↦ Classical.arbitrary _) =
      Al.map XH ((inL b).overwrite fun _ ↦ Classical.arbitrary _) := by
    intro XH hXH
    refine Al.map_local XH _ _ fun XL h ↦ ?_
    simp only [PartialSetting.overwrite]
    rw [hoff' XH XL hXH h]
  have hmapOn : Al.map k (xL.overwrite fun _ ↦ Classical.arbitrary _) = some (solH k) := by
    rw [← hsrc k]
    refine Al.map_local k _ _ fun XL h ↦ ?_
    simp [PartialSetting.overwrite, hon XL h]
  -- the patched intervention is aligned
  have hfixk : Al.FixesCell xL k := fun XL h ↦ by simp [hon XL h]
  have hal' : Al.IsAligned xL := by
    refine ⟨?_, fun XL h ↦ ?_, fun XH ↦ ?_⟩
    · refine (hal.1.union hfin).subset fun XL hXL ↦ ?_
      by_cases h : Al.cell XL = some k
      · exact Or.inr h
      · left
        rw [PartialSetting.mem_support] at hXL ⊢
        rwa [← hoff XL h]
    · rw [hoff XL (by simp [h])]
      exact hal.2.1 XL h
    · by_cases hXH : XH = k
      · subst hXH
        exact ⟨Or.inl hfixk, fun _ ↦ by simp [hmapOn]⟩
      · rw [hfix XH hXH, havoid XH hXH, hmapOff XH hXH]
        exact (hal.2.2 XH)
  unfold Alignment.interventionMap
  rw [ite_eq_left hal']
  congr 1
  funext XH
  rw [PartialSetting.mul_apply]
  by_cases hXH : XH = k
  · subst hXH
    simp [hfixk, hmapOn, System.patch, toSystem_read, solH]
  · rw [if_congr (hfix XH hXH) (hmapOff XH hXH) rfl, ← hbH XH]
    simp [System.patch, hXH]

/-- **A constructive abstraction has Méloux IIA `1`.** Let `H` be a constructive abstraction of
`L` under the alignment `Al` (Geiger Definition 33), with unique solutions under every hard
intervention. Let the input intervention `inL x` of the network stand for the input intervention
`inH x` of the algorithm. Then for every variable `k` with a finite cell and every output `out`,
Méloux IIA (Definition 6) is `1`: the group of `k` is its cell, and the network's output is read
through the cell map of `out`. -/
theorem iia_eq_one_of_constructive {In : Type*} [Fintype In] [Nonempty In]
    {L : CausalModel ValL} {H : CausalModel ValH} {Al : Alignment ValL ValH}
    (habs : IsConstructiveAbstraction L H Al)
    (huL : ∀ i : PartialSetting ValL, ∃! v, v ∈ (L.intervene (hard i)).solutions)
    (huH : ∀ i : PartialSetting ValH, ∃! v, v ∈ (H.intervene (hard i)).solutions)
    (inL : In → PartialSetting ValL) (inH : In → PartialSetting ValH)
    (hin : ∀ x, Al.interventionMap (inL x) = some (inH x)) (k out : VH)
    (hfin : (cellOf Al k).Finite) :
    iia (toSystem L inL) (toSystem H inH) id (cellOf Al k) k (fun a ↦ some (a out))
      (Al.map out) = 1 := by
  rw [iia_eq_one_iff]
  intro b s
  have hτ := (habs _ _ (interventionMap_patch habs huL huH hin hfin b s)).tau_solve
    (huL _) (huH _)
  rw [Alignment.tau_eq_some] at hτ
  exact (hτ out).symm

/-! ## The converse fails: a network with a hidden value that no input reaches -/

namespace Toy

/-- The neurons of the network: an input `x`, a hidden neuron `m`, an output `y`. -/
inductive LV
  | x | m | y
  deriving DecidableEq, Fintype

/-- The input and the output hold bits. The hidden neuron holds one of three codes. -/
abbrev LVal : LV → Type
  | .x => Bool
  | .m => Fin 3
  | .y => Bool

/-- Every neuron has a value. -/
instance (X : LV) : Nonempty (LVal X) := by cases X <;> exact inferInstance

/-- The variables of the algorithm: an input `x`, an intermediate `p`, an output `y`. -/
inductive HV
  | x | p | y
  deriving DecidableEq, Fintype

/-- Every variable of the algorithm holds a bit. -/
abbrev HVal : HV → Type := fun _ ↦ Bool

/-- **The network.** The hidden neuron codes the input as `1` or `0`, and the output tests whether
the code is `1`. The code `2` is never produced by an input. -/
def network : CausalModel LVal :=
  ⟨fun
    | .x => fun _ ↦ false
    | .m => fun v ↦ if v .x = true then 1 else 0
    | .y => fun v ↦ decide (v .m = 1)⟩

/-- **The algorithm.** The intermediate variable copies the input, and the output copies it. -/
def algorithm : CausalModel HVal :=
  ⟨fun
    | .x => fun _ ↦ false
    | .p => fun v ↦ v .x
    | .y => fun v ↦ v .p⟩

/-- The run of the network under the hard intervention `i`. -/
def runNetwork (i : PartialSetting LVal) : TotalSetting LVal :=
  let a := (i .x).getD false
  let c := (i .m).getD (if a = true then 1 else 0)
  let e := (i .y).getD (decide (c = 1))
  fun
    | .x => a | .m => c | .y => e

/-- The run of the algorithm under the hard intervention `i`. -/
def runAlgorithm (i : PartialSetting HVal) : TotalSetting HVal :=
  let a := (i .x).getD false
  let c := (i .p).getD a
  let e := (i .y).getD c
  fun
    | .x => a | .p => c | .y => e

/-- The layer of each neuron. -/
def LV.layer : LV → ℕ
  | .x => 0 | .m => 1 | .y => 2

/-- The layer of each variable of the algorithm. -/
def HV.layer : HV → ℕ
  | .x => 0 | .p => 1 | .y => 2

/-- The network is recursive: each mechanism reads only a lower layer. -/
theorem network_isRecursive : network.IsRecursive := by
  refine ⟨fun A B ↦ A.layer < B.layer, (measure LV.layer).wf, ?_⟩
  intro X v w h
  cases X <;> simp only [network]
  · rw [h .x (by decide)]
  · rw [h .m (by decide)]

/-- The algorithm is recursive: each mechanism reads only a lower layer. -/
theorem algorithm_isRecursive : algorithm.IsRecursive := by
  refine ⟨fun A B ↦ A.layer < B.layer, (measure HV.layer).wf, ?_⟩
  intro X v w h
  cases X <;> simp only [algorithm]
  · rw [h .x (by decide)]
  · rw [h .p (by decide)]

/-- The layer-by-layer run solves the network under any hard intervention. -/
theorem solve_network (i : PartialSetting LVal) :
    (network.intervene (hard i)).solve = runNetwork i := by
  refine CausalModel.solve_eq _ (CausalModel.existsUnique_solution _
    (network_isRecursive.hard i)) ?_
  rw [mem_solutions_hard]
  refine ⟨fun X x hX ↦ ?_, fun X hX ↦ ?_⟩ <;> cases X <;> simp [runNetwork, hX, network]

/-- The layer-by-layer run solves the algorithm under any hard intervention. -/
theorem solve_algorithm (i : PartialSetting HVal) :
    (algorithm.intervene (hard i)).solve = runAlgorithm i := by
  refine CausalModel.solve_eq _ (CausalModel.existsUnique_solution _
    (algorithm_isRecursive.hard i)) ?_
  rw [mem_solutions_hard]
  refine ⟨fun X x hX ↦ ?_, fun X hX ↦ ?_⟩ <;> cases X <;> simp [runAlgorithm, hX, algorithm]

/-- The neuron of each variable of the algorithm. -/
def rep : HV → LV
  | .x => .x | .p => .m | .y => .y

/-- The cell of each neuron. No neuron is forgotten. -/
def cellOfNeuron : LV → Option HV
  | .x => some .x | .m => some .p | .y => some .y

/-- A neuron is in the cell of `XH` exactly when it is the neuron of `XH`. -/
theorem cellOfNeuron_eq_some_iff (XL : LV) (XH : HV) : cellOfNeuron XL = some XH ↔ XL = rep XH :=
  by cases XL <;> cases XH <;> decide

/-- **The alignment, with a reading `r` of the hidden codes.** The input and the output are read
as they are, and the intermediate variable `p` reads the hidden neuron through `r`. -/
def alignment (r : Fin 3 → Bool) (hr : Function.Surjective r) : Alignment LVal HVal where
  cell := cellOfNeuron
  cell_nonempty XH := ⟨rep XH, by cases XH <;> rfl⟩
  map
    | .x => fun v ↦ some (v .x)
    | .p => fun v ↦ some (r (v .m))
    | .y => fun v ↦ some (v .y)
  map_local XH v w h := by
    cases XH
    · simp only [h .x rfl]
    · simp only [h .m rfl]
    · simp only [h .y rfl]
  map_surjective XH b := by
    cases XH
    · exact ⟨fun | .x => b | .m => 0 | .y => false, rfl⟩
    · obtain ⟨c, hc⟩ := hr b
      exact ⟨fun | .x => false | .m => c | .y => false, by simp [hc]⟩
    · exact ⟨fun | .x => false | .m => 0 | .y => b, rfl⟩

/-- The high-level intervention that a network intervention stands for. -/
def lift (r : Fin 3 → Bool) (i : PartialSetting LVal) : PartialSetting HVal :=
  fun
    | .x => i .x
    | .p => (i .m).map r
    | .y => i .y

/-- **Every network intervention is aligned**, and it stands for its lift. -/
theorem interventionMap_eq (r : Fin 3 → Bool) (hr : Function.Surjective r)
    (i : PartialSetting LVal) : (alignment r hr).interventionMap i = some (lift r i) := by
  classical
  have hfix : ∀ XH, (alignment r hr).FixesCell i XH ↔ i (rep XH) ≠ none := by
    intro XH
    refine ⟨fun h ↦ h _ ((cellOfNeuron_eq_some_iff _ _).2 rfl), fun h XL hXL ↦ ?_⟩
    rw [show (alignment r hr).cell = cellOfNeuron from rfl, cellOfNeuron_eq_some_iff] at hXL
    exact hXL ▸ h
  have havoid : ∀ XH, (alignment r hr).AvoidsCell i XH ↔ i (rep XH) = none := by
    intro XH
    refine ⟨fun h ↦ h _ ((cellOfNeuron_eq_some_iff _ _).2 rfl), fun h XL hXL ↦ ?_⟩
    rw [show (alignment r hr).cell = cellOfNeuron from rfl, cellOfNeuron_eq_some_iff] at hXL
    exact hXL ▸ h
  have hal : (alignment r hr).IsAligned i := by
    refine ⟨Set.toFinite _, fun XL h ↦ ?_, fun XH ↦ ⟨?_, fun _ ↦ ?_⟩⟩
    · cases XL <;> simp [alignment, cellOfNeuron] at h
    · rw [hfix, havoid]
      exact (em (i (rep XH) = none)).symm
    · cases XH <;> simp [alignment]
  unfold Alignment.interventionMap
  rw [ite_eq_left hal]
  congr 1
  funext XH
  by_cases hn : i (rep XH) = none
  · rw [ite_eq_right fun h ↦ (hfix XH).1 h hn]
    cases XH <;> simp_all [lift, rep]
  · rw [ite_eq_left ((hfix XH).2 hn)]
    cases XH <;> simp only [rep] at hn <;>
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hn <;>
      simp [lift, alignment, PartialSetting.overwrite, hc]

/-- **The constructive abstraction holds exactly when `r` reads the unreached code `2` as
`false`**, given that it reads the codes `0` and `1` as the input they come from. -/
theorem isConstructive_iff (r : Fin 3 → Bool) (hr : Function.Surjective r) (h0 : r 0 = false)
    (h1 : r 1 = true) :
    IsConstructiveAbstraction network algorithm (alignment r hr) ↔ r 2 = false := by
  constructor
  · intro habs
    have h := (habs _ _ (interventionMap_eq r hr (.single .m 2))).tau_solve
      (CausalModel.existsUnique_solution _ (network_isRecursive.hard _))
      (CausalModel.existsUnique_solution _ (algorithm_isRecursive.hard _))
    rw [solve_network, solve_algorithm, Alignment.tau_eq_some] at h
    simpa [alignment, runNetwork, runAlgorithm, lift, PartialSetting.single] using (h .y).symm
  · intro h2 xL xH hmap
    rw [interventionMap_eq] at hmap
    cases hmap
    rw [solutionsCorrespond_iff_of_unique
      (CausalModel.existsUnique_solution _ (network_isRecursive.hard xL))
      (CausalModel.existsUnique_solution _ (algorithm_isRecursive.hard _)),
      solve_network, solve_algorithm, Alignment.tau_eq_some]
    have hcode : ∀ c : Fin 3, r c = decide (c = 1) := by
      intro c
      fin_cases c <;> simp [h0, h1, h2]
    intro XH
    cases XH
    · simp [alignment, runNetwork, runAlgorithm, lift]
    · -- split on the hidden code and on the input bit, both fixed or not
      cases hm : xL .m <;> rcases hx : xL .x with _ | (_ | _) <;>
        simp [alignment, runNetwork, runAlgorithm, lift, hm, hx, h0, h1]
    · cases hm : xL .m <;> cases hx : xL .x <;>
        simp [alignment, runNetwork, runAlgorithm, lift, hm, hx, hcode]

/-- The input intervention of the network: fix the input bit. -/
def inputL (b : Bool) : PartialSetting LVal := .single .x b

/-- The input intervention of the algorithm: fix the input bit. -/
def inputH (b : Bool) : PartialSetting HVal := .single .x b

/-- **Méloux IIA is `1` for every variable, whatever the reading `r` is.** IIA patches the hidden
neuron with values that inputs produce, and reads only the output. It never reads `r`. -/
theorem iia_eq_one (r : Fin 3 → Bool) (hr : Function.Surjective r) (k : HV) :
    iia (toSystem network inputL) (toSystem algorithm inputH) id (cellOf (alignment r hr) k) k
      (fun a ↦ some (a .y)) ((alignment r hr).map .y) = 1 := by
  classical
  rw [iia_eq_one_iff]
  intro b s
  cases k <;> cases b <;> cases s <;>
    simp [System.interchange, toSystem_run, alignment, cellOf, cellOfNeuron, runNetwork,
      runAlgorithm, inputL, inputH, System.patch,
      toSystem_read, solve_network, solve_algorithm, PartialSetting.mul_apply,
      PartialSetting.single]

/-- The reading of the codes that sends the unreached code `2` to `false`. -/
def goodRead (c : Fin 3) : Bool := decide (c = 1)

/-- The reading of the codes that sends the unreached code `2` to `true`. -/
def badRead (c : Fin 3) : Bool := decide (c ≠ 0)

/-- The reading `goodRead` is surjective. -/
theorem goodRead_surjective : Function.Surjective goodRead := fun b ↦ by
  cases b
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- The reading `badRead` is surjective. -/
theorem badRead_surjective : Function.Surjective badRead := fun b ↦ by
  cases b
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- **IIA `1` does not give a constructive abstraction.** Under the reading `badRead`, Méloux IIA
is `1` for every variable, but the algorithm is not a constructive abstraction of the network:
fixing the hidden neuron to `2` makes the network output `false`, while the aligned high-level
intervention `p := true` makes the algorithm output `true`. -/
theorem iia_one_not_constructive :
    (∀ k, iia (toSystem network inputL) (toSystem algorithm inputH) id
      (cellOf (alignment badRead badRead_surjective) k) k (fun a ↦ some (a .y))
      ((alignment badRead badRead_surjective).map .y) = 1) ∧
    ¬ IsConstructiveAbstraction network algorithm (alignment badRead badRead_surjective) :=
  ⟨iia_eq_one badRead _, fun h ↦ absurd
    ((isConstructive_iff badRead _ rfl rfl).1 h) (by decide)⟩

/-- **Sanity check of `iia_eq_one_of_constructive`.** Under the reading `goodRead`, every
hypothesis holds: the algorithm is a constructive abstraction of the network, both models have
unique solutions, the inputs are aligned and the cells are finite. The theorem then gives IIA `1`
for every variable. -/
theorem goodRead_hypotheses :
    IsConstructiveAbstraction network algorithm (alignment goodRead goodRead_surjective) ∧
      (∀ x, (alignment goodRead goodRead_surjective).interventionMap (inputL x) = some (inputH x)) ∧
      ∀ k, iia (toSystem network inputL) (toSystem algorithm inputH) id
        (cellOf (alignment goodRead goodRead_surjective) k) k (fun a ↦ some (a .y))
        ((alignment goodRead goodRead_surjective).map .y) = 1 := by
  have habs := (isConstructive_iff goodRead goodRead_surjective rfl rfl).2 rfl
  have hin : ∀ x, (alignment goodRead goodRead_surjective).interventionMap (inputL x) =
      some (inputH x) := by
    intro x
    rw [interventionMap_eq]
    congr 1
    funext XH
    cases XH <;> simp [lift, inputL, inputH, PartialSetting.single]
  refine ⟨habs, hin, fun k ↦ iia_eq_one_of_constructive habs
    (fun i ↦ CausalModel.existsUnique_solution _ (network_isRecursive.hard i))
    (fun i ↦ CausalModel.existsUnique_solution _ (algorithm_isRecursive.hard i)) inputL inputH hin
    k .y
    (Set.toFinite _)⟩

end Toy

end Bridges.IdentifiabilityGeiger
