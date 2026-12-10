import LeanInterp.CausalAbstraction.Methods.Mediation

/-!
# The causal effect of a real-world concept (Geiger et al., Section 3.3.3)

CEBaB puts a real-world concept, such as the quality of food in a restaurant, and a sentiment
classifier into one causal model. The concept causes a review text, and the text is the input of
the network. Section 3.3.3 marginalizes every variable except the concept `C` and the network
output `Y`. The result is a two-variable model with one mechanism: how the concept affects the
output. The paper calls it a high-level abstraction of the full model.

We prove this in general. Marginalizing a set `S` (Definition 36) keeps the other variables.
The **marginalized model** computes each kept variable as the full model does when every other
kept variable is fixed (`marginalModel`). Whenever the full model is recursive and the
marginalized model has a single solution under every intervention, it is a constructive
abstraction under the marginalization alignment (`marginalModel_isConstructiveAbstraction`).

For the two-variable model of Section 3.3.3 the second condition holds when the concept has a
constant mechanism, as a root cause or an input does: then the concept is computed first and the
output second (`pairModel_isConstructiveAbstraction`). The model's output mechanism is
`F_Y(c) = Proj_Y(Solve(M_c))`.

## Main declarations

* `marginalModel`: the model left after marginalizing `S`.
* `marginalModel_isConstructiveAbstraction`: it abstracts the full model.
* `pairModel_isConstructiveAbstraction`: Section 3.3.3, keeping only a concept and the output.
* `ConceptExample.pairModel_output`: a concrete concept, network and output.
-/

namespace CausalAbstraction

universe u v

variable {V : Type u} {Val : V → Type v} [∀ X, Nonempty (Val X)]

open PartialSetting

open Classical in
/-- Fix every kept variable other than `X` to its value in the high-level setting `t`. -/
noncomputable def keptSetting (S : Set V) (t : TotalSetting fun X : {X // X ∉ S} ↦ Val X.val)
    (X : V) : PartialSetting Val :=
  fun Z ↦ if h : Z ∉ S ∧ Z ≠ X then some (t ⟨Z, h.1⟩) else none

/-- **The marginalized model** (Definition 36, Section 3.3.3). Its variables are those outside
`S`. A kept variable `X` takes the value that `M` gives it when every other kept variable is fixed
to its high-level value. The forgotten variables in `S` are computed inside `M` and then
dropped, so parents and children of a forgotten variable become directly linked. -/
noncomputable def marginalModel (M : CausalModel Val) (S : Set V) :
    CausalModel fun X : {X // X ∉ S} ↦ Val X.val :=
  ⟨fun X t ↦ (M.intervene (hard (keptSetting S t X.val))).solve X.val⟩

variable {M : CausalModel Val} {S : Set V}

open Classical in
/-- What an intervention aligned by a marginalization looks like: it leaves the forgotten
variables alone, and the high-level intervention fixes a kept variable exactly as the low-level
one does. -/
theorem marginalization_interventionMap {xL : PartialSetting Val}
    {xH : PartialSetting fun X : {X // X ∉ S} ↦ Val X.val}
    (h : (Alignment.marginalization (Val := Val) S).interventionMap xL = some xH) :
    (∀ X ∈ S, xL X = none) ∧ ∀ K, xH K = xL K.val := by
  unfold Alignment.interventionMap at h
  split_ifs at h with hal
  cases h
  refine ⟨fun X hX ↦ hal.2.1 X (by simp [Alignment.marginalization, hX]), fun ⟨X, hX⟩ ↦ ?_⟩
  have hcell : ∀ Z, (Alignment.marginalization (Val := Val) S).cell Z = some ⟨X, hX⟩ ↔ Z = X := by
    intro Z
    by_cases hZ : Z ∈ S
    · simp only [Alignment.marginalization, hZ, dite_true, reduceCtorEq, false_iff]
      exact fun h ↦ hX (h ▸ hZ)
    · simp [Alignment.marginalization, hZ]
  have hfix : (Alignment.marginalization (Val := Val) S).FixesCell xL ⟨X, hX⟩ ↔ xL X ≠ none :=
    ⟨fun hf ↦ hf X ((hcell X).2 rfl), fun hn Z hZ ↦ (hcell Z).1 hZ ▸ hn⟩
  by_cases hn : xL X = none
  · simp only [hfix, hn, ne_eq, not_true_eq_false, ite_false]
  · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hn
    simp only [hfix, ne_eq, hn, not_false_eq_true, ite_true]
    simp [hx, Alignment.marginalization, PartialSetting.overwrite]

/-- **Marginalization gives a constructive abstraction.** If `M` is recursive and the marginalized
model has a single solution under every intervention (it is recursive), then the marginalized
model is a constructive abstraction of `M` under the marginalization of `S` (Definitions 33
and 36). -/
theorem marginalModel_isConstructiveAbstraction (hM : M.IsRecursive)
    (hH : (marginalModel M S).IsRecursive) :
    IsConstructiveAbstraction M (marginalModel M S) (Alignment.marginalization S) := by
  classical
  intro xL xH hmap
  obtain ⟨hforget, hxH⟩ := marginalization_interventionMap hmap
  set s := (M.intervene (hard xL)).solve
  set t : TotalSetting fun X : {X // X ∉ S} ↦ Val X.val := fun K ↦ s K.val
  have hfixed : xL.AgreesWith s :=
    ((mem_solutions_hard M xL s).1 (Mediation.solve_mem_hard hM xL)).1
  have ht : t ∈ ((marginalModel M S).intervene (hard xH)).solutions := by
    rw [mem_solutions_hard]
    refine ⟨fun K y hK ↦ hfixed K.val y ((hxH K).symm.trans hK), fun K hK ↦ ?_⟩
    -- A free kept variable: fixing the other kept variables to their values changes nothing.
    have hfree : xL K.val = none := (hxH K).symm.trans hK
    set k := keptSetting S t K.val
    have hk : k.AgreesWith s := by
      intro Z z hZ
      simp only [k, keptSetting] at hZ
      split_ifs at hZ
      cases hZ
      rfl
    have hxk : xL * k = k := by
      refine Mediation.mul_eq_right_of_covers fun Z hZ ↦ ?_
      have hZS : Z ∉ S := fun h ↦ hZ (hforget Z h)
      have hZK : Z ≠ K.val := fun h ↦ hZ (h ▸ hfree)
      simp [k, keptSetting, hZS, hZK]
    change s K.val = (M.intervene (hard k)).solve K.val
    rw [← hxk, Mediation.solve_mul_of_agreesWith hM hk]
  rw [solutionsCorrespond_iff_of_unique (hM.hard xL).existsUnique_solution
    (hH.hard xH).existsUnique_solution,
    CausalModel.solve_eq _ (hH.hard xH).existsUnique_solution ht, Alignment.tau_eq_some]
  intro K
  rfl

/-! ## Keeping a concept and the output (Section 3.3.3) -/

/-- The forgotten variables of Section 3.3.3: everything except the concept `C` and the output
`Y`. -/
def pairForgotten (C Y : V) : Set V := {X | X ≠ C ∧ X ≠ Y}

/-- A kept variable is the concept or the output. -/
theorem kept_eq {C Y : V} (X : {X // X ∉ pairForgotten C Y}) : X.val = C ∨ X.val = Y := by
  by_contra h
  exact X.property ⟨fun e ↦ h (Or.inl e), fun e ↦ h (Or.inr e)⟩

/-- The concept's mechanism in the two-variable model is the constant default of `C`. -/
theorem pairModel_concept {C Y : V} (hM : M.IsRecursive) (hC : ∀ v w, M.mech C v = M.mech C w)
    (t : TotalSetting fun X : {X // X ∉ pairForgotten C Y} ↦ Val X.val) :
    (M.intervene (hard (keptSetting (pairForgotten C Y) t C))).solve C = M.mech C M.solve := by
  have hfree : keptSetting (pairForgotten C Y) t C C = none := by simp [keptSetting]
  rw [Mediation.solve_mem_hard hM _ C, CausalModel.intervene_mech, hard_apply_of_none hfree]
  exact hC _ _

/-- With a concept of constant mechanism, the two-variable model is recursive: the concept comes
first, the output second. -/
theorem pairModel_isRecursive {C Y : V} (hM : M.IsRecursive) (hC : ∀ v w, M.mech C v = M.mech C w)
    (hCY : C ≠ Y) : (marginalModel M (pairForgotten C Y)).IsRecursive := by
  classical
  let r : {X // X ∉ pairForgotten C Y} → {X // X ∉ pairForgotten C Y} → Prop :=
    fun a b ↦ a.val = C ∧ b.val = Y
  have hwf : WellFounded r := ⟨fun b ↦ ⟨b, fun a hab ↦ ⟨a, fun _ h ↦
    absurd (hab.1.symm.trans h.2) hCY⟩⟩⟩
  refine ⟨r, hwf, fun ⟨X, hX⟩ t w h ↦ ?_⟩
  rcases kept_eq ⟨X, hX⟩ with hXC | hXY
  · change X = C at hXC
    subst hXC
    change (M.intervene (hard _)).solve X = (M.intervene (hard _)).solve X
    rw [pairModel_concept hM hC, pairModel_concept hM hC]
  · -- The output reads only the concept, which `t` and `w` share.
    change X = Y at hXY
    subst hXY
    change (M.intervene (hard (keptSetting _ t X))).solve X =
      (M.intervene (hard (keptSetting _ w X))).solve X
    congr 3
    funext Z
    unfold keptSetting
    split_ifs with hZ
    · have hZC : Z = C := by
        by_contra hZC; exact hZ.1 ⟨hZC, hZ.2⟩
      subst hZC
      rw [h ⟨Z, hZ.1⟩ ⟨rfl, rfl⟩]
    · rfl

/-- **Section 3.3.3 (CEBaB).** Keep only a concept `C` and an output `Y` of a recursive model `M`,
and marginalize every other variable. If `C` has a constant mechanism (it is a root cause or an
input), the resulting two-variable model is a constructive abstraction of `M`. Its single
non-trivial mechanism says how the concept affects the output. -/
theorem pairModel_isConstructiveAbstraction {C Y : V} (hM : M.IsRecursive)
    (hC : ∀ v w, M.mech C v = M.mech C w) (hCY : C ≠ Y) :
    IsConstructiveAbstraction M (marginalModel M (pairForgotten C Y))
      (Alignment.marginalization (pairForgotten C Y)) :=
  marginalModel_isConstructiveAbstraction hM (pairModel_isRecursive hM hC hCY)

/-! ## A concrete concept -/

namespace ConceptExample

/-- A concept `0`, a hidden neuron `1` and an output `2`, all real-valued: the concept defaults to
`0`, the hidden neuron computes `c + 1` and the output computes `2 h`. -/
def model : CausalModel fun _ : Fin 3 ↦ ℝ :=
  ⟨fun X v ↦ match X with
    | 0 => 0
    | 1 => v 0 + 1
    | 2 => 2 * v 1⟩

/-- The run of the model under a hard intervention. -/
def run (i : PartialSetting fun _ : Fin 3 ↦ ℝ) : TotalSetting fun _ : Fin 3 ↦ ℝ :=
  let a := (i 0).getD 0
  let b := (i 1).getD (a + 1)
  let c := (i 2).getD (2 * b)
  fun X ↦ match X with
    | 0 => a
    | 1 => b
    | 2 => c

/-- The model is recursive along the order of `Fin 3`. -/
theorem model_isRecursive : model.IsRecursive := by
  refine ⟨(· < ·), (measure Fin.val).wf, fun X v w h ↦ ?_⟩
  match X with
  | 0 => rfl
  | 1 => change v 0 + 1 = w 0 + 1; rw [h 0 (by decide)]
  | 2 => change 2 * v 1 = 2 * w 1; rw [h 1 (by decide)]

/-- The run solves the model. -/
theorem solve_model (i : PartialSetting fun _ : Fin 3 ↦ ℝ) :
    (model.intervene (hard i)).solve = run i := by
  refine CausalModel.solve_eq _ (model_isRecursive.hard i).existsUnique_solution ?_
  rw [mem_solutions_hard]
  refine ⟨fun X x hX ↦ ?_, fun X hX ↦ ?_⟩ <;>
    match X with
    | 0 | 1 | 2 => simp [run, hX, model]

/-- **Sanity check for Section 3.3.3.** The concept `0` has a constant mechanism, so the
two-variable model abstracts the full one; its output mechanism is `F_Y(c) = 2 (c + 1)`. -/
theorem pairModel_output :
    IsConstructiveAbstraction model (marginalModel model (pairForgotten 0 2))
      (Alignment.marginalization (pairForgotten 0 2)) ∧
    ∀ t, (marginalModel model (pairForgotten 0 2)).mech ⟨2, by simp [pairForgotten]⟩ t =
      2 * (t ⟨0, by simp [pairForgotten]⟩ + 1) := by
  refine ⟨pairModel_isConstructiveAbstraction model_isRecursive (fun _ _ ↦ rfl) (by decide),
    fun t ↦ ?_⟩
  simp [marginalModel, solve_model, run, keptSetting, pairForgotten]

end ConceptExample

end CausalAbstraction
