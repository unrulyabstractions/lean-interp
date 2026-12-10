import LeanInterp.CausalAbstraction.Approximate
import LeanInterp.CausalAbstraction.BijectiveTranslation
import LeanInterp.CausalAbstraction.ConstructiveAbstraction

/-!
# Interchange interventions (Geiger et al., Section 2.5)

An **interchange intervention** (Definition 44) runs a model on a *base* input while some
variables take the values they would have had on other *source* inputs. It is the basic
experiment of mechanistic interpretability: "patch the activation from run `s` into run `b`".

For sources `s₁, …, s_k` and disjoint sets of target variables `X₁, …, X_k`, it is the hard
intervention that fixes each variable in `X_j` to its value in the solution `Solve(M_{s_j})`.
We describe the disjoint target sets by one function `targets : V → Option (Fin k)`: variable `X`
belongs to `X_j` when `targets X = some j`, and to no target set when it is `none`. This makes the
sets disjoint by construction.

**Recursive** interchange interventions (Definition 45) take the values from runs that are
themselves interchange interventions. **Distributed** interchange interventions (Definition 46)
perform the interchange in a translated coordinate system, for example on a rotated activation
vector, and translate back.

**Interchange intervention accuracy** (Definition 48) is the fraction of aligned interchange
interventions on which the low-level and high-level models agree on the outputs. It is the special
case of approximate transformation with exact output matching and expected value.

## Main declarations

* `interchangeIntervention`: Definition 44.
* `recursiveInterchange`, `IsRecursiveInterchange`: Definition 45.
* `distributedInterchange`: Definition 46; `solve_distributedInterchange` relates it to the
  interventional of Remark 29.
* `interchangeInterventionAccuracy`: Definition 48.
* `iia_eq_one_of_constructive`: a constructive abstraction has accuracy `1`.
* `solve_hard_mul_of_agreesWith`: fixing variables to the values they already take changes
  nothing. This is why an interchange with the base as source is a no-op.
-/

namespace CausalAbstraction

universe u v u' v'

variable {V : Type u} {Val : V → Type v} [∀ X, Nonempty (Val X)]

/-! ## Hard interventions that agree with a solution -/

omit [∀ X, Nonempty (Val X)] in
/-- Fixing variables to the values they already have in a solution keeps it a solution: if `v`
solves `M_b` and `j` agrees with `v`, then `v` solves `M_{b ◦ j}`. -/
theorem mem_solutions_hard_mul_of_agreesWith {M : CausalModel Val} {b j : PartialSetting Val}
    {v : TotalSetting Val} (hv : v ∈ (M.intervene (hard b)).solutions) (hj : j.AgreesWith v) :
    v ∈ (M.intervene (hard (b * j))).solutions := by
  rw [mem_solutions_hard] at hv ⊢
  refine ⟨fun X x hX ↦ ?_, fun X hX ↦ ?_⟩
  · rw [PartialSetting.mul_apply] at hX
    cases hjX : j X with
    | some y => rw [hjX] at hX; cases hX; exact hj X _ hjX
    | none => rw [hjX] at hX; exact hv.1 X x hX
  · rw [PartialSetting.mul_apply] at hX
    cases hjX : j X with
    | some y => rw [hjX] at hX; cases hX
    | none => rw [hjX] at hX; exact hv.2 X hX

/-- If `M_b` and `M_{b ◦ j}` have unique solutions and `j` agrees with the solution of `M_b`, then
the two solutions are equal. -/
theorem solve_hard_mul_of_agreesWith {M : CausalModel Val} {b j : PartialSetting Val}
    (hb : ∃! v, v ∈ (M.intervene (hard b)).solutions)
    (hbj : ∃! v, v ∈ (M.intervene (hard (b * j))).solutions)
    (hj : j.AgreesWith (M.intervene (hard b)).solve) :
    (M.intervene (hard (b * j))).solve = (M.intervene (hard b)).solve :=
  (M.intervene (hard (b * j))).solve_eq hbj
    (mem_solutions_hard_mul_of_agreesWith ((M.intervene (hard b)).solve_mem hb.exists) hj)

/-- A model whose only solution is `v` has `Solve(M) = v`. -/
theorem solve_of_solutions_eq_singleton {M : CausalModel Val} {v : TotalSetting Val}
    (h : M.solutions = {v}) : M.solve = v :=
  M.solve_eq ⟨v, by simp [h], fun w hw ↦ by rw [h] at hw; exact hw⟩ (by simp [h])

omit [∀ X, Nonempty (Val X)] in
/-- Fixing every variable to the values of a total setting leaves that setting as the only
solution. -/
theorem solutions_hard_toPartial (M : CausalModel Val) (v : TotalSetting Val) :
    (M.intervene (hard v.toPartial)).solutions = {v} := by
  ext w
  rw [mem_solutions_hard, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, -⟩
    funext X
    exact h X (v X) rfl
  · rintro rfl
    exact ⟨fun X x hX ↦ Option.some_injective _ hX, fun X hX ↦ by cases hX⟩

/-! ## Definition 44 -/

/-- **Definition 44 (interchange intervention).** The hard intervention that fixes each target
variable `X` with `targets X = some j` to its value in the solution of `M` on the source input
`sources j`. Variables with `targets X = none` are not fixed.

The paper requires the sources to be inputs and the targets to avoid the input variables; these
are conditions on how the definition is used, not part of it. -/
noncomputable def interchangeIntervention (M : CausalModel Val) {k : ℕ}
    (sources : Fin k → PartialSetting Val) (targets : V → Option (Fin k)) : PartialSetting Val :=
  fun X ↦ (targets X).map fun j ↦ (M.intervene (hard (sources j))).solve X

/-- An interchange intervention whose only source is the base input itself changes nothing:
the patched run has the same solution as the base run. -/
theorem solve_interchange_self {M : CausalModel Val} {b : PartialSetting Val}
    (targets : V → Option (Fin 1))
    (hb : ∃! v, v ∈ (M.intervene (hard b)).solutions)
    (hbj : ∃! v,
      v ∈ (M.intervene (hard (b * interchangeIntervention M (fun _ ↦ b) targets))).solutions) :
    (M.intervene (hard (b * interchangeIntervention M (fun _ ↦ b) targets))).solve =
      (M.intervene (hard b)).solve := by
  apply solve_hard_mul_of_agreesWith hb hbj
  intro X x hX
  simp only [interchangeIntervention] at hX
  cases ht : targets X with
  | none => rw [ht] at hX; cases hX
  | some j => rw [ht] at hX; cases hX; rfl

/-! ## Definition 45 -/

/-- One step of a **recursive interchange intervention** (Definition 45). Target variable `X` with
`targets X = some j` is fixed to its value in the run on source `sources j` combined with the
(already built) interchange intervention `inner j`. -/
noncomputable def recursiveInterchange (M : CausalModel Val) {k : ℕ}
    (sources : Fin k → PartialSetting Val) (targets : V → Option (Fin k))
    (inner : Fin k → PartialSetting Val) : PartialSetting Val :=
  fun X ↦ (targets X).map fun j ↦ (M.intervene (hard (sources j * inner j))).solve X

/-- With empty inner interventions, a recursive interchange intervention is an ordinary one. -/
theorem recursiveInterchange_one (M : CausalModel Val) {k : ℕ}
    (sources : Fin k → PartialSetting Val) (targets : V → Option (Fin k)) :
    recursiveInterchange M sources targets (fun _ ↦ 1) =
      interchangeIntervention M sources targets := by
  funext X
  simp [recursiveInterchange, interchangeIntervention]

/-- **Definition 45.** The recursive interchange interventions of each depth. Depth `0` holds the
interchange interventions. Depth `m + 1` holds the interventions built by `recursiveInterchange`
from inner interventions of depth `m`. -/
inductive IsRecursiveInterchange (M : CausalModel Val) : ℕ → PartialSetting Val → Prop
  | base {k : ℕ} (sources : Fin k → PartialSetting Val) (targets : V → Option (Fin k)) :
      IsRecursiveInterchange M 0 (interchangeIntervention M sources targets)
  | step {m k : ℕ} (sources : Fin k → PartialSetting Val) (targets : V → Option (Fin k))
      (inner : Fin k → PartialSetting Val) (h : ∀ j, IsRecursiveInterchange M m (inner j)) :
      IsRecursiveInterchange M (m + 1) (recursiveInterchange M sources targets inner)

/-! ## Definition 46 -/

section Distributed

variable {V' : Type u'} {Val' : V' → Type v'} [∀ X, Nonempty (Val' X)]

/-- **Definition 46 (distributed interchange intervention).** Translate `M` with the bijection
`τ`, perform the interchange intervention on the translated variables `targets`, solve, and
translate the solution back. The result is a hard intervention that fixes every variable of `M`
to that translated-back solution. The sources are given on the translated model; the paper assumes
that `τ` preserves the input variables, so they are the same inputs. -/
noncomputable def distributedInterchange (M : CausalModel Val)
    (τ : TotalSetting Val ≃ TotalSetting Val') {k : ℕ} (sources : Fin k → PartialSetting Val')
    (targets : V' → Option (Fin k)) : Interventional Val :=
  hard (τ.symm (((M.translate τ).intervene
    (hard (interchangeIntervention (M.translate τ) sources targets))).solve)).toPartial

/-- The distributed interchange intervention has the same effect as the interventional of
Remark 29 for the interchange intervention on the translated model: when the latter has a unique
solution, both runs end in the same total setting. So a distributed interchange intervention is
an interchange intervention on the modular features exposed by `τ`. -/
theorem solve_distributedInterchange (M : CausalModel Val)
    (τ : TotalSetting Val ≃ TotalSetting Val') {k : ℕ} (sources : Fin k → PartialSetting Val')
    (targets : V' → Option (Fin k))
    (hu : ∃! v, v ∈ (M.intervene (translatedHard τ
      (interchangeIntervention (M.translate τ) sources targets))).solutions) :
    (M.intervene (distributedInterchange M τ sources targets)).solve =
      (M.intervene (translatedHard τ
        (interchangeIntervention (M.translate τ) sources targets))).solve := by
  set j := interchangeIntervention (M.translate τ) sources targets
  set u := (M.intervene (translatedHard τ j)).solve
  have hu_mem : u ∈ (M.intervene (translatedHard τ j)).solutions :=
    (M.intervene (translatedHard τ j)).solve_mem hu.exists
  -- by Theorem 30, the translated model under `j` has exactly the solution `τ u`
  have hsol : ((M.translate τ).intervene (hard j)).solutions = {τ u} := by
    rw [← solutions_translatedHard]
    ext w
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [hu.unique hx hu_mem]
    · rintro rfl; exact ⟨u, hu_mem, rfl⟩
  rw [distributedInterchange, solve_of_solutions_eq_singleton (solutions_hard_toPartial M _),
    solve_of_solutions_eq_singleton hsol, Equiv.symm_apply_apply]

end Distributed

/-! ## Definition 48 -/

section Accuracy

variable {VL : Type u} {ValL : VL → Type v} {VH : Type u'} {ValH : VH → Type v'}
  [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)]

open Classical in
/-- The similarity behind interchange intervention accuracy: `1` when the translated low-level
setting is defined and agrees with the high-level setting on the output variables. -/
noncomputable def outputMatch (outputs : Set VH) (a : Option (TotalSetting ValH))
    (b : TotalSetting ValH) : ℝ :=
  if ∃ va, a = some va ∧ ∀ X ∈ outputs, va X = b X then 1 else 0

/-- **Definition 48 (interchange intervention accuracy).** Draw an aligned low-level hard
intervention `low i` from `P`. Run the low-level model under it and the high-level model under
`ω^π(low i)`. Score `1` when the translated low-level outputs equal the high-level outputs. IIA is
the expected score. It is the approximate transformation metric of Equation (6) with exact output
matching as `Sim` and expected value as `S`. -/
noncomputable def interchangeInterventionAccuracy {ι : Type*} (L : CausalModel ValL)
    (H : CausalModel ValH) (A : Alignment ValL ValH) (outputs : Set VH) (P : PMF ι)
    (low : ι → PartialSetting ValL) : ℝ :=
  approximationScore expectation P (outputMatch outputs) A.tau L H (fun i ↦ hard (low i))
    (fun i ↦ hard ((A.interventionMap (low i)).getD 1))

/-- A constructive abstraction has interchange intervention accuracy `1` on every distribution
over aligned interventions, provided the intervened models have unique solutions (for example,
finite acyclic models). -/
theorem iia_eq_one_of_constructive {ι : Type*} {L : CausalModel ValL} {H : CausalModel ValH}
    {A : Alignment ValL ValH} (h : IsConstructiveAbstraction L H A) (outputs : Set VH)
    (P : PMF ι) (low : ι → PartialSetting ValL)
    (haligned : ∀ i ∈ P.support, (A.interventionMap (low i)).isSome)
    (huL : ∀ i, ∃! v, v ∈ (L.intervene (hard (low i))).solutions)
    (huH : ∀ i, ∃! v, v ∈ (H.intervene (hard ((A.interventionMap (low i)).getD 1))).solutions) :
    interchangeInterventionAccuracy L H A outputs P low = 1 := by
  apply expectation_eq_one
  intro i hi
  obtain ⟨xH, hxH⟩ := Option.isSome_iff_exists.1 (haligned i hi)
  have hcorr := h (low i) xH hxH
  have := hcorr.tau_solve (huL i) (by simpa [hxH] using huH i)
  simp only [hxH, Option.getD_some] at this ⊢
  simp only [outputMatch]
  rw [ite_eq_left ⟨_, this, fun _ _ ↦ rfl⟩]

end Accuracy

end CausalAbstraction
