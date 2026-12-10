import LeanInterp.CausalAbstraction.Intervention

/-!
# Acyclic models have exactly one solution (Geiger et al., Definition 8)

Definition 8 says: "When `M` is acyclic, there is a single solution", and from then on the paper
writes `Solve(M)` for that solution. This file proves the claim and pins down when it holds.

The key notion is a **recursive** model. A model is recursive when some well-founded relation
`r` on the variables orders the computation: the mechanism of each variable reads only variables
that come strictly before it in `r`. Such a model can be solved by well-founded recursion, one
variable after the other, so it has exactly one solution (`existsUnique_solution`).

A finite acyclic model is recursive, with the parent relation as the order
(`IsAcyclic.isRecursive`). So the paper's claim holds whenever there are finitely many variables.
It can fail with infinitely many variables: the chain `X₀ ← X₁ ← X₂ ← ⋯` where each `X_n` copies
`X_{n+1}` is acyclic but has two solutions (`acyclic_infinite_two_solutions`). The paper's
Section 2.7 uses an infinite model, but its parents always sit in an earlier row, so that model is
recursive in our sense.

Hard interventions keep a model recursive (`IsRecursiveFor.hard`), so every input-primed run of a
recursive model has a single solution. We call it `CausalModel.solve`.

## Main declarations

* `CausalModel.IsRecursiveFor`, `CausalModel.IsRecursive`
* `CausalModel.existsUnique_solution`: a recursive model has exactly one solution.
* `CausalModel.IsAcyclic.isRecursive`: finite acyclic models are recursive.
* `CausalModel.solve`: the solution `Solve(M)` of a model with a unique solution.
* `acyclic_infinite_two_solutions`: the counterexample for infinitely many variables.
-/

namespace CausalAbstraction

universe u v

variable {V : Type u} {Val : V → Type v}

namespace CausalModel

variable (M : CausalModel Val)

/-- The mechanism of `X` reads only the variables `Y` with `r Y X`: two total settings that agree
on those variables give the same output. -/
def ReadsOnly (r : V → V → Prop) (X : V) : Prop :=
  ∀ v w : TotalSetting Val, (∀ Y, r Y X → v Y = w Y) → M.mech X v = M.mech X w

/-- `M` is **recursive for** the relation `r` when `r` is well-founded and each mechanism reads
only the variables before it in `r`. Then the model can be evaluated variable by variable. -/
def IsRecursiveFor (r : V → V → Prop) : Prop :=
  WellFounded r ∧ ∀ X, M.ReadsOnly r X

/-- `M` is **recursive** when some well-founded order of the variables computes it. -/
def IsRecursive : Prop := ∃ r, M.IsRecursiveFor r

section Solve

variable [∀ X, Nonempty (Val X)]

/-- The setting computed by well-founded recursion along `r`: the value of `X` is its mechanism
applied to the values already computed for the variables before `X`. Variables not before `X`
get an arbitrary value, which the mechanism ignores. -/
noncomputable def recursiveSetting {r : V → V → Prop} (hwf : WellFounded r) :
    TotalSetting Val :=
  open Classical in
  hwf.fix (C := Val) fun X rec ↦
    M.mech X fun Y ↦ if h : r Y X then rec Y h else Classical.arbitrary (Val Y)

/-- The setting built by well-founded recursion is a solution. -/
theorem recursiveSetting_mem {r : V → V → Prop} (h : M.IsRecursiveFor r) :
    M.recursiveSetting h.1 ∈ M.solutions := by
  classical
  intro X
  rw [recursiveSetting, WellFounded.fix_eq]
  apply h.2 X
  intro Y hY
  simp [hY]

omit [∀ X, Nonempty (Val X)] in
/-- A recursive model has at most one solution. -/
theorem eq_of_mem_solutions {r : V → V → Prop} (h : M.IsRecursiveFor r)
    {v w : TotalSetting Val} (hv : v ∈ M.solutions) (hw : w ∈ M.solutions) : v = w := by
  funext X
  induction X using h.1.induction with
  | _ X ih => rw [hv X, hw X]; exact h.2 X v w ih

/-- **Definition 8, made precise.** A recursive model has exactly one solution. -/
theorem existsUnique_solution (h : M.IsRecursive) : ∃! v, v ∈ M.solutions := by
  obtain ⟨r, hr⟩ := h
  exact ⟨_, M.recursiveSetting_mem hr, fun w hw ↦ M.eq_of_mem_solutions hr hw
    (M.recursiveSetting_mem hr)⟩

/-- A recursive model has exactly one solution (field-notation form). -/
theorem IsRecursive.existsUnique_solution {M : CausalModel Val} (h : M.IsRecursive) :
    ∃! v, v ∈ M.solutions :=
  M.existsUnique_solution h

/-- **`Solve(M)`.** The paper writes `Solve(M)` both for the solution set and, when it is a
singleton, for its sole member. This is the sole member: a solution chosen by `M`, which is
the unique one whenever the solution is unique (`solve_eq`). -/
noncomputable def solve : TotalSetting Val :=
  Classical.epsilon (· ∈ M.solutions)

/-- If a model has a solution, `Solve(M)` is one. -/
theorem solve_mem (h : ∃ v, v ∈ M.solutions) : M.solve ∈ M.solutions :=
  Classical.epsilon_spec h

/-- If `v` is the only solution of `M`, then `Solve(M) = v`. -/
theorem solve_eq (h : ∃! v, v ∈ M.solutions) {v : TotalSetting Val}
    (hv : v ∈ M.solutions) : M.solve = v :=
  h.unique (M.solve_mem h.exists) hv

end Solve

/-- A hard intervention keeps a model recursive for the same order: fixed variables get
constant mechanisms, which read nothing. -/
theorem IsRecursiveFor.hard {r : V → V → Prop} (h : M.IsRecursiveFor r)
    (i : PartialSetting Val) : (M.intervene (hard i)).IsRecursiveFor r := by
  refine ⟨h.1, fun X v w hvw ↦ ?_⟩
  simp only [intervene_mech]
  cases hX : i X with
  | none => rw [hard_apply_of_none hX]; exact h.2 X v w hvw
  | some x => rw [hard_apply_of_some hX]

/-- A hard intervention keeps a model recursive: it only removes dependencies. -/
theorem IsRecursive.hard {M : CausalModel Val} (h : M.IsRecursive) (i : PartialSetting Val) :
    (M.intervene (hard i)).IsRecursive :=
  let ⟨r, hr⟩ := h; ⟨r, hr.hard M i⟩

/-! ## Finite acyclic models are recursive -/

section Acyclic

variable [DecidableEq V]

/-- With finitely many variables, a mechanism reads only its parents (Remark 6): settings that
agree on the parents of `X` give the same value. We change the differing variables one at a
time; each one is a non-parent, so no single change moves the output. -/
theorem readsOnly_parents [Finite V] (X : V) : M.ReadsOnly M.IsParent X := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have key : ∀ S : Finset V, ∀ v w : TotalSetting Val, (∀ Y ∉ S, v Y = w Y) →
      (∀ Y ∈ S, ¬ M.IsParent Y X) → M.mech X v = M.mech X w := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro v w hvw _
      congr 1; funext Y; exact hvw Y (Finset.notMem_empty Y)
    | insert Y S hY ih =>
      intro v w hvw hpar
      have hnp : ¬ M.IsParent Y X := hpar Y (Finset.mem_insert_self Y S)
      simp only [IsParent, not_exists, not_not] at hnp
      rw [← hnp v (w Y)]
      apply ih
      · intro Z hZ
        by_cases hZY : Z = Y
        · subst hZY; simp
        · rw [Function.update_of_ne hZY]
          exact hvw Z (by simp [hZY, hZ])
      · exact fun Z hZ ↦ hpar Z (Finset.mem_insert_of_mem hZ)
  intro v w hvw
  refine key (Finset.univ.filter fun Y ↦ v Y ≠ w Y) v w ?_ ?_
  · intro Y hY; simpa using hY
  · intro Y hY hpar
    exact (Finset.mem_filter.1 hY).2 (hvw Y hpar)

/-- **Definition 8 for finite models.** A finite acyclic model is recursive, with the parent
relation as the order. -/
theorem IsAcyclic.isRecursive [Finite V] {M : CausalModel Val} (h : M.IsAcyclic) :
    M.IsRecursive := by
  have : IsTrans V (Relation.TransGen M.IsParent) := ⟨fun _ _ _ ↦ Relation.TransGen.trans⟩
  have : Std.Irrefl (Relation.TransGen M.IsParent) := ⟨h⟩
  have hwf : WellFounded (Relation.TransGen M.IsParent) :=
    Finite.wellFounded_of_trans_of_irrefl _
  refine ⟨M.IsParent, ?_, M.readsOnly_parents⟩
  exact Subrelation.wf (fun h ↦ Relation.TransGen.single h) hwf

/-- **Definition 8.** A finite acyclic model has exactly one solution. -/
theorem IsAcyclic.existsUnique_solution [Finite V] [∀ X, Nonempty (Val X)]
    {M : CausalModel Val} (h : M.IsAcyclic) : ∃! v, v ∈ M.solutions :=
  M.existsUnique_solution h.isRecursive

end Acyclic

end CausalModel

/-! ## The claim fails for infinitely many variables -/

/-- The infinite chain in which each variable `X_n` copies `X_{n+1}`. -/
def copyChain : CausalModel (fun _ : ℕ ↦ Bool) := ⟨fun n v ↦ v (n + 1)⟩

/-- In the copy chain, the only parent of `n` is `n + 1`. -/
theorem copyChain_isParent {m n : ℕ} (h : copyChain.IsParent m n) : m = n + 1 := by
  obtain ⟨v, y, hne⟩ := h
  by_contra hmn
  exact hne (by simp [copyChain, Function.update_of_ne (Ne.symm hmn)])

/-- **Correction to Definition 8.** With infinitely many variables, acyclicity does not give a
unique solution. In `copyChain` every parent has a larger index, so the model is acyclic. Yet the
all-true and the all-false settings both solve it. -/
theorem acyclic_infinite_two_solutions :
    copyChain.IsAcyclic ∧ (fun _ ↦ true) ∈ copyChain.solutions ∧
      (fun _ ↦ false) ∈ copyChain.solutions := by
  refine ⟨fun X hX ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have : ∀ a b, Relation.TransGen copyChain.IsParent a b → b < a := by
    intro a b hab
    induction hab with
    | single h => rw [copyChain_isParent h]; omega
    | tail _ h ih => rw [copyChain_isParent h] at ih; omega
  exact lt_irrefl X (this X X hX)

end CausalAbstraction
