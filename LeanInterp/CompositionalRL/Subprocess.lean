import LeanInterp.CompositionalRL.Category

/-!
# Subprocesses, maximal subprocesses and puncturing (Sections 2.1 and 3.1)

Paper: Bakirtzis, Savvas, Topcu, arXiv 2208.13687. Definition 6, equation (5), Proposition 7
and Definition 22.

A **subprocess** of `N` is an MDP `M` with a morphism `M → N` that is injective on states and
on actions. It is **full** when `M` keeps every action of `N` that starts at one of its states.
A full subprocess is closed: an agent that starts in it never leaves it.

For any set of states `U` of `N` there is a largest subprocess with those states. Its actions
are the actions of `N` that start in `U` and cannot leave `U` (equation (5)). We write it
`sub N U`. **Puncturing** `N` along a set of bad states `O` is `sub N Oᶜ`: delete the bad
states and every action that starts there or can reach there (Definition 22).

Main declarations:

* `IsSubprocess`, `IsFull`: Definition 6.
* `sub`, `subIncl`: the canonical subprocess on `U` and its inclusion.
* `mem_sub_action_iff`: equation (5) in the paper's form.
* `subLift`, `subLift_unique`: **Proposition 7**, the factorization through `sub N U`.
* `puncture`, `puncture_actions_iff`: Definition 22. `puncture_isMaximal` says it is the
  maximal subprocess on the surviving states.
-/

open CategoryTheory

universe u

namespace LeanInterp.CompositionalRL

namespace CMDP

variable {M N : CMDP.{u}}

/-- **Definition 6.** `m : M ⟶ N` makes `M` a **subprocess** of `N` when the state map `f` and
the action map `g` are injective. -/
def IsSubprocess (m : M ⟶ N) : Prop :=
  Function.Injective m.onState ∧ Function.Injective m.onAction

/-- **Definition 6.** `M` is a **full subprocess** of `N` through `m` when `m` is a subprocess
and diagram (2) is cartesian: the actions of `M` are exactly the actions of `N` that start at a
state in the image of `M`. In symbols, `A₁ = ψ₂⁻¹(f(S₁))`. -/
def IsFull (m : M ⟶ N) : Prop :=
  IsSubprocess m ∧ Set.range m.onAction = N.state ⁻¹' Set.range m.onState

/-- The image of an action of `M` starts in the image of the states of `M`. -/
theorem range_onAction_subset (m : M ⟶ N) :
    Set.range m.onAction ⊆ N.state ⁻¹' Set.range m.onState := by
  rintro _ ⟨a, rfl⟩
  exact ⟨M.state a, (m.state_comm a).symm⟩

/-- In a full subprocess, every action of `N` at a state of `M` comes from `M`. -/
theorem IsFull.mem_range {m : M ⟶ N} (h : IsFull m) {a : N.A}
    (ha : N.state a ∈ Set.range m.onState) : a ∈ Set.range m.onAction := by
  rw [h.2]
  exact ha

/-! ### The canonical maximal subprocess on a set of states (equation (5)) -/

/-- **The canonical subprocess on `U`** (equation (5)). Its states are the elements of `U`. Its
actions are the actions of `N` that start in `U` and whose transition puts no weight outside `U`.
In the paper's words, `A₁ = ψ₂⁻¹(S₁) ∩ T₂⁻¹(f_*(P_{S₁}))`. -/
noncomputable def sub (N : CMDP.{u}) (U : Set N.S) : CMDP.{u} where
  S := U
  A := {a : N.A // N.state a ∈ U ∧ ∀ s, N.trans a s ≠ 0 → s ∈ U}
  state a := ⟨N.state a.val, a.property.1⟩
  trans a := (N.trans a.val).comap Subtype.val Subtype.val_injective fun s hs =>
    ⟨⟨s, a.property.2 s hs⟩, rfl⟩
  reward a := N.reward a.val

/-- The pushforward of the transition of a surviving action along the inclusion is its
transition in `N`. -/
theorem sub_trans_map (N : CMDP.{u}) (U : Set N.S) (a : (sub N U).A) :
    ((sub N U).trans a).map Subtype.val = N.trans a.val :=
  FinDist.map_comap Subtype.val Subtype.val_injective (N.trans a.val)
    fun s hs => ⟨⟨s, a.property.2 s hs⟩, rfl⟩

/-- **The inclusion of the canonical subprocess.** -/
noncomputable def subIncl (N : CMDP.{u}) (U : Set N.S) : sub N U ⟶ N where
  onState := Subtype.val
  onAction := Subtype.val
  state_comm _ := rfl
  trans_comm a := (sub_trans_map N U a).symm
  reward_comm _ := rfl

/-- The inclusion of `sub N U` is a subprocess. -/
theorem subIncl_isSubprocess (N : CMDP.{u}) (U : Set N.S) : IsSubprocess (subIncl N U) :=
  ⟨fun _ _ (h : _ = _) => Subtype.ext h, fun _ _ (h : _ = _) => Subtype.ext h⟩

/-- **Equation (5), in the paper's form.** An action of `N` is an action of `sub N U` exactly
when it starts in `U` and its transition is the pushforward of a distribution on `U`. -/
theorem mem_sub_action_iff (U : Set N.S) (a : N.A) :
    (∃ a' : (sub N U).A, a'.val = a) ↔
      N.state a ∈ U ∧ ∃ ν : FinDist U, ν.map Subtype.val = N.trans a := by
  constructor
  · rintro ⟨a', rfl⟩
    exact ⟨a'.property.1, _, sub_trans_map N U a'⟩
  · rintro ⟨hs, ν, hν⟩
    refine ⟨⟨a, hs, fun s hs' => ?_⟩, rfl⟩
    by_contra hnot
    have : (ν.map Subtype.val) s = 0 :=
      Finsupp.mapDomain_of_notMem_range ν.weight s (by rintro ⟨u, rfl⟩; exact hnot u.property)
    rw [hν] at this
    exact hs' this

/-- **Proposition 7 (existence).** A morphism `m' : M' ⟶ N` whose states land in `U` factors
through `sub N U`. The action `a` of `M'` goes to `m'(a)`, which starts in `U` and cannot leave
`U`, because its transition is the pushforward of the transition of `a`. -/
noncomputable def subLift (N : CMDP.{u}) (U : Set N.S) (m : M ⟶ N)
    (hU : Set.range m.onState ⊆ U) : M ⟶ sub N U where
  onState s := ⟨m.onState s, hU ⟨s, rfl⟩⟩
  onAction a := ⟨m.onAction a, by
    rw [m.state_comm]
    exact hU ⟨_, rfl⟩, by
    intro s hs
    rw [m.trans_comm] at hs
    by_contra hnot
    exact hs (Finsupp.mapDomain_of_notMem_image_support (by
      rintro ⟨s', _, rfl⟩
      exact hnot (hU ⟨s', rfl⟩)))⟩
  state_comm a := Subtype.ext (m.state_comm a)
  trans_comm a := by
    refine FinDist.map_injective_of_injective (Subtype.val_injective (p := (· ∈ U))) ?_
    refine (sub_trans_map N U _).trans ?_
    exact (m.trans_comm a).trans
      (FinDist.map_comp (fun s => (⟨m.onState s, hU ⟨s, rfl⟩⟩ : U)) Subtype.val _)
  reward_comm a := m.reward_comm a

/-- The factorization of Proposition 7 composes with the inclusion to give back `m`. -/
theorem subLift_comp (N : CMDP.{u}) (U : Set N.S) (m : M ⟶ N) (hU : Set.range m.onState ⊆ U) :
    subLift N U m hU ≫ subIncl N U = m :=
  hom_ext (fun _ => rfl) fun _ => rfl

/-- **Proposition 7 (uniqueness).** The factorization through `sub N U` is unique, because the
inclusion is injective on states and actions. -/
theorem subLift_unique (N : CMDP.{u}) (U : Set N.S) (m : M ⟶ N) (hU : Set.range m.onState ⊆ U)
    (l : M ⟶ sub N U) (hl : l ≫ subIncl N U = m) : l = subLift N U m hU := by
  subst hl
  refine hom_ext (fun s => Subtype.ext rfl) fun a => Subtype.ext rfl

/-- The inclusion of `sub N U` can be cancelled on the right: it is a monomorphism. -/
theorem subIncl_cancel {N : CMDP.{u}} {U : Set N.S} {l l' : M ⟶ sub N U}
    (h : l ≫ subIncl N U = l' ≫ subIncl N U) : l = l' :=
  hom_ext (fun s => Subtype.ext (congrArg (fun k => k.onState s) h))
    fun a => Subtype.ext (congrArg (fun k => k.onAction a) h)

/-- `sub N U` is a **maximal** subprocess on `U`: every subprocess of `N` whose states lie in `U`
is a subprocess of `sub N U`, in exactly one way (Proposition 7). -/
theorem exists_unique_factor (N : CMDP.{u}) (U : Set N.S) (m : M ⟶ N)
    (hU : Set.range m.onState ⊆ U) : ∃! l : M ⟶ sub N U, l ≫ subIncl N U = m :=
  ⟨subLift N U m hU, subLift_comp N U m hU, fun l hl => subLift_unique N U m hU l hl⟩

/-! ### Puncturing (Definition 22) -/

/-- **The bad actions** `B = {a | T(a)(O) > 0}` of Definition 22: those that can reach `O`. -/
def reachesBad (N : CMDP.{u}) (O : Set N.S) : Set N.A :=
  {a | ∃ s ∈ O, 0 < N.trans a s}

/-- **Puncturing** `N` along the undesired states `O` (Definition 22). We delete `O` and every
action that starts in `O` or can reach `O`. This is the canonical subprocess on `Oᶜ`. -/
noncomputable abbrev puncture (N : CMDP.{u}) (O : Set N.S) : CMDP.{u} := sub N Oᶜ

/-- The canonical morphism `M° → M` of Definition 22. -/
noncomputable abbrev punctureIncl (N : CMDP.{u}) (O : Set N.S) : puncture N O ⟶ N := subIncl N Oᶜ

/-- **Definition 22.** The actions of the punctured MDP are `A \ (ψ⁻¹(O) ∪ B)`: the actions
that neither start in `O` nor can reach `O`. (The printed formula for `A°` also shows the
union `ψ⁻¹(O) ∪ B`. The text that follows says that `B` is removed, so we remove it.) -/
theorem puncture_actions_iff (O : Set N.S) (a : N.A) :
    (∃ a' : (puncture N O).A, a'.val = a) ↔ a ∉ N.state ⁻¹' O ∪ reachesBad N O := by
  constructor
  · rintro ⟨a', rfl⟩ (h | ⟨s, hs, hpos⟩)
    · exact a'.property.1 h
    · exact a'.property.2 s hpos.ne' hs
  · intro h
    refine ⟨⟨a, fun hO => h (Or.inl hO), fun s hs hsO => h (Or.inr ⟨s, hsO, ?_⟩)⟩, rfl⟩
    exact lt_of_le_of_ne (N.trans a |>.nonneg s) (Ne.symm hs)

/-- **Definition 22.** The punctured MDP is a subprocess of `N`. -/
theorem punctureIncl_isSubprocess (O : Set N.S) : IsSubprocess (punctureIncl N O) :=
  subIncl_isSubprocess N Oᶜ

/-- **Definition 22.** The punctured MDP is the canonical maximal subprocess for `S \ O`: it
has every subprocess of `N` that avoids `O` as a subprocess, uniquely. -/
theorem puncture_isMaximal (O : Set N.S) (m : M ⟶ N) (hm : Disjoint (Set.range m.onState) O) :
    ∃! l : M ⟶ puncture N O, l ≫ punctureIncl N O = m :=
  exists_unique_factor N Oᶜ m (fun _ hs => Set.disjoint_left.1 hm hs)

/-- **Puncturing along a morphism** (end of Definition 22). For `m : M ⟶ N`, the MDP
`N` punctured along `M` removes the image of the states of `M`. -/
noncomputable def punctureAlong (m : M ⟶ N) : CMDP.{u} := puncture N (Set.range m.onState)

end CMDP

end LeanInterp.CompositionalRL
