import LeanInterp.CompositionalAbstraction.Causal.MechanismLevel

/-!
# Example 54: a simple partition that is not extra-simple

This checks Definition 49 on the graphs of Example 54 of Lorenz and Tull.

The low-level model has variables `W, Z, X, Y` with `Z = e(W)`, `X = c(Z)`, `Y = d(Z)`; the
high-level model has `W, X, Y` with `X = a(W)`, `Y = b(W)`. Here every variable is Boolean and
`a, b, c, d, e` are identities. The partition sends `W, X, Y` to `{W}, {X}, {Y}` and leaves `Z` in
no cell.

The paper computes `α(X) = {X, Z}`, `α(Y) = {Y, Z}` and `α(W) = {W}`. So the partition is not
extra-simple, since `Z` lies in both `α(X)` and `α(Y)`, but it is simple. We prove both claims,
and the three sets `α` exactly.

## Main declarations

* `low`, `high`, `align`: the two models and the partition.
* `not_extraSimple`: the partition is not extra-simple.
* `simple`: the partition is simple.
* `alpha_w`, `alpha_x`, `alpha_y`: the sets `α` are exactly those the paper computes.
-/

namespace CompositionalAbstraction.Causal.Examples.SimpleNotExtraSimple

open CausalAbstraction

/-- The low-level variables of Example 54. -/
inductive LV
  /-- The input `W`. -/
  | w
  /-- The intermediate variable `Z`, computed from `W`. -/
  | z
  /-- The output `X`, computed from `Z`. -/
  | x
  /-- The output `Y`, computed from `Z`. -/
  | y
  deriving DecidableEq

/-- The high-level variables of Example 54. -/
inductive HV
  /-- The input `W`. -/
  | w
  /-- The output `X`, computed from `W`. -/
  | x
  /-- The output `Y`, computed from `W`. -/
  | y
  deriving DecidableEq

/-- An evaluation order: `W` first, then `Z`, then `X` and `Y`. -/
def LV.rank : LV → ℕ
  | .w => 0
  | .z => 1
  | .x => 2
  | .y => 2

/-- An evaluation order: `W` first, then `X` and `Y`. -/
def HV.rank : HV → ℕ
  | .w => 0
  | .x => 1
  | .y => 1

/-- The low-level mechanisms: `W` is an input (constant mechanism), `Z = W`, `X = Z`, `Y = Z`. -/
def lowMech : Mechanisms (fun _ : LV ↦ Bool)
  | .w => fun _ ↦ false
  | .z => fun v ↦ v .w
  | .x => fun v ↦ v .z
  | .y => fun v ↦ v .z

/-- The high-level mechanisms: `W` is an input, `X = W`, `Y = W`. -/
def highMech : Mechanisms (fun _ : HV ↦ Bool)
  | .w => fun _ ↦ false
  | .x => fun v ↦ v .w
  | .y => fun v ↦ v .w

/-- The low-level model, with input `W`. -/
def low : OpenModel (fun _ : LV ↦ Bool) where
  model := ⟨lowMech⟩
  inputs := {.w}
  outputs := Set.univ
  recursive := ⟨fun a b ↦ a.rank < b.rank, (measure LV.rank).wf, by
    intro X v w h
    cases X with
    | w => rfl
    | z => exact h .w (by decide)
    | x => exact h .z (by decide)
    | y => exact h .z (by decide)⟩

/-- The high-level model, with input `W`. -/
def high : OpenModel (fun _ : HV ↦ Bool) where
  model := ⟨highMech⟩
  inputs := {.w}
  outputs := Set.univ
  recursive := ⟨fun a b ↦ a.rank < b.rank, (measure HV.rank).wf, by
    intro X v w h
    cases X with
    | w => rfl
    | x => exact h .w (by decide)
    | y => exact h .w (by decide)⟩

/-- The cell of each low-level variable. -/
def cell : LV → Option HV
  | .w => some .w
  | .z => none
  | .x => some .x
  | .y => some .y

/-- The low-level variable that forms the cell of a high-level variable. -/
def rep : HV → LV
  | .w => .w
  | .x => .x
  | .y => .y

/-- The cell of `X` is the single variable `rep X`. -/
theorem cell_eq_some_iff {a : LV} {X : HV} : cell a = some X ↔ a = rep X := by
  cases a <;> cases X <;> simp [cell, rep]

/-- The partition `W ↦ {W}`, `X ↦ {X}`, `Y ↦ {Y}`, with `τ` the identity. -/
def align : VariableAlignment low high where
  cell := cell
  tau X c := c ⟨rep X, cell_eq_some_iff.2 rfl⟩
  tau_surjective X b := ⟨fun _ ↦ b, rfl⟩
  inputs_eq a := by
    cases a <;> simp [low, high, cell]
  outputs_sub _ _ _ _ := Set.mem_univ _

/-! ## Parents in the two graphs -/

/-- If a mechanism copies the variable `c`, its only possible parent is `c`. -/
theorem eq_of_isParent_copy {V : Type} [DecidableEq V] {M : CausalModel (fun _ : V ↦ Bool)}
    {a b c : V} (hb : ∀ v, M.mech b v = v c) (h : M.IsParent a b) : a = c := by
  by_contra hac
  obtain ⟨v, y, hne⟩ := h
  apply hne
  rw [hb, hb, Function.update_of_ne (Ne.symm hac)]

/-- A constant mechanism has no parents. -/
theorem not_isParent_const {V : Type} [DecidableEq V] {M : CausalModel (fun _ : V ↦ Bool)}
    {a b : V} (hb : ∀ v, M.mech b v = false) : ¬ M.IsParent a b := by
  rintro ⟨v, y, hne⟩
  exact hne (by rw [hb, hb])

/-- If a mechanism copies `c`, then `c` is a parent. -/
theorem isParent_copy {V : Type} [DecidableEq V] {M : CausalModel (fun _ : V ↦ Bool)}
    {b c : V} (hb : ∀ v, M.mech b v = v c) : M.IsParent c b :=
  ⟨fun _ ↦ false, true, by rw [hb, hb, Function.update_self]; simp⟩

/-- The low-level parent relation: exactly `W → Z`, `Z → X`, `Z → Y`. -/
theorem low_isParent {a b : LV} (h : low.model.IsParent a b) :
    (a = .w ∧ b = .z) ∨ (a = .z ∧ b = .x) ∨ (a = .z ∧ b = .y) := by
  cases b with
  | w => exact absurd h (not_isParent_const fun _ ↦ rfl)
  | z => exact Or.inl ⟨eq_of_isParent_copy (fun _ ↦ rfl) h, rfl⟩
  | x => exact Or.inr (Or.inl ⟨eq_of_isParent_copy (fun _ ↦ rfl) h, rfl⟩)
  | y => exact Or.inr (Or.inr ⟨eq_of_isParent_copy (fun _ ↦ rfl) h, rfl⟩)

/-- The high-level parents: `Pa(W) = ∅` and `Pa(X) = Pa(Y) = {W}`. -/
theorem high_parentsOf (X : HV) :
    high.parentsOf X = if X = .w then ∅ else {.w} := by
  ext a
  change high.model.IsParent a X ∧ X ∉ ({.w} : Set HV) ↔ _
  cases X with
  | w => simp
  | x =>
    simp only [Set.mem_singleton_iff, reduceCtorEq, not_false_eq_true, and_true, ↓reduceIte]
    exact ⟨eq_of_isParent_copy (fun _ ↦ rfl), fun h ↦ h ▸ isParent_copy fun _ ↦ rfl⟩
  | y =>
    simp only [Set.mem_singleton_iff, reduceCtorEq, not_false_eq_true, and_true, ↓reduceIte]
    exact ⟨eq_of_isParent_copy (fun _ ↦ rfl), fun h ↦ h ▸ isParent_copy fun _ ↦ rfl⟩

/-- The cells of the high-level parents. -/
theorem cellSet_parentsOf (X : HV) (a : LV) :
    a ∈ align.cellSet (high.parentsOf X) ↔ X ≠ .w ∧ a = .w := by
  rw [high_parentsOf]
  constructor
  · rintro ⟨Z, hZ, hy⟩
    cases X <;> simp only [reduceCtorEq, ↓reduceIte, Set.mem_empty_iff_false,
      Set.mem_singleton_iff] at hZ <;> subst hZ <;> exact ⟨by decide, cell_eq_some_iff.1 hy⟩
  · rintro ⟨hX, rfl⟩
    exact ⟨.w, by simp [hX], rfl⟩

/-! ## The two claims of Example 54 -/

/-- `Z ∈ α(X)`: the edge `Z → X` avoids the cell `{W}` of the parent `W` of `X`. -/
theorem Z_mem_alpha_X : LV.z ∈ align.alpha .x := by
  refine ⟨fun h ↦ ?_, .x, rfl,
    Relation.ReflTransGen.single ⟨⟨isParent_copy fun _ ↦ rfl, by simp [low]⟩, ?_⟩⟩
  · exact absurd ((cellSet_parentsOf .x .z).1 h).2 (by decide)
  · exact fun h ↦ absurd ((cellSet_parentsOf .x .x).1 h).2 (by decide)

/-- `Z ∈ α(Y)`: the edge `Z → Y` avoids the cell `{W}` of the parent `W` of `Y`. -/
theorem Z_mem_alpha_Y : LV.z ∈ align.alpha .y := by
  refine ⟨fun h ↦ ?_, .y, rfl,
    Relation.ReflTransGen.single ⟨⟨isParent_copy fun _ ↦ rfl, by simp [low]⟩, ?_⟩⟩
  · exact absurd ((cellSet_parentsOf .y .z).1 h).2 (by decide)
  · exact fun h ↦ absurd ((cellSet_parentsOf .y .y).1 h).2 (by decide)

/-- **Example 54: not extra-simple.** `α(X)` and `α(Y)` share `Z`. -/
theorem not_extraSimple : ¬ align.IsExtraSimple := fun h ↦
  Set.disjoint_left.1 (h .x .y (by decide)) Z_mem_alpha_X Z_mem_alpha_Y

/-- A path into `W`, `X` or `Y` that avoids `W` either is trivial or starts at `Z`, `X` or `Y`. In
the low-level graph, `X` and `Y` have no children and `W` has no parents. -/
theorem path_cases {R : LV → LV → Prop} (hR : ∀ a b, R a b → low.model.IsParent a b)
    {a b : LV} (h : Relation.ReflTransGen R a b) :
    a = b ∨ (a = .w ∧ b ≠ .w) ∨ (a = .z ∧ (b = .x ∨ b = .y)) := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc ih =>
    rcases low_isParent (hR _ _ hbc) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases ih with rfl | ⟨rfl, -⟩ | ⟨rfl, h⟩ <;> simp_all

/-- **Example 54: simple.** For `X ≠ Y`, `α(X)` misses the cell of `Y`. -/
theorem simple : align.IsSimple := by
  intro X Y hXY
  rw [Set.disjoint_left]
  rintro a ⟨hz, b, hw, hpath⟩ hzY
  have hw' : b = rep X := cell_eq_some_iff.1 hw
  have hz' : a = rep Y := cell_eq_some_iff.1 hzY
  subst hw' hz'
  rcases path_cases (fun a b h ↦ h.1.1) hpath with h | ⟨h1, h2⟩ | ⟨h1, -⟩
  · cases X <;> cases Y <;> simp_all [rep]
  · -- The path starts at `W`, which is the cell of the parent `W` of `X`.
    cases Y <;> simp [rep] at h1
    cases X <;> simp [rep] at h2
    all_goals exact hz ((cellSet_parentsOf _ _).2 ⟨by decide, rfl⟩)
  · cases Y <;> simp [rep] at h1

/-! ## The sets `α` exactly -/

/-- A member of `α(X)` is the variable of `X` itself, or `Z` when `X` is not the input `W`. -/
theorem mem_alpha_cases {X : HV} {a : LV} (h : a ∈ align.alpha X) :
    a = rep X ∨ (X ≠ .w ∧ a = .z) := by
  obtain ⟨hz, b, hb, hpath⟩ := h
  have hb' : b = rep X := cell_eq_some_iff.1 hb
  subst hb'
  rcases path_cases (fun a b h ↦ h.1.1) hpath with h | ⟨rfl, hX⟩ | ⟨rfl, hX⟩
  · exact Or.inl h
  · -- The path starts at `W`, which is the cell of the parent `W` of `X`.
    have hXw : X ≠ .w := by
      rintro rfl
      exact hX rfl
    exact absurd ((cellSet_parentsOf _ _).2 ⟨hXw, rfl⟩) hz
  · have hXw : X ≠ .w := by
      rintro rfl
      simp [rep] at hX
    exact Or.inr ⟨hXw, rfl⟩

/-- **Example 54: `α(W) = {W}`.** -/
theorem alpha_w : align.alpha .w = {LV.w} := by
  ext a
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases mem_alpha_cases h with h | ⟨hX, -⟩
    · exact h
    · exact absurd rfl hX
  · rintro rfl
    exact ⟨fun h ↦ ((cellSet_parentsOf _ _).1 h).1 rfl, .w, rfl, .refl⟩

/-- **Example 54: `α(X) = {X, Z}`.** -/
theorem alpha_x : align.alpha .x = {LV.x, LV.z} := by
  ext a
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases mem_alpha_cases h with h | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨fun h ↦ absurd ((cellSet_parentsOf .x .x).1 h).2 (by decide), .x, rfl, .refl⟩
    · exact Z_mem_alpha_X

/-- **Example 54: `α(Y) = {Y, Z}`.** -/
theorem alpha_y : align.alpha .y = {LV.y, LV.z} := by
  ext a
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases mem_alpha_cases h with h | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨fun h ↦ absurd ((cellSet_parentsOf .y .y).1 h).2 (by decide), .y, rfl, .refl⟩
    · exact Z_mem_alpha_Y

end CompositionalAbstraction.Causal.Examples.SimpleNotExtraSimple
