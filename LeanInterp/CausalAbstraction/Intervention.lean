import LeanInterp.CausalAbstraction.CausalModel

/-!
# Interventions and interventionals (Geiger et al., Section 2.1, Definitions 9 to 11)

An intervention changes the mechanisms of a model. The paper uses three kinds.

* A **hard intervention** (Definition 9) fixes some variables to constants. Its syntax is a
  partial setting.
* A **soft intervention** (Definition 10) replaces the mechanisms of some variables by new
  mechanisms.
* An **interventional** (Definition 11) is any map from old mechanisms to new mechanisms.
  The new mechanism may depend on the old one, for example "negate whatever `Y` used to compute".

Remark 13 and Remark 14 treat all three as interventionals on all variables, that is, as
functions from mechanism families to mechanism families. Composition of interventions is then
composition of functions. We follow this: `Interventional Val` is the type of all such functions
and `hard`, `soft` and `ofFamily` embed the three kinds into it.

**Order of composition.** The paper writes `I ◦ J` for "first `I`, then `J`" (footnote 4).
We make `Interventional Val` a monoid whose product `I * J` is exactly this paper composition:
first apply `I`, then apply `J`. Partial settings form a monoid in the same way: `i * j` first
fixes the variables of `i`, then the variables of `j`, so `j` wins where both fix a variable.

## Main declarations

* `PartialSetting` monoid: composition of hard interventions on the level of syntax.
* `Interventional`: Definition 11 and Remark 13, with the monoid of paper composition.
* `CausalModel.intervene`: the intervened model `M_I`.
* `hard`, `soft`, `ofFamily`: Definitions 9, 10 and 11.
* `hard_eq_soft`, `soft_eq_ofFamily`: hard ⊆ soft ⊆ interventionals (Remark 14).
* `hard_single_comm`, `hard_single_annihilate`, `soft_single_comm`, `soft_single_annihilate`:
  the two algebraic laws of Definition 16 (commutativity and left-annihilativity).
* `negation_not_annihilative`: Remark 22, a general interventional that breaks left-annihilativity.
-/

namespace CausalAbstraction

universe u v

variable {V : Type u} {Val : V → Type v}

/-! ## The monoid of partial settings -/

namespace PartialSetting

/-- Composition of hard interventions on the level of partial settings: `i * j` first fixes the
variables of `i`, then the variables of `j`. Where both fix a variable, the later one, `j`, wins.
The unit is the empty partial setting. -/
instance : Monoid (PartialSetting Val) where
  mul i j := fun X ↦ (j X).or (i X)
  one := empty
  mul_assoc i j k := by
    funext X
    change ((k X).or ((j X).or (i X))) = (((k X).or (j X)).or (i X))
    cases k X <;> rfl
  one_mul i := by funext X; change (i X).or none = i X; cases i X <;> rfl
  mul_one i := by funext X; rfl

/-- In `i * j`, the later partial setting `j` wins wherever it fixes a variable. -/
theorem mul_apply (i j : PartialSetting Val) (X : V) : (i * j) X = (j X).or (i X) := rfl

/-- The unit partial setting fixes nothing. -/
theorem one_apply (X : V) : (1 : PartialSetting Val) X = none := rfl

/-- The empty partial setting is the unit. -/
@[simp] theorem empty_eq_one : (empty : PartialSetting Val) = 1 := rfl

/-- Overwriting with `i * j` is overwriting with `i` and then with `j`. -/
theorem overwrite_mul (i j : PartialSetting Val) (v : TotalSetting Val) :
    (i * j).overwrite v = j.overwrite (i.overwrite v) := by
  funext X
  simp only [overwrite, mul_apply]
  cases j X <;> cases i X <;> rfl

/-- Two atomic hard interventions on different variables commute (Definition 16(a), syntax). -/
theorem single_mul_comm [DecidableEq V] {X Y : V} (h : X ≠ Y) (x : Val X) (y : Val Y) :
    single X x * single Y y = single Y y * single X x := by
  funext Z
  simp only [mul_apply]
  by_cases hX : Z = X
  · subst hX; simp [single_ne _ h]
  · by_cases hY : Z = Y
    · subst hY; simp [single_ne _ hX]
    · simp [single_ne _ hX, single_ne _ hY]

/-- Two atomic hard interventions on the same variable: the second one erases the first
(Definition 16(b), syntax). -/
theorem single_mul_single_same [DecidableEq V] (X : V) (x y : Val X) :
    single X x * single X y = single X y := by
  funext Z
  simp only [mul_apply]
  by_cases hX : Z = X
  · subst hX; simp
  · simp [single_ne _ hX]

end PartialSetting

/-! ## Interventionals (Definition 11) -/

variable (Val) in
/-- An **interventional** on all variables (Definition 11, Remark 13): a function that takes the
mechanisms of a model and returns new mechanisms. Hard and soft interventions are special
interventionals (Remark 14). -/
@[ext]
structure Interventional where
  /-- How the interventional rewrites a family of mechanisms. -/
  apply : Mechanisms Val → Mechanisms Val

namespace Interventional

/-- Composition of interventionals in the paper's order (Remark 14, footnote 4):
`I * J` first applies `I` and then applies `J`. The unit leaves every mechanism unchanged. -/
instance : Monoid (Interventional Val) where
  mul I J := ⟨J.apply ∘ I.apply⟩
  one := ⟨id⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-- `I * J` applies `I` first and `J` second. -/
@[simp] theorem mul_apply (I J : Interventional Val) (F : Mechanisms Val) :
    (I * J).apply F = J.apply (I.apply F) := rfl

/-- The unit interventional leaves every mechanism unchanged. -/
@[simp] theorem one_apply (F : Mechanisms Val) : (1 : Interventional Val).apply F = F := rfl

end Interventional

namespace CausalModel

/-- The **intervened model** `M_I`: the model whose mechanisms are `I` applied to the mechanisms
of `M` (Definitions 9 to 11). -/
def intervene (M : CausalModel Val) (I : Interventional Val) : CausalModel Val :=
  ⟨I.apply M.mech⟩

/-- The mechanisms of `M_I` are `I` applied to the mechanisms of `M`. -/
@[simp] theorem intervene_mech (M : CausalModel Val) (I : Interventional Val) :
    (M.intervene I).mech = I.apply M.mech := rfl

/-- Intervening with `I * J` is intervening with `I` and then with `J`. -/
theorem intervene_mul (M : CausalModel Val) (I J : Interventional Val) :
    M.intervene (I * J) = (M.intervene I).intervene J := rfl

/-- Intervening with the unit gives back the model. -/
@[simp] theorem intervene_one (M : CausalModel Val) : M.intervene 1 = M := rfl

end CausalModel

/-! ## Hard interventions (Definition 9) -/

/-- The **hard intervention** with syntax `i` (Definition 9): every variable fixed by `i` gets the
constant mechanism `v ↦ i X`. Every other mechanism is left unchanged. -/
def hard (i : PartialSetting Val) : Interventional Val :=
  ⟨fun F X ↦ (i X).elim (F X) (fun x _ ↦ x)⟩

/-- A hard intervention replaces the mechanism of a fixed variable by a constant. -/
theorem hard_apply_of_some {i : PartialSetting Val} {X : V} {x : Val X} (h : i X = some x)
    (F : Mechanisms Val) : (hard i).apply F X = fun _ ↦ x := by
  simp [hard, h]

/-- A hard intervention leaves the mechanism of an unfixed variable alone. -/
theorem hard_apply_of_none {i : PartialSetting Val} {X : V} (h : i X = none)
    (F : Mechanisms Val) : (hard i).apply F X = F X := by
  simp [hard, h]

/-- Composing hard interventions is the same as composing their partial settings. -/
theorem hard_mul (i j : PartialSetting Val) : hard i * hard j = hard (i * j) := by
  ext F X v
  simp only [Interventional.mul_apply, hard, PartialSetting.mul_apply]
  cases j X <;> cases i X <;> rfl

/-- The empty hard intervention is the identity. -/
@[simp] theorem hard_one : hard (1 : PartialSetting Val) = 1 := by
  ext F X v; rfl

/-- `hard` is a monoid homomorphism from partial settings to interventionals. -/
def hardHom : PartialSetting Val →* Interventional Val where
  toFun := hard
  map_one' := hard_one
  map_mul' i j := (hard_mul i j).symm

/-- **Definition 16(a).** Hard interventions on different variables commute. -/
theorem hard_single_comm [DecidableEq V] {X Y : V} (h : X ≠ Y) (x : Val X) (y : Val Y) :
    hard (.single X x) * hard (.single Y y) = hard (.single Y y) * hard (.single X x) := by
  rw [hard_mul, hard_mul, PartialSetting.single_mul_comm h]

/-- **Definition 16(b).** A second hard intervention on the same variable erases the first:
`x ◦ y = y`. -/
theorem hard_single_annihilate [DecidableEq V] (X : V) (x y : Val X) :
    hard (.single X x) * hard (.single X y) = hard (.single X y) := by
  rw [hard_mul, PartialSetting.single_mul_single_same]

/-- A total setting solves the model under the hard intervention `i` exactly when it agrees with
`i` on the fixed variables and satisfies the original equations on the other variables. -/
theorem mem_solutions_hard (M : CausalModel Val) (i : PartialSetting Val)
    (v : TotalSetting Val) :
    v ∈ (M.intervene (hard i)).solutions ↔
      i.AgreesWith v ∧ ∀ X, i X = none → v X = M.mech X v := by
  constructor
  · intro h
    refine ⟨fun X x hX ↦ ?_, fun X hX ↦ ?_⟩
    · have := h X; rwa [CausalModel.intervene_mech, hard_apply_of_some hX] at this
    · have := h X; rwa [CausalModel.intervene_mech, hard_apply_of_none hX] at this
  · rintro ⟨h₁, h₂⟩ X
    rw [CausalModel.intervene_mech]
    cases hX : i X with
    | none => rw [hard_apply_of_none hX]; exact h₂ X hX
    | some x => rw [hard_apply_of_some hX]; exact h₁ X x hX

/-! ## Soft interventions (Definition 10) -/

variable (Val) in
/-- The syntax of a **soft intervention** (Definition 10): for some variables `X`, a new mechanism
`I_X : Val_V → Val_X`. It is a partial setting whose "values" are mechanisms, so soft interventions
compose exactly like hard ones. -/
abbrev SoftSyntax := PartialSetting (fun X ↦ TotalSetting Val → Val X)

/-- The **soft intervention** with syntax `I` (Definition 10): replace the mechanism `F_X` by `I_X`
for every variable that `I` targets. -/
def soft (I : SoftSyntax Val) : Interventional Val :=
  ⟨fun F X ↦ (I X).getD (F X)⟩

/-- Remark 14: composing soft interventions composes their syntax, and the later one wins. -/
theorem soft_mul (I J : SoftSyntax Val) : soft I * soft J = soft (I * J) := by
  ext F X v
  simp only [Interventional.mul_apply, soft, PartialSetting.mul_apply]
  cases J X <;> cases I X <;> rfl

/-- **Remark 14 (hard ⊆ soft).** A hard intervention is the soft intervention whose new mechanisms
are constant functions. -/
theorem hard_eq_soft (i : PartialSetting Val) :
    hard i = soft (fun X ↦ (i X).map fun x _ ↦ x) := by
  ext F X v
  simp only [hard, soft]
  cases i X <;> rfl

/-- **Definition 16(a) for soft interventions** (proof of Theorem 21, item (i)): atomic soft
interventions on different variables commute. -/
theorem soft_single_comm [DecidableEq V] {X Y : V} (h : X ≠ Y) (f : TotalSetting Val → Val X)
    (g : TotalSetting Val → Val Y) :
    soft (.single (Val := fun X ↦ TotalSetting Val → Val X) X f) * soft (.single Y g) =
      soft (.single Y g) * soft (.single X f) := by
  rw [soft_mul, soft_mul, PartialSetting.single_mul_comm h]

/-- **Definition 16(b) for soft interventions** (proof of Theorem 21, item (ii)): a second atomic
soft intervention on the same variable erases the first. -/
theorem soft_single_annihilate [DecidableEq V] (X : V) (f g : TotalSetting Val → Val X) :
    soft (.single (Val := fun X ↦ TotalSetting Val → Val X) X f) * soft (.single X g) =
      soft (.single X g) := by
  rw [soft_mul, PartialSetting.single_mul_single_same]

/-! ## Interventionals given variable by variable (Definition 11) -/

variable (Val) in
/-- The syntax of an **interventional on a set of variables** (Definition 11): for some variables
`X`, a map `I_X : Soft_X → Soft_X` from the old mechanism of `X` to its new mechanism. -/
abbrev FamilySyntax :=
  PartialSetting (fun X ↦ (TotalSetting Val → Val X) → (TotalSetting Val → Val X))

/-- The interventional with syntax `I` (Definition 11): replace each targeted mechanism `F_X` by
`I_X ⟨F_X⟩`. -/
def ofFamily (I : FamilySyntax Val) : Interventional Val :=
  ⟨fun F X ↦ (I X).elim (F X) (fun f ↦ f (F X))⟩

/-- **Remark 14 (soft ⊆ interventionals).** A soft intervention is the interventional whose maps
`I_X` are constant: they ignore the old mechanism. -/
theorem soft_eq_ofFamily (I : SoftSyntax Val) :
    soft I = ofFamily (fun X ↦ (I X).map fun f _ ↦ f) := by
  ext F X v
  simp only [soft, ofFamily]
  cases I X <;> rfl

/-- **Remark 22.** General interventionals need not be left-annihilative. On a single Boolean
variable, the interventional "negate the old mechanism" composed with itself is the identity,
which differs from the interventional itself. -/
theorem negation_not_annihilative :
    let negate : Interventional (fun _ : Unit ↦ Bool) := ⟨fun F X v ↦ !(F X v)⟩
    negate * negate = 1 ∧ negate * negate ≠ negate := by
  intro negate
  refine ⟨?_, ?_⟩
  · ext F X v; simp [negate]
  · intro h
    have := congrArg
      (fun I : Interventional (fun _ : Unit ↦ Bool) ↦ I.apply (fun _ _ ↦ true) () (fun _ ↦ true)) h
    simp [negate] at this

end CausalAbstraction
