import LeanInterp.CompositionalAbstraction.Causal.Constructive

/-!
# Counterfactual abstraction (Lorenz and Tull, Section 5.4), in a concrete encoding

A **functional causal model** (FCM, Definition 32) splits its variables into exogenous noise `U`
and endogenous variables `E`. The noise has a distribution `λ`; given the noise, every endogenous
variable is a deterministic function of its parents. A **counterfactual query**
`Y_1 | S_1, ..., Y_m | S_m` runs `m` copies of the model, the "worlds", on the *same* noise
sample: in world `j` it sets `S_j` and reads `Y_j` (Equation (30)). **Counterfactual abstraction**
(Definition 35) asks a disjoint variable alignment to commute with all such queries
(Equation (31)).

## The encoding

The paper works in an arbitrary Markov category, with `FStoch` as the main example. We work with
Mathlib's probability mass functions `PMF`, so a stochastic map `A → B` is a function
`A → PMF B`. We do not build the Markov category of such maps; we state every equation
pointwise.

* The noise is one type `Noise` with a distribution `noise : PMF Noise`. The paper's independent
  exogenous variables `U_i` with distributions `λ_i` are the special case of a product.
* For each noise value `u`, `world u` is a deterministic open model on `E` with no inputs and every
  variable an output. This is the paper's deterministic model `F` with its exogenous inputs fixed
  to `u`.
* A counterfactual query with `m` worlds is a pair of families `S, Y : Fin m → Set E`. Its answer
  `cfChannel S Y s` samples `u`, and in world `j` runs `world u` with `S_j` set to `s_j` and reads
  `Y_j`.

Because `τ` is deterministic, both sides of Equation (31) are functions into `PMF`, and the
equation says they agree at every input. That is what `IsCounterfactual` states.

## Main declarations

* `FCM`, `FCM.cfChannel`: Definition 32 and Equation (30).
* `IsCounterfactual`: Definition 35.
* `IsCounterfactual.concrete`: the consistency condition (34) behind Corollary 37.
* `QTauConsistent`, `IsCounterfactual.qTauConsistent`: Q-τ consistency of Xia and Bareinboim and
  the easy half of Corollary 38.
* `isCounterfactual_of_worlds`: a sufficient condition (not in the paper). If a map `ρ` on noise
  transports the low-level noise distribution to the high-level one, and for every noise value `u`
  the alignment is a constructive abstraction from world `u` to world `ρ u`, then it is a
  counterfactual abstraction.
-/

namespace CompositionalAbstraction.Causal

open CausalAbstraction OpenModel

universe u

/-! ## Functional causal models -/

/-- **Definition 32 (functional causal model)**, deterministic given the noise. The noise has the
distribution `noise`. For each noise value `u`, `world u` is a deterministic open model on the
endogenous variables, with no inputs and every variable an output. -/
structure FCM {V : Type u} (Val : V → Type u) where
  /-- The joint values of the exogenous variables `U`. -/
  Noise : Type u
  /-- The distribution `λ` of the exogenous variables. -/
  noise : PMF Noise
  /-- The deterministic model `F` with the exogenous variables set to `u`. -/
  world : Noise → OpenModel Val
  /-- The endogenous variables have no inputs: `E_in = ∅`. -/
  inputs_eq : ∀ u, (world u).inputs = ∅
  /-- Every endogenous variable is an output: `E_out = E`. -/
  outputs_eq : ∀ u, (world u).outputs = Set.univ

namespace FCM

variable {V : Type u} {Val : V → Type u} [∀ X, Nonempty (Val X)] (M : FCM Val)

/-- **The counterfactual query** `Y_1 | S_1, ..., Y_m | S_m` (Equation (30)). Sample the noise
once. In world `j`, set `S_j` to `s_j`, solve, and read `Y_j`. -/
noncomputable def cfChannel {m : ℕ} (S Y : Fin m → Set V) (s : ∀ j, Setting Val (S j)) :
    PMF (∀ j, Setting Val (Y j)) :=
  M.noise.map fun u j X ↦ (M.world u).run (fix (S j) (s j)) X

end FCM

/-! ## Definition 35 -/

section Abstraction

variable {VL VH : Type u} {ValL : VL → Type u} {ValH : VH → Type u}
  [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)]

/-- `τ` applied in each of `m` worlds. -/
def CellAlignment.tauWorlds (A : CellAlignment ValL ValH) {m : ℕ} (Y : Fin m → Set VH)
    (w : ∀ j, Setting ValL (A.cellSet (Y j))) : ∀ j, Setting ValH (Y j) :=
  fun j ↦ A.tauSet (Y j) (w j)

/-- **Definition 35 (counterfactual abstraction).** For every counterfactual query
`Y_1 | S_1, ..., Y_m | S_m` on the high level and all low-level values `s_j` of `π(S_j)`,
Equation (31) holds: the low-level query `π(Y_1) | π(S_1), ..., π(Y_m) | π(S_m)`, followed by `τ`
in each world, has the same distribution as the high-level query at the inputs `τ(s_j)`. -/
def IsCounterfactual (A : CellAlignment ValL ValH) (L : FCM ValL) (H : FCM ValH) : Prop :=
  ∀ (m : ℕ) (S Y : Fin m → Set VH) (s : ∀ j, Setting ValL (A.cellSet (S j))),
    (L.cfChannel (fun j ↦ A.cellSet (S j)) (fun j ↦ A.cellSet (Y j)) s).map (A.tauWorlds Y) =
      H.cfChannel S Y fun j ↦ A.tauSet (S j) (s j)

/-- **The consistency condition (34) behind Corollary 37.** In this encoding a sharp state of
`π(S_j)` is an element `s_j`, so the concrete query `π(Y_1) | s_1, ..., π(Y_m) | s_m` is the
distribution `cfChannel` at `s`. Its image under `τ` is the concrete high-level query
`Y_1 | τ(s_1), ..., Y_m | τ(s_m)`. This is Equation (31) at the point `s`. -/
theorem IsCounterfactual.concrete {A : CellAlignment ValL ValH} {L : FCM ValL} {H : FCM ValH}
    (h : IsCounterfactual A L H) {m : ℕ} (S Y : Fin m → Set VH)
    (s : ∀ j, Setting ValL (A.cellSet (S j))) :
    (L.cfChannel (fun j ↦ A.cellSet (S j)) (fun j ↦ A.cellSet (Y j)) s).map (A.tauWorlds Y) =
      H.cfChannel S Y (fun j ↦ A.tauSet (S j) (s j)) :=
  h m S Y s

/-- A concrete high-level counterfactual query: `m` worlds, intervened sets `S_j`, read sets
`Y_j`, and values `t_j` of `S_j`. -/
structure ConcreteCFQuery (ValH : VH → Type u) where
  /-- The number of worlds. -/
  worlds : ℕ
  /-- The intervened set in each world. -/
  S : Fin worlds → Set VH
  /-- The read set in each world. -/
  Y : Fin worlds → Set VH
  /-- The values set in each world. -/
  t : ∀ j, Setting ValH (S j)

/-- **Q-τ consistency** (Xia and Bareinboim, Definition 7, as restated in Section 5.4). For each
query `Y_1 | t_1, ..., Y_m | t_m` in the collection `Q` and each low-level `s` with
`τ(s_j) = t_j`, Equation (34) holds. -/
def QTauConsistent (A : CellAlignment ValL ValH) (L : FCM ValL) (H : FCM ValH)
    (Q : Set (ConcreteCFQuery ValH)) : Prop :=
  ∀ q ∈ Q, ∀ s : ∀ j, Setting ValL (A.cellSet (q.S j)), (fun j ↦ A.tauSet (q.S j) (s j)) = q.t →
    (L.cfChannel (fun j ↦ A.cellSet (q.S j)) (fun j ↦ A.cellSet (q.Y j)) s).map
      (A.tauWorlds q.Y) = H.cfChannel q.S q.Y q.t

/-- **Corollary 38, one half.** A counterfactual abstraction is Q-τ consistent for every
collection `Q` of concrete counterfactual queries. -/
theorem IsCounterfactual.qTauConsistent {A : CellAlignment ValL ValH} {L : FCM ValL}
    {H : FCM ValH} (h : IsCounterfactual A L H) (Q : Set (ConcreteCFQuery ValH)) :
    QTauConsistent A L H Q := by
  rintro q - s hs
  rw [← hs]
  exact h q.worlds q.S q.Y s

/-! ## A sufficient condition through constructive abstraction -/

/-- The alignment `A`, read between one low-level world and one high-level world. The input and
output conditions of Definition 19 hold because FCM worlds have no inputs and only outputs. -/
def CellAlignment.worldAlignment (A : CellAlignment ValL ValH) (L : FCM ValL) (H : FCM ValH)
    (uL : L.Noise) (uH : H.Noise) : VariableAlignment (L.world uL) (H.world uH) where
  toCellAlignment := A
  inputs_eq y := by
    rw [L.inputs_eq, H.inputs_eq]
    simp
  outputs_sub _ _ _ _ := by
    rw [L.outputs_eq]
    trivial

omit [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)] in
/-- Fixing an empty set of variables first changes nothing. -/
theorem fix_empty_mul {V : Type u} {Val : V → Type u} {B : Set V} (hB : ∀ y, y ∉ B)
    (b : Setting Val B) (p : PartialSetting Val) : fix B b * p = p := by
  apply PartialSetting.ext
  intro y
  rw [PartialSetting.mul_apply, fix_of_not_mem _ (hB y)]
  cases p y <;> rfl

/-- **A sufficient condition for counterfactual abstraction** (our addition, not in the paper).
Suppose a map `ρ` on noise values carries the low-level noise distribution to the high-level one,
and for every noise value `u` the alignment is a constructive abstraction (Definition 24) from the
low-level world `u` to the high-level world `ρ u`. Then the alignment is a counterfactual
abstraction. The point is that all worlds of a counterfactual query share one noise sample, and
`ρ` moves that shared sample from one level to the other. -/
theorem isCounterfactual_of_worlds (A : CellAlignment ValL ValH) (L : FCM ValL) (H : FCM ValH)
    (ρ : L.Noise → H.Noise) (hρ : L.noise.map ρ = H.noise)
    (hw : ∀ u, (A.worldAlignment L H u (ρ u)).IsConstructive) : IsCounterfactual A L H := by
  intro m S Y s
  unfold FCM.cfChannel
  rw [← hρ, PMF.map_comp, PMF.map_comp]
  congr 1
  funext u j X
  have hS : S j ⊆ (H.world (ρ u)).inputsᶜ := by
    rw [H.inputs_eq]
    simp
  have hX : X.val ∈ (H.world (ρ u)).outputs := by
    rw [H.outputs_eq]
    trivial
  have hemptyL : ∀ y, y ∉ (A.worldAlignment L H u (ρ u)).cellSet (H.world (ρ u)).inputs := by
    rw [H.inputs_eq]
    rintro y ⟨Z, hZ, -⟩
    exact hZ
  have hemptyH : ∀ X, X ∉ (H.world (ρ u)).inputs := by
    rw [H.inputs_eq]
    exact fun _ h ↦ h
  have hc := (hw u).commutes_at hS (fun y ↦ absurd y.property (hemptyL y)) (s j) hX
  rw [fix_empty_mul hemptyL, fix_empty_mul hemptyH] at hc
  exact hc

end Abstraction

end CompositionalAbstraction.Causal
