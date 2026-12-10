import LeanInterp.CompositionalAbstraction.Free.MechanismCD
import LeanInterp.CompositionalAbstraction.Free.DiagramInterp

/-!
# Mechanism-level causal abstraction (Definition 50, Theorem 51, Lemma 52)

A constructive abstraction `(π, τ)` is **mechanism-level** when it lifts to the mechanisms: each
high-level box `c_X` has a low-level diagram `π^S(c_X)` that implements it, and `τ` commutes with
the boxes (Equation (51)):

  `τ_X ∘ [π^S(c_X)]_L = [c_X]_H ∘ τ_{Pa(X)}`.

Theorem 51 says that this happens exactly when the partition is structurally well-behaved
(Definition 50): simple for `Cart(S)`, extra-simple for `Markov(S)`, and extra-simple and full
for `CD(S)`.

## Encoding

We work in the semantics category `Type`, with deterministic models (`FreeCart.TypeModel`).

* `FreeCart.TypeModel.Solves M T r`: the total setting `r` solves the model `M` opened at `T`.
  Every non-input variable outside `T` takes the value of its mechanism at its parents. Solutions
  exist (`TypeModel.solve`) and are fixed by their values on the inputs and on `T`
  (`Solves.eq_of_agree`), since the graph is acyclic.
* `Partition.IsConstructive τ`: **Definition 24** in solution form. For every set `T` of high-level
  variables, `τ` sends each solution of the low-level model opened at `π(T)` to a solution of the
  high-level model opened at `T`. Since solutions are unique, this says
  `τ ∘ L_{Do(π(T) = p)} = H_{Do(T = τ(p))} ∘ τ` on every variable (`IsConstructive.tau_solve`).
  It asks the equation on all variables rather than on outputs only; the two agree when every
  high-level non-input is an output, as Theorem 51 assumes.
* `Partition.IsNatural F τ`: **Equation (51)** for the box images `F`.
* `Partition.IsLocallyNatural τ`: Equation (51) read on solutions, with no diagram: `τ` sends each
  solution of the low-level model opened at `π(Pa(X))` to a value of `X` that obeys `c_X`.

## Main results

* `IsConstructive.isLocallyNatural`, `isNatural_of_isLocallyNatural`,
  `isConstructive_of_isNatural`: the three conditions are equivalent for a simple `π`, with any
  box images that are normalised network diagrams.
* `canonicalBoxes`: a simple `π` has box images `π^S(c_X)`, the normalised network diagrams of
  Remark 56.
* `theorem51`: Theorem 51, (1) ⇔ (2), in `Cart(S)` and `Markov(S)`.
* `IsMechanismLevel.isConstructive_isWellBehaved`, `mechanismLevel_cd_of_isStronglyFull`: the
  `CD(S)` case, where (1) implies (2) and (3), (2) and (3) are equivalent, and (2) gives (1) under
  strong fullness. The paper's proof of (2) ⇒ (1) uses Proposition 67, whose `CD(S)` sufficiency
  fails (finding 6 of STATUS.md).
* `lemma52`: Lemma 52, with the box images assumed to be normalised network diagrams.

Universal properties are not used: the free structure categories are the term model of
`Free/Diagram.lean`, and the semantics of a diagram is `Diagram.interp`.
-/

namespace CompositionalAbstraction.Free

open Relation

universe u

namespace FreeCart.TypeModel

variable {S : CausalSignature.{u}} (M : TypeModel S)

/-- A total setting `r` **solves the model opened at `T`**: every non-input variable outside `T`
takes the value of its mechanism at the values of its parents. The inputs and `T` are free. -/
def Solves (T : Set S.Var) (r : ∀ V, M.Val V) : Prop :=
  ∀ V (hV : ¬ S.IsInput V), V ∉ T → r V = M.mech V hV fun j ↦ r (S.parents V)[j]

variable {M}

/-- A solution of the model opened at `T` is a solution of the model opened at any larger set. -/
theorem Solves.mono {T T' : Set S.Var} (h : T ⊆ T') {r : ∀ V, M.Val V} (hr : M.Solves T r) :
    M.Solves T' r :=
  fun V hV hVT ↦ hr V hV fun h' ↦ hVT (h h')

/-- **Solutions are unique.** In an acyclic model, two solutions of the model opened at `T` that
agree on the inputs and on `T` agree everywhere. -/
theorem Solves.eq_of_agree (hS : S.IsAcyclic) {T : Set S.Var} {r r' : ∀ V, M.Val V}
    (hr : M.Solves T r) (hr' : M.Solves T r') (h : ∀ V, S.IsInput V ∨ V ∈ T → r V = r' V) :
    r = r' := by
  funext V
  induction V using hS.induction with
  | h V ih =>
    by_cases hV : S.IsInput V ∨ V ∈ T
    · exact h V hV
    · rw [not_or] at hV
      rw [hr V hV.1 hV.2, hr' V hV.1 hV.2]
      congr 1
      funext j
      exact ih _ ⟨List.getElem_mem j.isLt, hV.1⟩

open Classical in
/-- **The solution** of the model opened at `T`, from values `x` on the inputs and on `T`: run
the mechanisms in the order of the acyclic graph. -/
noncomputable def solve (hS : S.IsAcyclic) (T : Set S.Var)
    (x : ∀ V, S.IsInput V ∨ V ∈ T → M.Val V) : ∀ V, M.Val V :=
  hS.fix fun V ih ↦
    if h : S.IsInput V ∨ V ∈ T then x V h
    else M.mech V (fun hV ↦ h (Or.inl hV)) fun j ↦
      ih _ ⟨List.getElem_mem j.isLt, fun hV ↦ h (Or.inl hV)⟩

open Classical in
/-- The unfolding equation of `solve`. -/
theorem solve_eq (hS : S.IsAcyclic) (T : Set S.Var) (x : ∀ V, S.IsInput V ∨ V ∈ T → M.Val V)
    (V : S.Var) : solve hS T x V =
      if h : S.IsInput V ∨ V ∈ T then x V h
      else M.mech V (fun hV ↦ h (Or.inl hV)) fun j ↦ solve hS T x (S.parents V)[j] := by
  unfold solve
  exact WellFounded.fix_eq (C := fun V ↦ M.Val V) hS _ V

/-- The solution takes the given values on the inputs and on `T`. -/
theorem solve_of_mem (hS : S.IsAcyclic) {T : Set S.Var} (x : ∀ V, S.IsInput V ∨ V ∈ T → M.Val V)
    {V : S.Var} (h : S.IsInput V ∨ V ∈ T) : solve hS T x V = x V h := by
  rw [solve_eq]
  simp [h]

/-- The solution solves the model opened at `T`. -/
theorem solve_solves (hS : S.IsAcyclic) (T : Set S.Var) (x : ∀ V, S.IsInput V ∨ V ∈ T → M.Val V) :
    M.Solves T (solve hS T x) := by
  intro V hV hVT
  have h : ¬ (S.IsInput V ∨ V ∈ T) := by rintro (h | h) <;> contradiction
  rw [solve_eq]
  simp [h]

/-- **Every setting of a set `A` extends to a solution** of the model opened at `A`, provided
every input has a value. This is where Theorem 51 uses its assumption that each low-level input
has a normalised state. -/
theorem exists_solves (hS : S.IsAcyclic) (hinh : ∀ V, S.IsInput V → Nonempty (M.Val V))
    {A : Set S.Var} (u : ∀ a : A, M.Val a) :
    ∃ r, M.Solves A r ∧ ∀ a : A, r a = u a := by
  classical
  let x : ∀ V, S.IsInput V ∨ V ∈ A → M.Val V := fun V h ↦
    if hA : V ∈ A then u ⟨V, hA⟩ else (hinh V (h.resolve_right hA)).some
  refine ⟨solve hS A x, solve_solves hS A x, fun a ↦ ?_⟩
  rw [solve_of_mem hS x (Or.inr a.property)]
  simp [x, a.property]

end FreeCart.TypeModel

namespace Partition

variable {L H : OpenSignature.{u}} {π : Partition L H}
  {ML : FreeCart.TypeModel L.toCausalSignature} {MH : FreeCart.TypeModel H.toCausalSignature}

variable (π ML MH) in
/-- The components of `τ` (Definition 19): a map `τ_X` from the values of the cell `π(X)` to the
values of `X`, for each high-level variable `X`. -/
abbrev TauMap : Type u := ∀ X : H.Var, (∀ v : π.cells {X}, ML.Val v) → MH.Val X

/-- `τ` applied to a total low-level setting: read each cell with its component. -/
def tauSetting (τ : TauMap π ML MH) (r : ∀ v, ML.Val v) : ∀ X, MH.Val X :=
  fun X ↦ τ X fun v ↦ r v

/-- **Definition 24 (constructive abstraction), in solution form.** For every set `T` of
high-level variables, `τ` sends each solution of the low-level model opened at `π(T)` to a
solution of the high-level model opened at `T`. -/
def IsConstructive (τ : TauMap π ML MH) : Prop :=
  ∀ (T : Set H.Var) (r : ∀ v, ML.Val v), ML.Solves (π.cells T) r → MH.Solves T (tauSetting τ r)

/-- **Definition 24 as an equation of runs.** Under a constructive abstraction, `τ` of the low
run of the model opened at `π(T)` is the high run of the model opened at `T`, started from `τ`
of the low inputs and of the low values on `π(T)`. -/
theorem IsConstructive.tau_solve {τ : TauMap π ML MH} (hc : IsConstructive τ) (T : Set H.Var)
    (x : ∀ v, L.IsInput v ∨ v ∈ π.cells T → ML.Val v) :
    tauSetting τ (ML.solve L.acyclic _ x) =
      MH.solve H.acyclic T fun X _ ↦ tauSetting τ (ML.solve L.acyclic _ x) X :=
  FreeCart.TypeModel.Solves.eq_of_agree H.acyclic
    (hc T _ (FreeCart.TypeModel.solve_solves _ _ x))
    (FreeCart.TypeModel.solve_solves _ _ _)
    fun _ h ↦ by rw [FreeCart.TypeModel.solve_of_mem H.acyclic _ h]

/-- The values of the parents of `X` under `τ`, from low-level values `u` on `π(Pa(X))`. -/
def parentArgs (τ : TauMap π ML MH) {X : H.Var} (u : ∀ a : π.cells (H.parentSet X), ML.Val a)
    (j : Fin (H.parents X).length) : MH.Val (H.parents X)[j] :=
  τ _ fun v ↦ u ⟨v.val, (H.parents X)[j], List.getElem_mem j.isLt,
    mem_cellSet_singleton.1 v.property⟩

/-- **Equation (51), naturality of `τ` on the boxes.** For each non-input `X`, running the box
image `π^S(c_X)` and then `τ_X` equals applying `τ` to the parents and then `c_X`. -/
def IsNatural (F : BoxMap L.toCausalSignature H.toCausalSignature π.cell) (τ : TauMap π ML MH) :
    Prop :=
  ∀ X (hX : ¬ H.IsInput X) (u : ∀ a : π.cells (H.parentSet X), ML.Val a),
    τ X ((F X hX).interp ML u) = MH.mech X hX (parentArgs τ u)

/-- **Equation (51) on solutions.** For each non-input `X`, `τ` sends every solution of the
low-level model opened at `π(Pa(X))` to a value of `X` that `c_X` computes from `τ` of the
parents. This form needs no box images. -/
def IsLocallyNatural (τ : TauMap π ML MH) : Prop :=
  ∀ X (hX : ¬ H.IsInput X) (r : ∀ v, ML.Val v), ML.Solves (π.cells (H.parentSet X)) r →
    tauSetting τ r X = MH.mech X hX fun j ↦ tauSetting τ r (H.parents X)[j]

/-- A constructive abstraction is natural on solutions: open the high-level model at the parents
of `X`. -/
theorem IsConstructive.isLocallyNatural {τ : TauMap π ML MH} (hc : IsConstructive τ) :
    IsLocallyNatural τ :=
  fun X hX r hr ↦ hc (H.parentSet X) r hr X hX (H.not_mem_parentSet_self hX)

/-- A total setting that solves the low-level model outside `A` is a fixed point of the boxes of
any diagram whose boxes avoid `A`. -/
theorem isFixedPoint_of_solves {A B : Set L.Var} {D : Diagram L.toCausalSignature A B}
    {T : Set L.Var} {r : ∀ v, ML.Val v} (hr : ML.Solves T r) (hD : ∀ n, D.label n ∉ T) :
    D.IsFixedPoint ML r :=
  fun n ↦ hr _ (D.label_box n) (hD n)

/-- **Naturality on solutions gives Equation (51)** for any box images that are normalised
network diagrams, if every low-level input has a value. Extend the values on `π(Pa(X))` to a
solution; the box image computes that solution, since its boxes avoid `π(Pa(X))`. -/
theorem isNatural_of_isLocallyNatural {F : BoxMap L.toCausalSignature H.toCausalSignature π.cell}
    (hF : π.IsNormalisedNetworkMap F) (hinh : ∀ v, L.IsInput v → Nonempty (ML.Val v))
    {τ : TauMap π ML MH} (hl : IsLocallyNatural τ) : IsNatural F τ := by
  intro X hX u
  obtain ⟨r, hr, hru⟩ := FreeCart.TypeModel.exists_solves L.acyclic hinh u
  have hu : u = fun a : π.cells (H.parentSet X) ↦ r a.val := funext fun a ↦ (hru a).symm
  subst hu
  have hfix := isFixedPoint_of_solves hr (hF X hX).1.2
  have hint : (F X hX).interp ML (fun a ↦ r a) = fun b : π.cells {X} ↦ r b.val :=
    funext ((F X hX).interp_eq_of_isFixedPoint ML r hfix)
  rw [hint]
  exact hl X hX r hr

/-- **Equation (51) gives a constructive abstraction** when `π` is simple and the box images are
normalised network diagrams (Theorem 51, (3) ⇒ (2)). The boxes of `π^S(c_X)` lie in `α(X)`, which
misses `π(T)` when `X ∉ T`, so a low-level solution is a fixed point of them. -/
theorem isConstructive_of_isNatural {F : BoxMap L.toCausalSignature H.toCausalSignature π.cell}
    (hF : π.IsNormalisedNetworkMap F) (hs : π.IsSimple) {τ : TauMap π ML MH}
    (hn : IsNatural F τ) : IsConstructive τ := by
  intro T r hr X hX hXT
  have hfix : (F X hX).IsFixedPoint ML r := by
    refine isFixedPoint_of_solves hr fun k ⟨Y, hY, hkY⟩ ↦ ?_
    have hXY : X ≠ Y := by rintro rfl; exact hXT hY
    exact Set.disjoint_left.1 (hs X Y hXY) (label_mem_alpha hF hX k)
      (mem_cellSet_singleton.2 hkY)
  have hint : (F X hX).interp ML (fun a ↦ r a) = fun b : π.cells {X} ↦ r b.val :=
    funext ((F X hX).interp_eq_of_isFixedPoint ML r hfix)
  have := hn X hX fun a ↦ r a.val
  rw [hint] at this
  exact this

/-- For a simple `π` and box images that are normalised network diagrams, constructive
abstraction and Equation (51) are equivalent (Theorem 51, (2) ⇔ (3)). -/
theorem isConstructive_iff_isNatural {F : BoxMap L.toCausalSignature H.toCausalSignature π.cell}
    (hF : π.IsNormalisedNetworkMap F) (hs : π.IsSimple)
    (hinh : ∀ v, L.IsInput v → Nonempty (ML.Val v)) (τ : TauMap π ML MH) :
    IsConstructive τ ↔ IsNatural F τ :=
  ⟨fun hc ↦ isNatural_of_isLocallyNatural hF hinh hc.isLocallyNatural,
    isConstructive_of_isNatural hF hs⟩

/-! ## Box images of a simple partition (Remark 56) -/

/-- Under a simple `π`, no low-level input lies in `α(X)` for a non-input `X` (Equation (63)):
the input lies in the cell of a high-level input, which is not `X`. -/
theorem not_input_of_mem_alpha_of_isSimple (hs : π.IsSimple) {X : H.Var} (hX : ¬ H.IsInput X)
    {v : L.Var} (hv : v ∈ π.alpha X) : ¬ L.IsInput v := by
  intro hvin
  obtain ⟨Y, hY, hvY⟩ := (π.input_iff v).1 hvin
  have hXY : X ≠ Y := by rintro rfl; exact hX hY
  exact Set.disjoint_left.1 (hs X Y hXY) hv (mem_cellSet_singleton.2 hvY)

/-- **The box images of a simple partition** (Remark 56, Equation (62)): `π^S(c_X)` is the
normalised network diagram `π(Pa(X)) → π(X)`. It is unique up to isomorphism (Lemma 66 (3)). -/
noncomputable def canonicalBoxes (hs : π.IsSimple) :
    BoxMap L.toCausalSignature H.toCausalSignature π.cell :=
  fun _ hX ↦ Diagram.net L.acyclic fun _ hv ↦ not_input_of_mem_alpha_of_isSimple hs hX hv

/-- The box images of a simple partition are normalised network diagrams. -/
theorem canonicalBoxes_isNormalisedNetworkMap (hs : π.IsSimple) :
    π.IsNormalisedNetworkMap (canonicalBoxes hs) :=
  fun _ _ ↦ ⟨Diagram.net_isNetwork _ _, Diagram.net_isNormalised _ _⟩

/-! ## Definition 50 -/

/-- The three choices of free structure category in Definition 50. -/
inductive StructureKind
  /-- The free Cartesian category `Cart(S)`: deterministic boxes. -/
  | cart
  /-- The free Markov category `Markov(S)`: boxes are channels. -/
  | markov
  /-- The free cd-category `CD(S)`. -/
  | cd

/-- **Definition 50, for partitions.** `π` is structurally well-behaved when it is simple for
`Cart(S)`, extra-simple for `Markov(S)`, and extra-simple and full for `CD(S)`. The conditions on
inputs, outputs and disjointness are part of `Partition`. -/
def IsWellBehaved (π : Partition L H) : StructureKind → Prop
  | .cart => π.IsSimple
  | .markov => π.IsExtraSimple
  | .cd => π.IsExtraSimple ∧ π.IsFull

/-- **Definition 50, for functors.** `π^S` is structurally well-behaved when each box image is a
normalised network diagram and the partition it induces is structurally well-behaved. -/
def IsFunctorWellBehaved (k : StructureKind)
    (F : BoxMap L.toCausalSignature H.toCausalSignature π.cell) : Prop :=
  π.IsNormalisedNetworkMap F ∧ π.IsWellBehaved k

/-- Equation (52) for all Do-queries, in the structure category of kind `k`. -/
def Square (k : StructureKind) (F : BoxMap L.toCausalSignature H.toCausalSignature π.cell) :
    Prop :=
  match k with
  | .cart => π.SquareCart F
  | .markov => π.SquareMarkov F
  | .cd => π.SquareCD F

/-- A structurally well-behaved partition is simple, in each case. -/
theorem IsWellBehaved.isSimple {k : StructureKind} (h : π.IsWellBehaved k) : π.IsSimple := by
  cases k with
  | cart => exact h
  | markov => exact IsExtraSimple.isSimple h
  | cd => exact IsExtraSimple.isSimple h.1

/-- **Proposition 67, packaged with Definition 50.** For box images that are normalised network
diagrams, and with every high-level non-input an output, Equation (52) implies that `π` is
structurally well-behaved, in each case. -/
theorem isWellBehaved_of_square {k : StructureKind}
    {F : BoxMap L.toCausalSignature H.toCausalSignature π.cell}
    (hF : π.IsNormalisedNetworkMap F) (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X)
    (h : π.Square k F) : π.IsWellBehaved k := by
  cases k with
  | cart => exact isSimple_of_square_cart hF hout h
  | markov => exact isExtraSimple_of_square_markov hF hout h
  | cd => exact ⟨isExtraSimple_of_square_cd hF hout h, isFull_of_square_cd hout h⟩

/-! ## Theorem 51 -/

/-- **A mechanism-level causal abstraction** `(π, π^S, τ)` (Theorem 51 (1)): box images that are
normalised network diagrams, Equation (52) for all Do-queries in the structure category of kind
`k`, Equation (51), and a constructive abstraction `(π, τ)`. -/
def IsMechanismLevel (k : StructureKind)
    (F : BoxMap L.toCausalSignature H.toCausalSignature π.cell) (τ : TauMap π ML MH) : Prop :=
  π.IsNormalisedNetworkMap F ∧ π.Square k F ∧ IsNatural F τ ∧ IsConstructive τ

/-- (1) ⇒ (2) of Theorem 51, in every case. -/
theorem IsMechanismLevel.isConstructive_isWellBehaved {k : StructureKind}
    {F : BoxMap L.toCausalSignature H.toCausalSignature π.cell} {τ : TauMap π ML MH}
    (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X) (h : IsMechanismLevel k F τ) :
    IsConstructive τ ∧ π.IsWellBehaved k :=
  ⟨h.2.2.2, isWellBehaved_of_square h.1 hout h.2.1⟩

/-- (2) ⇔ (3) of Theorem 51, in every case: a constructive abstraction with a structurally
well-behaved partition is the same as a structurally well-behaved `π^S` with Equation (51). -/
theorem isConstructive_isWellBehaved_iff (k : StructureKind)
    (hinh : ∀ v, L.IsInput v → Nonempty (ML.Val v)) (τ : TauMap π ML MH) :
    (IsConstructive τ ∧ π.IsWellBehaved k) ↔
      ∃ F, IsFunctorWellBehaved k F ∧ IsNatural F τ := by
  constructor
  · rintro ⟨hc, hw⟩
    have hF := canonicalBoxes_isNormalisedNetworkMap hw.isSimple
    exact ⟨_, ⟨hF, hw⟩, isNatural_of_isLocallyNatural hF hinh hc.isLocallyNatural⟩
  · rintro ⟨F, ⟨hF, hw⟩, hn⟩
    exact ⟨isConstructive_of_isNatural hF hw.isSimple hn, hw⟩

/-- **Theorem 51, `Cart(S)` and `Markov(S)`**, in `Type`. Let every high-level non-input be an
output and every low-level input have a value. Then a constructive abstraction `(π, τ)` extends to
a mechanism-level one exactly when `π` is simple (for `Cart(S)`) or extra-simple (for
`Markov(S)`). Together with `isConstructive_isWellBehaved_iff` this gives (1) ⇔ (2) ⇔ (3). -/
theorem theorem51 (k : StructureKind) (hk : k ≠ .cd) (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X)
    (hinh : ∀ v, L.IsInput v → Nonempty (ML.Val v)) (τ : TauMap π ML MH) :
    (∃ F, IsMechanismLevel k F τ) ↔ (IsConstructive τ ∧ π.IsWellBehaved k) := by
  refine ⟨fun ⟨_, h⟩ ↦ h.isConstructive_isWellBehaved hout, fun ⟨hc, hw⟩ ↦ ?_⟩
  have hF := canonicalBoxes_isNormalisedNetworkMap hw.isSimple
  refine ⟨_, hF, ?_, isNatural_of_isLocallyNatural hF hinh hc.isLocallyNatural, hc⟩
  cases k with
  | cart => exact square_cart_of_isSimple hF hw
  | markov => exact square_markov_of_isExtraSimple hF hw
  | cd => exact absurd rfl hk

/-- **Theorem 51, `CD(S)`, corrected.** A constructive abstraction whose partition is
extra-simple and strongly full is mechanism-level in `CD(S)`. The paper asks only for
extra-simple and full. Its proof goes through Proposition 67, whose `CD(S)` sufficiency fails
(finding 6). We have not machine-checked that this implication itself fails under fullness. -/
theorem mechanismLevel_cd_of_isStronglyFull (hinh : ∀ v, L.IsInput v → Nonempty (ML.Val v))
    {τ : TauMap π ML MH} (hc : IsConstructive τ) (hes : π.IsExtraSimple)
    (hsf : π.IsStronglyFull) : ∃ F, IsMechanismLevel .cd F τ := by
  have hF := canonicalBoxes_isNormalisedNetworkMap hes.isSimple
  exact ⟨_, hF, square_cd_of hF hes hsf,
    isNatural_of_isLocallyNatural hF hinh hc.isLocallyNatural, hc⟩

/-! ## Lemma 52 -/

/-- If the box images are normalised network diagrams and every high-level non-input is an
output, then `π^S(D_H)` being a network diagram forces `π` to be extra-simple. Here
`D_H = |(V_out | V_in, Do(∅))|_H` is the network diagram of the whole high-level model. -/
theorem isExtraSimple_of_subst_isNetwork
    {F : BoxMap L.toCausalSignature H.toCausalSignature π.cell}
    (hF : π.IsNormalisedNetworkMap F) (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X)
    (h : ((H.doDiagram ∅ {X | H.IsOutput X}).subst F).IsNetwork) : π.IsExtraSimple := by
  intro X Y hXY
  rw [Set.disjoint_left]
  intro v hvX hvY
  by_cases hX : H.IsInput X
  · have hv := mem_cellSet_singleton.1 (alpha_subset_of_input hX hvX)
    by_cases hY : H.IsInput Y
    · have hv' := mem_cellSet_singleton.1 (alpha_subset_of_input hY hvY)
      rw [hv] at hv'
      exact hXY (Option.some_injective _ hv')
    · exact not_input_of_mem_alpha hF hY hvY ((π.input_iff v).2 ⟨X, hX, hv⟩)
  by_cases hY : H.IsInput Y
  · exact not_input_of_mem_alpha hF hX hvX
      ((π.input_iff v).2 ⟨Y, hY, mem_cellSet_singleton.1 (alpha_subset_of_input hY hvY)⟩)
  have hXA : X ∉ H.inputSet ∪ ∅ := by rintro (h | h) <;> [exact hX h; exact h]
  have hYA : Y ∉ H.inputSet ∪ ∅ := by rintro (h | h) <;> [exact hY h; exact h]
  obtain ⟨k, -, -, -, hk, -⟩ :=
    exists_subst_node_of_alpha (F := F) (O := {X | H.IsOutput X}) hXA (hout X hX) hvX
  obtain ⟨k', -, -, -, hk', -⟩ :=
    exists_subst_node_of_alpha (F := F) (O := {X | H.IsOutput X}) hYA (hout Y hY) hvY
  have hpp := h.1 (hk.trans hk'.symm)
  have := congrArg (fun p : ((H.doDiagram ∅ {X | H.IsOutput X}).subst F).Node ↦ p.1.val) hpp
  exact hXY this

/-- **Lemma 52**, for box images that are normalised network diagrams. With every high-level
non-input an output, `π` is extra-simple (so `π^S` is structurally well-behaved for
`Markov(S)`) iff `π^S(D_H)` is a network diagram. The paper also derives, in the converse
direction, that each box image is a normalised network diagram in `Markov(S)`; we assume it. -/
theorem lemma52 {F : BoxMap L.toCausalSignature H.toCausalSignature π.cell}
    (hF : π.IsNormalisedNetworkMap F) (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X) :
    IsFunctorWellBehaved .markov F ↔
      ((H.doDiagram ∅ {X | H.IsOutput X}).subst F).IsNetwork :=
  ⟨fun h ↦ subst_isNetwork hF h.2 _ (H.doDiagram_isNetwork _ _),
    fun h ↦ ⟨hF, isExtraSimple_of_subst_isNetwork hF hout h⟩⟩

/-! ## Criteria for Definition 49 -/

/-- If every low-level edge into the cell of a non-input `X` comes from `π(Pa(X))`, then `α(X)`
is just the cell `π(X)`. -/
theorem alpha_subset_cells_of_parents {X : H.Var}
    (h : ∀ v ∈ π.cells {X}, ∀ w, L.Edge w v → w ∈ π.cells (H.parentSet X)) :
    π.alpha X ⊆ π.cells {X} := by
  rintro z ⟨x, hx, hp, -⟩
  rcases hp.cases_tail with rfl | ⟨c, -, hcA, hcx⟩
  · exact hx
  · exact absurd (h x hx c hcx) hcA

/-- **A criterion for extra-simplicity.** If every low-level edge into the cell of each non-input
`X` comes from `π(Pa(X))`, then every `α(X)` is the cell `π(X)`, and `π` is extra-simple. -/
theorem isExtraSimple_of_parents
    (h : ∀ X, ¬ H.IsInput X → ∀ v ∈ π.cells {X}, ∀ w, L.Edge w v → w ∈ π.cells (H.parentSet X)) :
    π.IsExtraSimple := by
  have key : ∀ Z, π.alpha Z ⊆ π.cells {Z} := fun Z ↦ by
    by_cases hZ : H.IsInput Z
    · exact alpha_subset_of_input hZ
    · exact alpha_subset_cells_of_parents (h Z hZ)
  intro X Y hXY
  refine Set.disjoint_left.2 fun v hX hY ↦ hXY ?_
  exact Option.some_injective _
    ((mem_cellSet_singleton.1 (key X hX)).symm.trans (mem_cellSet_singleton.1 (key Y hY)))

/-- **A criterion for strong fullness.** If each low-level variable in the cell of a non-input
parent `Y` of a non-input `X` has an edge into `π(X)`, then `π` is strongly full. -/
theorem isStronglyFull_of_edges
    (h : ∀ X, ¬ H.IsInput X → ∀ Y ∈ H.parentSet X, ¬ H.IsInput Y → ∀ v ∈ π.cells {Y},
      ∃ z ∈ π.cells {X}, L.Edge v z) : π.IsStronglyFull := by
  intro X hX Y hY hYin v hv
  obtain ⟨z, hz, hvz⟩ := h X hX Y hY hYin v hv
  exact ⟨z, hvz, π.cells_subset_alpha X hz⟩

end Partition

end CompositionalAbstraction.Free
