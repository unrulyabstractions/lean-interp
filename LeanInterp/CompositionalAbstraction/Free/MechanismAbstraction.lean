import LeanInterp.CompositionalAbstraction.Free.Partition
import LeanInterp.CompositionalAbstraction.Free.DiagramInterp

/-!
# Constructive abstraction and naturality on the boxes (Section 6.2, Theorem 51 (2) ⇔ (3))

A constructive abstraction `(π, τ)` is **mechanism-level** when it lifts to the mechanisms: each
high-level box `c_X` has a low-level diagram `π^S(c_X)` that implements it, and `τ` commutes with
the boxes (Equation (51)):

  `τ_X ∘ [π^S(c_X)]_L = [c_X]_H ∘ τ_{Pa(X)}`.

This file relates Definition 24 to Equation (51), in the semantics category `Type`. Definition 50,
Theorem 51 and Lemma 52 themselves are in `Free/Theorem51.lean`.

## Encoding

We work with deterministic models (`FreeCart.TypeModel`).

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

end Partition

end CompositionalAbstraction.Free
