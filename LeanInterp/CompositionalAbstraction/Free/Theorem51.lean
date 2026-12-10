import LeanInterp.CompositionalAbstraction.Free.MechanismAbstraction
import LeanInterp.CompositionalAbstraction.Free.MechanismCD

/-!
# Mechanism-level causal abstraction (Definition 50, Theorem 51, Lemma 52)

A constructive abstraction `(π, τ)` is **mechanism-level** when it lifts to the mechanisms: there
are box images `π^S(c_X)`, the square of diagrams (52) commutes for every Do-query, and `τ`
commutes with the boxes (51). Theorem 51 says that this happens exactly when the partition is
structurally well-behaved (Definition 50): simple for `Cart(S)`, extra-simple for `Markov(S)`, and
extra-simple and full for `CD(S)`.

We prove Theorem 51 in `Type`, for deterministic models, in this form.

* `Cart(S)` and `Markov(S)`: (1) ⇔ (2) ⇔ (3), as stated (`theorem51`,
  `isConstructive_isWellBehaved_iff`).
* `CD(S)`: (1) ⇒ (2) and (2) ⇔ (3) hold. (2) ⇒ (1) fails, because Proposition 67 fails in
  `CD(S)`. `Examples/FullNotEnough.lean` gives a counterexample that meets every hypothesis of
  the theorem. With box-fullness in place of fullness, (1) ⇔ (2) holds
  (`theorem51_cd`).

Our definition of a mechanism-level abstraction (`IsMechanismLevel`) follows the paper: it asks
for Equation (52), Equation (51) and Definition 24, and nothing of the box images. The paper
derives from Equation (52) that the box images are normalised network diagrams. We derive this
for `CD(S)` (`IsMechanismLevel.isNormalisedNetworkMap`) and, up to pruning, for `Markov(S)`
(`IsMechanismLevel.isPrunedNetworkMap`). The paper makes no such claim for `Cart(S)`.

## Main declarations

* `Partition.StructureKind`, `IsWellBehaved`, `IsFunctorWellBehaved`, `Square`: Definition 50.
* `Partition.IsMechanismLevel`: Theorem 51 (1).
* `Partition.theorem51`, `Partition.theorem51_cd`: Theorem 51.
* `Partition.lemma52`, `Partition.lemma52_markov`: Lemma 52.
-/

namespace CompositionalAbstraction.Free

open Relation

universe u

namespace Partition

variable {L H : OpenSignature.{u}} {π : Partition L H}
  {ML : FreeCart.TypeModel L.toCausalSignature} {MH : FreeCart.TypeModel H.toCausalSignature}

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
normalised network diagram and the partition it induces is structurally well-behaved. We ask for
normalised network diagrams up to isomorphism in every case. For `Markov(S)` the paper's condition
holds up to pruning, which is weaker (`IsPrunedNetworkMap`, used in `lemma52_markov`). -/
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

/-- **Proposition 67, necessity, packaged with Definition 50.** With every high-level non-input
an output, Equation (52) implies that `π` is structurally well-behaved, in each case, for any box
images. -/
theorem isWellBehaved_of_square {k : StructureKind}
    {F : BoxMap L.toCausalSignature H.toCausalSignature π.cell}
    (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X) (h : π.Square k F) : π.IsWellBehaved k := by
  cases k with
  | cart => exact isSimple_of_square_cart hout h
  | markov => exact isExtraSimple_of_square_markov hout h
  | cd => exact ⟨isExtraSimple_of_square_cd hout h, isFull_of_square_cd hout h⟩

/-! ## Theorem 51 -/

/-- **A mechanism-level causal abstraction** `(π, π^S, τ)` (Theorem 51 (1), Section 6.2): box
images `F` such that Equation (52) holds for all Do-queries in the structure category of kind
`k`, Equation (51) holds, and `(π, τ)` is a constructive abstraction. As in the paper, nothing is
asked of the box images: that they are normalised network diagrams follows from Equation (52). -/
def IsMechanismLevel (k : StructureKind)
    (F : BoxMap L.toCausalSignature H.toCausalSignature π.cell) (τ : TauMap π ML MH) : Prop :=
  π.Square k F ∧ IsNatural F τ ∧ IsConstructive τ

variable {F : BoxMap L.toCausalSignature H.toCausalSignature π.cell} {τ : TauMap π ML MH}

/-- (1) ⇒ (2) of Theorem 51, in every case. -/
theorem IsMechanismLevel.isConstructive_isWellBehaved {k : StructureKind}
    (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X) (h : IsMechanismLevel k F τ) :
    IsConstructive τ ∧ π.IsWellBehaved k :=
  ⟨h.2.2, isWellBehaved_of_square hout h.1⟩

/-- **The box images of a mechanism-level abstraction in `CD(S)` are normalised network diagrams**
(Proposition 67, as the paper derives it). -/
theorem IsMechanismLevel.isNormalisedNetworkMap (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X)
    (h : IsMechanismLevel .cd F τ) : π.IsNormalisedNetworkMap F :=
  isNormalisedNetworkMap_of_square_cd hout h.1

/-- **The box images of a mechanism-level abstraction in `Markov(S)` are normalised network
diagrams in `Markov(S)`**, that is up to pruning (Proposition 67, as the paper derives it). -/
theorem IsMechanismLevel.isPrunedNetworkMap (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X)
    (h : IsMechanismLevel .markov F τ) : π.IsPrunedNetworkMap F :=
  isPrunedNetworkMap_of_square_markov hout h.1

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

/-- **The canonical box images give a mechanism-level abstraction** in `Cart(S)` and `Markov(S)`,
for a constructive abstraction with a structurally well-behaved partition. The box images are
the normalised network diagrams of Remark 56 (`canonicalBoxes`). -/
theorem isMechanismLevel_canonicalBoxes {k : StructureKind} (hk : k ≠ .cd)
    (hinh : ∀ v, L.IsInput v → Nonempty (ML.Val v)) (hc : IsConstructive τ)
    (hw : π.IsWellBehaved k) : IsMechanismLevel k (canonicalBoxes hw.isSimple) τ := by
  have hF := canonicalBoxes_isNormalisedNetworkMap hw.isSimple
  refine ⟨?_, isNatural_of_isLocallyNatural hF hinh hc.isLocallyNatural, hc⟩
  cases k with
  | cart => exact square_cart_of_isSimple hF hw
  | markov => exact square_markov_of_isExtraSimple hF hw
  | cd => exact absurd rfl hk

/-- **Theorem 51, `Cart(S)` and `Markov(S)`**, in `Type`. Let every high-level non-input be an
output and every low-level input have a value. Then a constructive abstraction `(π, τ)` extends to
a mechanism-level one exactly when `π` is simple (for `Cart(S)`) or extra-simple (for
`Markov(S)`). Together with `isConstructive_isWellBehaved_iff` this gives (1) ⇔ (2) ⇔ (3). -/
theorem theorem51 (k : StructureKind) (hk : k ≠ .cd) (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X)
    (hinh : ∀ v, L.IsInput v → Nonempty (ML.Val v)) (τ : TauMap π ML MH) :
    (∃ F, IsMechanismLevel k F τ) ↔ (IsConstructive τ ∧ π.IsWellBehaved k) :=
  ⟨fun ⟨_, h⟩ ↦ h.isConstructive_isWellBehaved hout,
    fun ⟨hc, hw⟩ ↦ ⟨_, isMechanismLevel_canonicalBoxes hk hinh hc hw⟩⟩

/-- **Theorem 51, `CD(S)`, corrected.** Let every high-level non-input be an output and every
low-level input have a value. Then a constructive abstraction `(π, τ)` extends to a
mechanism-level one in `CD(S)` exactly when `π` is extra-simple and box-full. The paper asks for
extra-simple and full, which is not enough (`Examples.FullNotEnough.not_theorem51_cd`). -/
theorem theorem51_cd (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X)
    (hinh : ∀ v, L.IsInput v → Nonempty (ML.Val v)) (τ : TauMap π ML MH) :
    (∃ F, IsMechanismLevel .cd F τ) ↔
      (IsConstructive τ ∧ π.IsExtraSimple ∧ π.IsBoxFull) := by
  constructor
  · rintro ⟨F, hsq, -, hc⟩
    exact ⟨hc, isExtraSimple_of_square_cd hout hsq, isBoxFull_of_square_cd hout hsq⟩
  · rintro ⟨hc, hes, hbf⟩
    have hF := canonicalBoxes_isNormalisedNetworkMap hes.isSimple
    exact ⟨_, square_cd_of_isBoxFull hF hes hbf,
      isNatural_of_isLocallyNatural hF hinh hc.isLocallyNatural, hc⟩

/-- **Theorem 51 (2) ⇒ (1) in `CD(S)`, under strong fullness.** Strong fullness implies
box-fullness, so this also follows from `theorem51_cd`, there with `hout`. -/
theorem mechanismLevel_cd_of_isStronglyFull (hinh : ∀ v, L.IsInput v → Nonempty (ML.Val v))
    (hc : IsConstructive τ) (hes : π.IsExtraSimple) (hsf : π.IsStronglyFull) :
    ∃ F, IsMechanismLevel .cd F τ := by
  have hF := canonicalBoxes_isNormalisedNetworkMap hes.isSimple
  exact ⟨_, square_cd_of hF hes hsf, isNatural_of_isLocallyNatural hF hinh hc.isLocallyNatural, hc⟩

/-! ## Lemma 52 -/

/-- A non-input `X` is not opened in the network diagram `D_H` of the whole model, so `c_X` is a
box of `D_H`. -/
theorem not_mem_inputSet_union_empty {X : H.Var} (hX : ¬ H.IsInput X) :
    X ∉ H.inputSet ∪ ∅ := by
  simpa [OpenSignature.inputSet] using hX

/-- If every high-level non-input is an output and the pruning of `π^S(D_H)` is a network
diagram, then `π` is extra-simple. Here `D_H = |(V_out | V_in, Do(∅))|_H` is the network diagram
of the whole high-level model. A low-level `v ∈ α(X) ∩ α(Y)` would have a copy in `π^S(c_X)` and
one in `π^S(c_Y)`, both with a path to an output. This holds for any box images. -/
theorem isExtraSimple_of_subst_prune_isNetwork (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X)
    (h : ((H.doDiagram ∅ {X | H.IsOutput X}).subst F).prune.IsNetwork) : π.IsExtraSimple := by
  intro X Y hXY
  by_cases hin : H.IsInput X ∨ H.IsInput Y
  · exact disjoint_alpha_of_isInput F hXY hin
  obtain ⟨hX, hY⟩ := not_or.1 hin
  rw [Set.disjoint_left]
  intro v hvX hvY
  obtain ⟨k, b, m, hm, hk, hkm⟩ := exists_subst_node_of_alpha (F := F)
    (O := {X | H.IsOutput X}) (not_mem_inputSet_union_empty hX) (hout X hX) hvX
  obtain ⟨k', b', m', hm', hk', hkm'⟩ := exists_subst_node_of_alpha (F := F)
    (O := {X | H.IsOutput X}) (not_mem_inputSet_union_empty hY) (hout Y hY) hvY
  have hpp := h.1 (a₁ := ⟨_, b, m, hm, hkm⟩) (a₂ := ⟨_, b', m', hm', hkm'⟩) (hk.trans hk'.symm)
  exact hXY (congrArg (fun p ↦ p.val.1.val) hpp)

/-- If every high-level non-input is an output and `π^S(D_H)` is a network diagram, then `π` is
extra-simple, for any box images. -/
theorem isExtraSimple_of_subst_isNetwork (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X)
    (h : ((H.doDiagram ∅ {X | H.IsOutput X}).subst F).IsNetwork) : π.IsExtraSimple :=
  isExtraSimple_of_subst_prune_isNetwork hout (Diagram.prune_isNetwork h)

/-- **Lemma 52, the box images.** If every high-level non-input is an output and the pruning of
`π^S(D_H)` is a network diagram, each box image is a normalised network diagram in `Markov(S)`.
Two copies of a box in `π^S(c_X)` with paths to outputs would stay in `π^S(D_H)`, since `X` is an
output. A box of `π^S(c_X)` for a variable of the cell of a parent `Y` would also appear in
`π^S(c_Y)`, by Lemma 66 (2). -/
theorem isPrunedNetworkMap_of_subst_prune_isNetwork (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X)
    (h : ((H.doDiagram ∅ {X | H.IsOutput X}).subst F).prune.IsNetwork) :
    π.IsPrunedNetworkMap F := by
  intro X hX
  let D := H.doDiagram ∅ {X | H.IsOutput X}
  have hXA := not_mem_inputSet_union_empty hX
  let nX := doNode (O := {X | H.IsOutput X}) hXA (hout X hX)
  have hout' : D.out ⟨X, hout X hX⟩ = Sum.inr nX := H.doDiagram_out hXA _
  change (D.img F nX).prune.IsNetwork
  -- A kept box `k` of `π^S(c_X)` is a kept box of `π^S(D_H)`, inside the image of `c_X`.
  let lift (k : (D.img F nX).prune.Node) : (D.subst F).prune.Node :=
    ⟨⟨nX, k.val⟩, Diagram.subst_reaches_of_out F D hout' k.property⟩
  refine ⟨fun k k' hkk' ↦ ?_, fun k hk ↦ ?_⟩
  · have := h.1 (a₁ := lift k) (a₂ := lift k') hkk'
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Subtype.val this)).2)
  · obtain ⟨Y, hY, hkY⟩ := hk
    have hYin : ¬ H.IsInput Y := fun hYi ↦
      (D.img F nX).label_box k.val ((π.input_iff _).2 ⟨Y, hYi, hkY⟩)
    have hXY : X ≠ Y := by rintro rfl; exact H.not_mem_parentSet_self hX hY
    obtain ⟨k'', b, m, hm, hk'', hkm⟩ := exists_subst_node_of_alpha (F := F)
      (O := {X | H.IsOutput X}) (not_mem_inputSet_union_empty hYin) (hout Y hYin)
      (π.cells_subset_alpha Y (mem_cellSet_singleton.2 hkY))
    have hpp := h.1 (a₁ := lift k) (a₂ := ⟨_, b, m, hm, hkm⟩) hk''.symm
    exact hXY (congrArg (fun p ↦ p.val.1.val) hpp)

/-- **Lemma 52**, for box images that are normalised network diagrams. With every high-level
non-input an output, `π` is extra-simple (so `π^S` is structurally well-behaved for
`Markov(S)`) iff `π^S(D_H)` is a network diagram. `lemma52_markov` drops the assumption on the
box images. -/
theorem lemma52 (hF : π.IsNormalisedNetworkMap F) (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X) :
    IsFunctorWellBehaved .markov F ↔
      ((H.doDiagram ∅ {X | H.IsOutput X}).subst F).IsNetwork :=
  ⟨fun h ↦ subst_isNetwork hF h.2 _ (H.doDiagram_isNetwork _ _),
    fun h ↦ ⟨hF, isExtraSimple_of_subst_isNetwork hout h⟩⟩

/-- **Lemma 52 in `Markov(S)`, with no assumption on the box images.** With every high-level
non-input an output, `π^S` is structurally well-behaved for `Markov(S)` (its box images are
normalised network diagrams in `Markov(S)`, and `π` is extra-simple) exactly when `π^S(D_H)` is a
network diagram in `Markov(S)`, that is when its pruning is a network diagram. -/
theorem lemma52_markov (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X) :
    (π.IsPrunedNetworkMap F ∧ π.IsExtraSimple) ↔
      ((H.doDiagram ∅ {X | H.IsOutput X}).subst F).prune.IsNetwork :=
  ⟨fun h ↦ subst_prune_isNetwork h.1 h.2 _ (H.doDiagram_isNetwork _ _),
    fun h ↦ ⟨isPrunedNetworkMap_of_subst_prune_isNetwork hout h,
      isExtraSimple_of_subst_prune_isNetwork hout h⟩⟩

end Partition

end CompositionalAbstraction.Free
