import LeanInterp.CompositionalAbstraction.Free.Mechanism

/-!
# Mechanism-level abstraction in the free cd-category (Section 6.2, Proposition 67)

In the free cd-category `CD(S)` a box cannot be deleted even when its output is discarded. So
Equation (52), `|π(Q)|_L = π^S(|Q|_H)`, also needs every box of `π^S(|Q|_H)` to have a path to an
output, as `|π(Q)|_L` is normalised.

Proposition 67 says that, for box images that are normalised network diagrams, Equation (52)
holds in `CD(S)` exactly when `π` is extra-simple and full. Extra-simple and full are necessary
(`isExtraSimple_of_square_cd`, `isFull_of_square_cd`), but they are not sufficient: a
counterexample is in `Examples/FullNotEnough.lean`. The paper's proof claims that fullness makes
every input of `π^S(c_X)` reach an output. But a path into `π(X)` may run through the cell of
another parent of `X`, where the box image cuts it.

We find the exact condition. A partition is **box-full** (`Partition.IsBoxFull`) when, for every
non-input parent `Y` of a non-input `X`, every `v ∈ α(Y)` has a path avoiding `π(Pa(Y))` to some
`w ∈ π(Y)` with an edge into `α(X)`. In diagram terms, every box of `π^S(c_Y)` feeds an output
wire of `π^S(c_Y)` that `π^S(c_X)` reads. For box images that are normalised network diagrams,
and with every high-level non-input an output, Equation (52) holds in `CD(S)` exactly when `π` is
extra-simple and box-full (`square_cd_iff`). The paper also derives that each box image is a
normalised network diagram when Equation (52) holds; we prove this as well
(`isNormalisedNetworkMap_of_square_cd`), so the characterisation needs no assumption on the box
images (`square_cd_iff_boxes`).

## Main declarations

* `Partition.isExtraSimple_of_square_cd`, `Partition.isBoxFull_of_square_cd`,
  `Partition.isFull_of_square_cd`: necessity.
* `Partition.subst_isNormalised_of_isBoxFull`, `Partition.square_cd_of_isBoxFull`: sufficiency.
* `Partition.square_cd_iff`: Proposition 67 in `CD(S)`, corrected.
* `Partition.isNormalisedNetworkMap_of_square_cd`, `Partition.square_cd_iff_boxes`: the box images
  are normalised network diagrams whenever Equation (52) holds.
* `Partition.subst_isNormalised`, `Partition.square_cd_of`: the sufficient condition of strong
  fullness, as a special case.
-/

namespace CompositionalAbstraction.Free

open Relation

universe u

namespace Partition

variable {L H : OpenSignature.{u}} {π : Partition L H}
  {F : BoxMap L.toCausalSignature H.toCausalSignature π.cell}

/-! ## Necessity -/

/-- **Proposition 67, `CD(S)`, necessity of extra-simplicity**, for any box images. -/
theorem isExtraSimple_of_square_cd
    (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X) (h : π.SquareCD F) : π.IsExtraSimple := by
  refine isExtraSimple_of_no_two_copies (F := F) hout fun T O hq p p' hpp' hl _ _ ↦ ?_
  obtain ⟨i⟩ := h T O hq
  exact not_isNetwork_of_two_copies hpp' hl (i.isNetwork (π.lowDo_isNetwork T O))

variable (H) in
/-- The variables opened in the query that proves the necessity of box-fullness, for a parent `Y`
of `X`: every non-input parent of `X` or `Y` other than `X` and `Y`. With output `X`, the diagram
of this query has the two boxes `c_X` and `c_Y`. -/
abbrev pairOpen (X Y : H.Var) : Set H.Var :=
  ((H.parentSet Y ∪ H.parentSet X) \ H.inputSet) \ {X, Y}

/-- A non-input `X` is not opened by `pairOpen X Y`. -/
theorem not_mem_pairOpen_left {X : H.Var} (Y : H.Var) (hX : ¬ H.IsInput X) :
    X ∉ H.inputSet ∪ pairOpen H X Y := by
  rintro (hXin | ⟨-, hXT⟩)
  · exact hX hXin
  · exact hXT (Or.inl rfl)

/-- A non-input `Y` is not opened by `pairOpen X Y`. -/
theorem not_mem_pairOpen_right (X : H.Var) {Y : H.Var} (hY : ¬ H.IsInput Y) :
    Y ∉ H.inputSet ∪ pairOpen H X Y := by
  rintro (hYin | ⟨-, hYT⟩)
  · exact hY hYin
  · exact hYT (Or.inr rfl)

/-- For a parent `Y` of `X`, the cell of the parents of `Y` lies in the cell of the inputs and of
`pairOpen X Y`. The parent `X` of `Y` is ruled out, since `Y → X → Y` would be a cycle. -/
theorem cells_parentSet_subset_pairOpen {X Y : H.Var} (hX : ¬ H.IsInput X) (hY : ¬ H.IsInput Y)
    (hYpa : Y ∈ H.parentSet X) :
    π.cells (H.parentSet Y) ⊆ π.cells (H.inputSet ∪ pairOpen H X Y) := by
  rintro u ⟨Z, hZ, huZ⟩
  refine ⟨Z, ?_, huZ⟩
  by_cases hZin : H.IsInput Z
  · exact Or.inl hZin
  refine Or.inr ⟨⟨Or.inl hZ, hZin⟩, ?_⟩
  rintro (hZX | hZY)
  · exact @WellFounded.asymmetric _ _ H.acyclic X Y ⟨hZX ▸ hZ, hY⟩ ⟨hYpa, hX⟩
  · exact H.not_mem_parentSet_self hY (hZY ▸ hZ)

/-- A variable of `π(Pa(X))` outside the cell of the inputs and of `pairOpen X Y` lies in `π(Y)`. -/
theorem mem_cells_of_pairOpen {X Y : H.Var} (hX : ¬ H.IsInput X) {w : L.Var}
    (hw : w ∈ π.cells (H.parentSet X)) (hwA : w ∉ π.cells (H.inputSet ∪ pairOpen H X Y)) :
    w ∈ π.cells {Y} := by
  obtain ⟨Z, hZ, hwZ⟩ := hw
  by_cases hZY : Z = Y
  · exact mem_cellSet_singleton.2 (hZY ▸ hwZ)
  refine absurd ⟨Z, ?_, hwZ⟩ hwA
  by_cases hZin : H.IsInput Z
  · exact Or.inl hZin
  refine Or.inr ⟨⟨Or.inr hZ, hZin⟩, ?_⟩
  rintro (hZX | hZY')
  · exact H.not_mem_parentSet_self hX (hZX ▸ hZ)
  · exact hZY hZY'

/-- **Proposition 67, `CD(S)`, necessity of box-fullness**, for any box images. Let `Y` be a
non-input parent of `X` and `v ∈ α(Y)`. Open the model at the other parents of `X` and `Y`, with
output `X`. Then `π^S(|Q|_H)` has a copy of `c_v` inside `π^S(c_Y)`. If Equation (52) holds, it is
a box of `|π(Q)|_L`, so `v` reaches `π(X)` while avoiding the opened cells. If the path never
visits `π(Pa(X))`, then `v ∈ α(X) ∩ α(Y)`, which extra-simplicity rules out. Otherwise the last
visit of the path to `π(Pa(X))` is a variable `w ∈ π(Y)` with an edge into `α(X)`. -/
theorem isBoxFull_of_square_cd
    (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X) (h : π.SquareCD F) : π.IsBoxFull := by
  intro X hX Y hYpa hY v hv
  have hXY : X ≠ Y := by rintro rfl; exact H.not_mem_parentSet_self hX hYpa
  have hXA := not_mem_pairOpen_left Y hX
  have hq : IsDoQuery (pairOpen H X Y) {X} :=
    ⟨fun Z hZ ↦ hZ.1.2, by rintro Z rfl; exact hout Z hX⟩
  let D := H.doDiagram (pairOpen H X Y) {X}
  obtain ⟨m, hmY, -⟩ := H.doDiagram_arg (doNode hXA (Set.mem_singleton X)) hYpa
    (not_mem_pairOpen_right X hY)
  have hvm : v ∈ π.alpha (D.label m) := by rw [show D.label m = Y from hmY]; exact hv
  obtain ⟨W, hW, hp⟩ := hvm
  obtain ⟨kv, -, -, hkv, -⟩ := (D.img F m).exists_node_of_pathAvoiding (b := ⟨W, hW⟩) hp
  obtain ⟨i⟩ := h _ _ hq
  have hreach := (i.equiv ⟨m, kv⟩).property
  rw [show (i.equiv ⟨m, kv⟩).val = v from (i.label_equiv _).trans hkv] at hreach
  obtain ⟨x, hx, hpx⟩ := hreach
  rcases hpx.split (π.not_mem_cells_parentSet hx) with hpX | ⟨w, hwP, hvw, z, hwz, hzx⟩
  · exact absurd hv (Set.disjoint_left.1 (isExtraSimple_of_square_cd hout h X Y hXY)
      ⟨x, hx, hpX⟩)
  · exact ⟨w, mem_cells_of_pairOpen hX hwP hvw.2,
      hvw.mono (cells_parentSet_subset_pairOpen hX hY hYpa), z, hwz, x, hx, hzx⟩

/-- **Proposition 67, `CD(S)`, necessity of fullness**, for any box images: box-full implies
full. -/
theorem isFull_of_square_cd
    (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X) (h : π.SquareCD F) : π.IsFull :=
  (isBoxFull_of_square_cd hout h).isFull

/-! ## Sufficiency -/

/-- **A wire across two box images.** Suppose `n` feeds `n'` in `D` through the wire `Y`, and the
box `kz` of the image of `n'` reads a low-level wire `w` of the cell of `Y`. If the output `w` of
the image of `n` comes from its box `k₀`, then `(n, k₀)` feeds `(n', kz)` in `π^S(D)`. The box
images must be network diagrams, so that `kz` reads `w` from an input of its image. -/
theorem subst_feeds_of_reads (hF : π.IsNormalisedNetworkMap F) {A B : Set H.Var}
    {D : Diagram H.toCausalSignature A B} {n n' : D.Node} {Y : H.Var}
    {hY : Y ∈ H.parents (D.label n')} (hYarg : D.arg n' Y hY = Sum.inr n) {w : L.Var}
    (hw : π.cell w = some (D.label n)) {k₀ : (D.img F n).Node}
    (hk₀ : (D.img F n).out ⟨w, mem_cellSet_singleton.2 hw⟩ = Sum.inr k₀)
    {kz : (D.img F n').Node} (hwz : w ∈ L.parents ((D.img F n').label kz)) :
    (D.subst F).Feeds ⟨n, k₀⟩ ⟨n', kz⟩ := by
  have hYn : D.label n = Y := by
    have := D.srcVar_arg n' Y hY
    rwa [hYarg, Diagram.srcVar_inr] at this
  have hwin : w ∈ π.cells (H.parentSet (D.label n')) := ⟨Y, hY, hw.trans (congrArg some hYn)⟩
  obtain ⟨x', hx'arg, hx'w⟩ : ∃ x', (D.img F n').arg kz w hwz = Sum.inl x' ∧ x'.val = w := by
    have hsrc := (D.img F n').srcVar_arg kz w hwz
    cases hc : (D.img F n').arg kz w hwz with
    | inl x' => rw [hc, Diagram.srcVar_inl] at hsrc; exact ⟨x', rfl, hsrc⟩
    | inr k'' =>
      rw [hc, Diagram.srcVar_inr] at hsrc
      exact absurd (hsrc ▸ hwin) ((hF _ _).1.2 k'')
  refine Diagram.subst_feeds_cross F D hYarg hx'arg (hx'w ▸ hw) ?_
  rw [← hk₀]
  congr 1
  exact Subtype.ext hx'w

/-- **Normalisation under box-fullness.** If the box images are normalised network diagrams and
`π` is box-full, then `π^S` sends normalised diagrams to normalised diagrams. Follow the path of a
node `n` of `D` to an output. A box `k` of the image of `n` reaches an output wire `w` of that
image, and box-fullness lets the image of the next node read `w`. -/
theorem subst_isNormalised_of_isBoxFull (hF : π.IsNormalisedNetworkMap F) (hbf : π.IsBoxFull)
    {A B : Set H.Var} (D : Diagram H.toCausalSignature A B) (hDN : D.IsNormalised) :
    (D.subst F).IsNormalised := by
  rintro ⟨n, k⟩
  obtain ⟨b, m, hm, hnm⟩ := hDN n
  induction hnm using ReflTransGen.head_induction_on with
  | refl => exact Diagram.subst_reaches_of_out F D hm ((hF _ _).2 k)
  | @head n n' hnn' _ ih =>
    obtain ⟨Y, hY, hYarg⟩ := hnn'
    have hYn : D.label n = Y := by
      have := D.srcVar_arg n' Y hY
      rwa [hYarg, Diagram.srcVar_inr] at this
    subst hYn
    obtain ⟨w, hw, hkw, z, hwz, x, hx, hzx⟩ := hbf (D.label n') (D.label_box n') _ hY
      (D.label_box n) _ (label_mem_alpha hF (D.label_box n) k)
    have hwn : π.cell w = some (D.label n) := mem_cellSet_singleton.1 hw
    obtain ⟨k₁, k₀, hk₀, hk₁, hk₁k₀⟩ := (D.img F n).exists_node_of_pathAvoiding
      (b := ⟨w, hw⟩) hkw
    obtain rfl : k₁ = k := (hF _ _).1.1 hk₁
    obtain ⟨kz, kx, hkx, hkz, hkzx⟩ := (D.img F n').exists_node_of_pathAvoiding (b := ⟨x, hx⟩) hzx
    have hfeed := subst_feeds_of_reads hF hYarg hwn hk₀ (hkz ▸ hwz.1)
    exact Diagram.reaches_of_reflTransGen _ (Diagram.subst_feeds_inner_rtg F D hk₁k₀)
      (Diagram.reaches_of_reflTransGen _ (ReflTransGen.head hfeed
        (Diagram.subst_feeds_inner_rtg F D hkzx)) (ih kx))

/-- **Proposition 67, `CD(S)`, sufficiency (corrected).** If the box images are normalised
network diagrams and `π` is extra-simple and box-full, Equation (52) holds in `CD(S)`:
`π^S(|Q|_H)` is then a normalised network diagram with the boundary of `|π(Q)|_L`, and such a
diagram is unique (Lemma 66 (3)). -/
theorem square_cd_of_isBoxFull (hF : π.IsNormalisedNetworkMap F) (hes : π.IsExtraSimple)
    (hbf : π.IsBoxFull) : π.SquareCD F := fun T O _ ↦
  Diagram.nonempty_iso_of_normalisedNetwork
    (subst_isNetwork hF hes (H.doDiagram T O) (H.doDiagram_isNetwork T O))
    (subst_isNormalised_of_isBoxFull hF hbf (H.doDiagram T O) (H.doDiagram_isNormalised T O))
    (π.lowDo_isNetwork T O) (π.lowDo_isNormalised T O)

/-- **Proposition 67, `CD(S)`, corrected.** For box images that are normalised network diagrams,
and when every high-level non-input is an output, Equation (52) holds in `CD(S)` exactly when
`π` is extra-simple and box-full. -/
theorem square_cd_iff (hF : π.IsNormalisedNetworkMap F)
    (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X) :
    π.SquareCD F ↔ π.IsExtraSimple ∧ π.IsBoxFull :=
  ⟨fun h ↦ ⟨isExtraSimple_of_square_cd hout h, isBoxFull_of_square_cd hout h⟩,
    fun h ↦ square_cd_of_isBoxFull hF h.1 h.2⟩

/-- **Normalisation under strong fullness**, a special case of
`subst_isNormalised_of_isBoxFull`. -/
theorem subst_isNormalised (hF : π.IsNormalisedNetworkMap F) (hsf : π.IsStronglyFull)
    {A B : Set H.Var} (D : Diagram H.toCausalSignature A B) (hDN : D.IsNormalised) :
    (D.subst F).IsNormalised :=
  subst_isNormalised_of_isBoxFull hF hsf.isBoxFull D hDN

/-- **Proposition 67, `CD(S)`, sufficiency under strong fullness**, a special case of
`square_cd_of_isBoxFull`. -/
theorem square_cd_of (hF : π.IsNormalisedNetworkMap F) (hes : π.IsExtraSimple)
    (hsf : π.IsStronglyFull) : π.SquareCD F :=
  square_cd_of_isBoxFull hF hes hsf.isBoxFull

/-! ## The box images are normalised network diagrams -/

/-- **Proposition 67: if Equation (52) holds in `CD(S)`, each `π^S(c_X)` is a normalised network
diagram.** The query `Q_X = (X | V_in, Do(Pa(X) \ V_in))` has the single box `c_X`, so
`π^S(|Q_X|_H)` is a copy of `π^S(c_X)` with the unused inputs discarded. It is isomorphic to the
normalised network diagram `|π(Q_X)|_L`, and the shape of `π^S(c_X)` follows. -/
theorem isNormalisedNetworkMap_of_square_cd (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X)
    (h : π.SquareCD F) : π.IsNormalisedNetworkMap F := by
  intro X hX
  let T := H.parentSet X \ H.inputSet
  have hXA : X ∉ H.inputSet ∪ T := by
    rintro (hXin | ⟨hXpa, -⟩)
    · exact hX hXin
    · exact H.not_mem_parentSet_self hX hXpa
  obtain ⟨i⟩ := h T {X} ⟨fun Z hZ ↦ hZ.2, by rintro Z rfl; exact hout Z hX⟩
  have hnet := i.isNetwork (π.lowDo_isNetwork T {X})
  have hnorm := i.isNormalised (π.lowDo_isNormalised T {X})
  let nX := doNode hXA (Set.mem_singleton X)
  change ((H.doDiagram T {X}).img F nX).IsNetwork ∧ ((H.doDiagram T {X}).img F nX).IsNormalised
  refine ⟨⟨fun k k' hkk' ↦ ?_, fun k hk ↦ ?_⟩, fun k ↦ ?_⟩
  · have := hnet.1 (a₁ := ⟨nX, k⟩) (a₂ := ⟨nX, k'⟩) hkk'
    exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
  · exact hnet.2 ⟨nX, k⟩ (π.cells_parentSet_subset X hk)
  · exact Diagram.reaches_of_subst_reaches F _ (hnorm ⟨nX, k⟩)

/-- **Proposition 67 in `CD(S)`, with no assumption on the box images.** When every high-level
non-input is an output, Equation (52) holds in `CD(S)` exactly when the box images are normalised
network diagrams and `π` is extra-simple and box-full. -/
theorem square_cd_iff_boxes (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X) :
    π.SquareCD F ↔ π.IsNormalisedNetworkMap F ∧ π.IsExtraSimple ∧ π.IsBoxFull := by
  refine ⟨fun h ↦ ?_, fun h ↦ (square_cd_iff h.1 hout).2 h.2⟩
  have hF := isNormalisedNetworkMap_of_square_cd hout h
  exact ⟨hF, (square_cd_iff hF hout).1 h⟩

end Partition

end CompositionalAbstraction.Free
