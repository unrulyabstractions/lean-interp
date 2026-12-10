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
another parent of `X`, where the box image cuts it. We prove sufficiency under a stronger
condition, **strongly full** (`square_cd_of`).

## Main declarations

* `Partition.isExtraSimple_of_square_cd`, `Partition.isFull_of_square_cd`: necessity.
* `Partition.subst_isNormalised`, `Partition.square_cd_of`: sufficiency under strong fullness.
-/

namespace CompositionalAbstraction.Free

open Relation

universe u

namespace Partition

variable {L H : OpenSignature.{u}} {π : Partition L H}
  {F : BoxMap L.toCausalSignature H.toCausalSignature π.cell}

/-- **Proposition 67, `CD(S)`, necessity of extra-simplicity.** -/
theorem isExtraSimple_of_square_cd (hF : π.IsNormalisedNetworkMap F)
    (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X) (h : π.SquareCD F) : π.IsExtraSimple := by
  refine isExtraSimple_of_no_two_copies hF hout fun T O hq p p' hpp' hl _ _ ↦ ?_
  obtain ⟨i⟩ := h T O hq
  exact not_isNetwork_of_two_copies hpp' hl (i.isNetwork (π.lowDo_isNetwork T O))

/-- **Proposition 67, `CD(S)`, necessity of fullness.** If `v ∈ π(Y)` has no path into `π(X)`
for a non-input parent `Y` of `X`, the query with output `X` that opens the model at the other
non-input parents of `X` and `Y` contains `π^S(c_Y)`, whose box `c_v` has no path to an output.
So `π^S(|Q|_H)` is not normalised, unlike `|π(Q)|_L`. -/
theorem isFull_of_square_cd
    (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X) (h : π.SquareCD F) : π.IsFull := by
  intro X hX Y hYpa hY v hv
  by_contra hno
  let T : Set H.Var := ((H.parentSet Y ∪ H.parentSet X) \ H.inputSet) \ {X, Y}
  have hXA : X ∉ H.inputSet ∪ T := by
    rintro (hXin | ⟨-, hXT⟩)
    · exact hX hXin
    · exact hXT (Or.inl rfl)
  have hYA : Y ∉ H.inputSet ∪ T := by
    rintro (hYin | ⟨-, hYT⟩)
    · exact hY hYin
    · exact hYT (Or.inr rfl)
  have hq : IsDoQuery T {X} := ⟨fun Z hZ ↦ hZ.1.2, by rintro Z rfl; exact hout Z hX⟩
  obtain ⟨m, hmY, -⟩ := H.doDiagram_arg (doNode hXA (Set.mem_singleton X)) hYpa hYA
  have hvm : π.cell v = some ((H.doDiagram T {X}).label m) := by
    rw [mem_cellSet_singleton.1 hv]; exact congrArg some hmY.symm
  obtain ⟨kv, hkv⟩ : ∃ kv, ((H.doDiagram T {X}).img F m).out
      ⟨v, mem_cellSet_singleton.2 hvm⟩ = Sum.inr kv := by
    have hsrc := ((H.doDiagram T {X}).img F m).srcVar_out ⟨v, mem_cellSet_singleton.2 hvm⟩
    cases hc : ((H.doDiagram T {X}).img F m).out ⟨v, mem_cellSet_singleton.2 hvm⟩ with
    | inr k => exact ⟨k, rfl⟩
    | inl w =>
      rw [hc, Diagram.srcVar_inl] at hsrc
      obtain ⟨Z, hZ, hwZ⟩ := w.property
      rw [hsrc, hvm] at hwZ
      cases hwZ
      exact absurd hZ (H.not_mem_parentSet_self ((H.doDiagram T {X}).label_box m))
  have hlab : ((H.doDiagram T {X}).subst F).label ⟨m, kv⟩ = v := by
    have hsrc := ((H.doDiagram T {X}).img F m).srcVar_out ⟨v, mem_cellSet_singleton.2 hvm⟩
    rwa [hkv] at hsrc
  obtain ⟨i⟩ := h T {X} hq
  obtain ⟨b, hb⟩ := Diagram.reaches_edgePath _ (i.isNormalised (π.lowDo_isNormalised T {X}) ⟨m, kv⟩)
  obtain ⟨Z, hZ, hbZ⟩ := b.property
  exact hno ⟨b.val, mem_cellSet_singleton.2 (hZ ▸ hbZ), hlab ▸ hb⟩

/-- **Normalisation under strong fullness.** If the box images are normalised network diagrams
and `π` is strongly full, then `π^S` sends normalised network diagrams to normalised diagrams.
Each output wire `w ∈ π(Y)` of a box image `π^S(c_Y)` is read by the image `π^S(c_X)` of the next
box `c_X` on the path of `Y` to an output, so its boxes keep their path to an output. -/
theorem subst_isNormalised (hF : π.IsNormalisedNetworkMap F) (hsf : π.IsStronglyFull)
    {A B : Set H.Var} (D : Diagram H.toCausalSignature A B) (hDN : D.IsNormalised) :
    (D.subst F).IsNormalised := by
  suffices key : ∀ n (w : π.cells {D.label n}) k₀, (D.img F n).out w = Sum.inr k₀ →
      (D.subst F).Reaches ⟨n, k₀⟩ by
    rintro ⟨n, k⟩
    obtain ⟨w, k₀, hk₀, hkk₀⟩ := (hF _ _).2 k
    exact Diagram.reaches_of_reflTransGen _ (Diagram.subst_feeds_inner_rtg F D hkk₀)
      (key n w k₀ hk₀)
  intro n
  obtain ⟨b, m, hm, hnm⟩ := hDN n
  induction hnm using ReflTransGen.head_induction_on with
  | refl =>
    intro w k₀ hk₀
    have hw : π.cell w.val = some (D.label m) := mem_cellSet_singleton.1 w.property
    have hmb : D.label m = b.val := by have := D.srcVar_out b; rwa [hm] at this
    refine ⟨⟨w.val, b.val, b.property, hw.trans (congrArg some hmb)⟩, ⟨m, k₀⟩, ?_,
      ReflTransGen.refl⟩
    exact Diagram.subst_out_eq F D hm hw hk₀ _
  | @head n n' hnn' _ ih =>
    intro w k₀ hk₀
    obtain ⟨Y, hY, hYarg⟩ := hnn'
    have hYn : D.label n = Y := by
      have := D.srcVar_arg n' Y hY
      rwa [hYarg, Diagram.srcVar_inr] at this
    have hw : π.cell w.val = some (D.label n) := mem_cellSet_singleton.1 w.property
    obtain ⟨z, hwz, x, hx, hp⟩ := hsf (D.label n') (D.label_box n') Y hY (hYn ▸ D.label_box n)
      w.val (mem_cellSet_singleton.2 (hw.trans (congrArg some hYn)))
    obtain ⟨kz, kx, hkx, hkz, hkzx⟩ :=
      (D.img F n').exists_node_of_pathAvoiding (b := ⟨x, hx⟩) hp
    have hwpa : w.val ∈ L.parents ((D.img F n').label kz) := hkz ▸ hwz.1
    have hwin : w.val ∈ π.cells (H.parentSet (D.label n')) :=
      ⟨Y, hY, hw.trans (congrArg some hYn)⟩
    obtain ⟨x', hx'arg, hx'w⟩ : ∃ x', (D.img F n').arg kz w.val hwpa = Sum.inl x' ∧
        x'.val = w.val := by
      have hsrc := (D.img F n').srcVar_arg kz w.val hwpa
      cases hc : (D.img F n').arg kz w.val hwpa with
      | inl x' => rw [hc, Diagram.srcVar_inl] at hsrc; exact ⟨x', rfl, hsrc⟩
      | inr k'' =>
        rw [hc, Diagram.srcVar_inr] at hsrc
        exact absurd (hsrc ▸ hwin) ((hF _ _).1.2 k'')
    have hfeed : (D.subst F).Feeds ⟨n, k₀⟩ ⟨n', kz⟩ := by
      refine Diagram.subst_feeds_cross F D hYarg hx'arg (hx'w ▸ hw) ?_
      rw [← hk₀]
      congr 1
      exact Subtype.ext hx'w
    exact Diagram.reaches_of_reflTransGen _ (ReflTransGen.head hfeed
      (Diagram.subst_feeds_inner_rtg F D hkzx)) (ih ⟨x, hx⟩ kx hkx)

/-- **Proposition 67, `CD(S)`, sufficiency (corrected).** If the box images are normalised
network diagrams and `π` is extra-simple and strongly full, Equation (52) holds in `CD(S)`:
`π^S(|Q|_H)` is then a normalised network diagram with the boundary of `|π(Q)|_L`, and such a
diagram is unique (Lemma 66 (3)). -/
theorem square_cd_of (hF : π.IsNormalisedNetworkMap F) (hes : π.IsExtraSimple)
    (hsf : π.IsStronglyFull) : π.SquareCD F := fun T O _ ↦
  Diagram.nonempty_iso_of_normalisedNetwork
    (subst_isNetwork hF hes (H.doDiagram T O) (H.doDiagram_isNetwork T O))
    (subst_isNormalised hF hsf (H.doDiagram T O) (H.doDiagram_isNormalised T O))
    (π.lowDo_isNetwork T O) (π.lowDo_isNormalised T O)

end Partition

end CompositionalAbstraction.Free
