import LeanInterp.CompositionalAbstraction.Free.Diagram

/-!
# Equality in the free Markov category: pruning (Appendix A.1)

In a Markov category every box is a **channel**: discarding its output is the same as discarding
its inputs. So a box whose output is never used can be deleted. In the free Markov category
`Markov(S)` a term graph is therefore the same morphism as its **pruning**, which keeps only the
boxes with a path to an output. Two term graphs are equal in `Markov(S)` when their prunings are
isomorphic (`Diagram.MarkovEq`), following Fritz and Liang's description of the free Markov
category. As in `Free/Diagram.lean`, this description serves as the definition.

## Main declarations

* `Diagram.prune`, `prune_isNormalised`, `prune_isNetwork`: pruning, and what it keeps.
* `Diagram.MarkovEq`: equality in `Markov(S)`.
* `Diagram.markovEq_of_isNetwork`: Lemma 66 (3) in `Markov(S)`: any two network diagrams with the
  same boundary are equal.
-/

namespace CompositionalAbstraction.Free

open Relation

universe u

namespace Diagram

variable {S : CausalSignature.{u}} {A B : Set S.Var} (D : Diagram S A B)

/-- A node that feeds a node with a path to an output has a path to an output. -/
theorem reaches_of_feeds {m n : D.Node} (h : D.Feeds m n) (hn : D.Reaches n) : D.Reaches m := by
  obtain ⟨b, k, hk, hnk⟩ := hn
  exact ⟨b, k, hk, ReflTransGen.head h hnk⟩

/-- A source of `D`, read as a source of the pruned diagram. -/
def pruneSrc : (s : A ⊕ D.Node) → (∀ m, s = Sum.inr m → D.Reaches m) → A ⊕ {n // D.Reaches n}
  | .inl a, _ => Sum.inl a
  | .inr m, h => Sum.inr ⟨m, h m rfl⟩

theorem pruneSrc_eq_inr {s : A ⊕ D.Node} {h : ∀ m, s = Sum.inr m → D.Reaches m}
    {m : {n // D.Reaches n}} : D.pruneSrc s h = Sum.inr m ↔ s = Sum.inr m.val := by
  cases s <;> simp [pruneSrc, Subtype.ext_iff]

theorem srcVar_pruneSrc (s : A ⊕ D.Node) (h : ∀ m, s = Sum.inr m → D.Reaches m) :
    Sum.elim Subtype.val (fun n : {n // D.Reaches n} ↦ D.label n.val) (D.pruneSrc s h) =
      D.srcVar s := by
  cases s <;> rfl

/-- **Pruning**: keep only the boxes with a path to an output. In a Markov category a box whose
output is discarded can be deleted (each box is a channel), so `D` and its pruning are the same
morphism of `Markov(S)`. -/
def prune : Diagram S A B where
  Node := {n // D.Reaches n}
  label n := D.label n.val
  label_box n := D.label_box n.val
  arg n Y h := D.pruneSrc (D.arg n.val Y h) fun _ hm ↦ D.reaches_of_feeds ⟨Y, h, hm⟩ n.property
  arg_var n Y h := (D.srcVar_pruneSrc _ _).trans (D.srcVar_arg n.val Y h)
  out b := D.pruneSrc (D.out b) fun m hm ↦ ⟨b, m, hm, ReflTransGen.refl⟩
  out_var b := (D.srcVar_pruneSrc _ _).trans (D.srcVar_out b)
  acyclic := by
    refine Subrelation.wf (r := InvImage D.Feeds Subtype.val) ?_ (InvImage.wf _ D.feeds_wf)
    rintro m n ⟨Y, hY, h⟩
    exact ⟨Y, hY, (D.pruneSrc_eq_inr).1 h⟩

/-- The pruned diagram is normalised. -/
theorem prune_isNormalised : D.prune.IsNormalised := by
  rintro ⟨n, b, k, hk, hnk⟩
  have hkr : D.Reaches k := ⟨b, k, hk, ReflTransGen.refl⟩
  refine ⟨b, ⟨k, hkr⟩, (D.pruneSrc_eq_inr).2 hk, ?_⟩
  suffices key : ∀ n', ReflTransGen D.Feeds n' k → ∀ hn' : D.Reaches n',
      ReflTransGen D.prune.Feeds ⟨n', hn'⟩ ⟨k, hkr⟩ from key n hnk _
  intro n' hn'
  induction hn' using ReflTransGen.head_induction_on with
  | refl => intro _; exact ReflTransGen.refl
  | @head a c hac hck ih =>
    intro har
    have hcr : D.Reaches c := ⟨b, k, hk, hck⟩
    obtain ⟨Y, hY, he⟩ := hac
    have hf : D.prune.Feeds ⟨a, har⟩ ⟨c, hcr⟩ := ⟨Y, hY, (D.pruneSrc_eq_inr).2 he⟩
    exact ReflTransGen.head hf (ih hcr)

/-- Pruning a network diagram gives a network diagram. -/
theorem prune_isNetwork {D : Diagram S A B} (hD : D.IsNetwork) : D.prune.IsNetwork :=
  ⟨fun _ _ h ↦ Subtype.ext (hD.1 h), fun n ↦ hD.2 n.val⟩

/-- **Equality in `Markov(S)`.** Two term graphs are the same morphism of the free Markov
category when their prunings are isomorphic. -/
def MarkovEq (D D' : Diagram S A B) : Prop := Nonempty (Iso D.prune D'.prune)

/-- **Lemma 66 (3) in `Markov(S)`.** Any two network diagrams `A → B` are equal in `Markov(S)`:
pruning makes both normalised, and normalised network diagrams are isomorphic. -/
theorem markovEq_of_isNetwork {D D' : Diagram S A B} (hD : D.IsNetwork) (hD' : D'.IsNetwork) :
    MarkovEq D D' :=
  nonempty_iso_of_normalisedNetwork (prune_isNetwork hD) D.prune_isNormalised
    (prune_isNetwork hD') D'.prune_isNormalised

end Diagram

end CompositionalAbstraction.Free
