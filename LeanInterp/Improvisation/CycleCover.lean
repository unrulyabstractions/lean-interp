import Mathlib

/-!
# Local coherence without a global identity: translation families on a cycle

This file formalizes the cycle case of results M8 and M13 of the improvisation design.

Saketopoulou and Pellegrini (Gender Without Identity, 2023) describe gender as zones that "don't
have to cohere" (p. 86). We give a sheaf-theoretic image of this, after Abramsky and
Brandenburger (2011). Aspects of a self sit at the vertices of a cycle with `m + 1` vertices.
Each edge is a context: a scene in which two adjacent aspects meet. A **translation family**
puts one bijection of meanings on each edge: the meaning at vertex `k - 1` fixes the meaning at
vertex `k`. A **local section** on edge `k` is a pair of meanings related by its bijection. A
**global section** is a meaning at every vertex that every edge accepts. We read a global section
as a core identity fixed before every context (our reading, not the book's formalism).

The local sections always agree on overlaps, because each bijection hits every meaning. Yet a
global section exists exactly when the **holonomy**, the composite of the bijections once around
the cycle, has a fixed point. A private relabeling at each vertex (a **gauge**) changes no
holonomy up to conjugacy and moves global sections to global sections.

For additive families (meanings in a group, each edge adds a constant) the holonomy adds the sum
of the constants. The odd cycle in which adjacent aspects must differ, with meanings in `ZMod 2`,
has holonomy `a ↦ a + 1`: no global section. Yet removing any single context leaves a family that
glues, and every local section extends to it. So the twist is seen only by a reading that closes
the loop. Pushing the meanings forward along a code that merges them all (M13) yields a family
that glues, while no global section of the original lifts it. This last statement is weak: every
family glues after such a push, so its content is only that the original has no global section.

The mathematics is known (Vorob'ev 1962; Harary 1953; the twisted cycle as the simplest
contextual model). What is ours is the reading.

**Where the reading stops.** The cover is our choice. No source forces an odd cycle.
Contextuality has no valence: the Liar cycle has it too.

## Main declarations

* `Improvisation.TranslationFamily`, `Improvisation.TranslationFamily.IsGlobalSection`.
* `Improvisation.TranslationFamily.restrict_surjective`: local sections agree on overlaps.
* `Improvisation.TranslationFamily.holonomy`,
  `Improvisation.TranslationFamily.globalSectionEquivFixed`: global sections are the fixed points
  of the holonomy (M8c).
* `Improvisation.TranslationFamily.gauge`, `Improvisation.TranslationFamily.isGlobalSection_gauge`,
  `Improvisation.TranslationFamily.holonomy_gauge` (M8c).
* `Improvisation.additive`, `Improvisation.holonomy_additive`,
  `Improvisation.exists_globalSection_additive_iff`.
* `Improvisation.differCycle_no_globalSection`, `Improvisation.differCycle_extends_off_one`:
  the odd cycle of differences (M8, M8b).
* `Improvisation.differCycle_coarse_glues`: the coarse narrative (M13a), a weak statement whose
  only content is `differCycle_no_globalSection`.
-/

namespace LeanInterp.Improvisation

open Finset Fin.NatCast

variable {m : ℕ} {A : Type*}

/-! ## Index arithmetic on the cycle -/

/-- The vertex after `i` minus one is `i`. -/
theorem natCast_succ_sub_one (i : ℕ) : (((i + 1 : ℕ) : Fin (m + 1)) - 1) = (i : Fin (m + 1)) := by
  rw [Nat.cast_succ, add_sub_cancel_right]

/-- The vertex before `0` is the last vertex `m`. -/
theorem zero_sub_one_eq_natCast : (0 : Fin (m + 1)) - 1 = (m : Fin (m + 1)) := by
  have h : (m : Fin (m + 1)) + 1 = 0 := by
    rw [← Nat.cast_succ]
    exact Fin.natCast_self (m + 1)
  exact (eq_sub_iff_add_eq.2 h).symm

/-- A nonzero vertex is the successor of its predecessor's index. -/
theorem eq_natCast_succ_of_ne_zero {k : Fin (m + 1)} (hk : k ≠ 0) :
    k = ((k.val - 1 + 1 : ℕ) : Fin (m + 1)) := by
  have hpos : 0 < k.val := Fin.pos_iff_ne_zero.2 hk
  rw [Nat.sub_add_cancel hpos, Fin.cast_val_eq_self]

/-! ## Translation families -/

/-- **A translation family on a cycle** (M8): one bijection of meanings per edge. Edge `k` joins
vertex `k - 1` to vertex `k`, and `σ k` translates the meaning at `k - 1` into the meaning at
`k`. Non-self-loop cycles (where every edge joins two distinct vertices `k - 1 ≠ k`) correspond to
`1 ≤ m` (`sub_one_ne_self`); for `m = 0`, `0 - 1 = 0` is a self-loop. -/
abbrev TranslationFamily (m : ℕ) (A : Type*) := Fin (m + 1) → A ≃ A

/-- On a cycle of length `m + 1 ≥ 2` (`1 ≤ m`), every edge joins two distinct vertices:
`k - 1 ≠ k`. -/
theorem sub_one_ne_self {m : ℕ} (hm : 1 ≤ m) (k : Fin (m + 1)) : k - 1 ≠ k := by
  intro h
  have h1 : (1 : Fin (m + 1)) = 0 := by
    have hsub : (k - 1) - k = k - k := congrArg (· - k) h
    rw [sub_self] at hsub
    have hneg : (k - 1) - k = -(1 : Fin (m + 1)) := by abel
    rw [hneg, neg_eq_zero] at hsub
    exact hsub
  have hval := congrArg Fin.val h1
  have hlt : 1 < m + 1 := by omega
  simp only [Fin.val_one', Fin.val_zero] at hval
  rw [Nat.mod_eq_of_lt hlt] at hval
  omega

namespace TranslationFamily

variable (σ : TranslationFamily m A)

/-- **A global section** (M8): a meaning at every vertex that every edge accepts. -/
def IsGlobalSection (x : Fin (m + 1) → A) : Prop := ∀ k, x k = σ k (x (k - 1))

/-- **Local sections agree on overlaps.** Every meaning at vertex `k` is the end of a local section
on edge `k`, and the start of one on edge `k + 1`. So the restrictions of the two edges' local
sections to their shared vertex are the same set: all meanings. -/
theorem restrict_surjective (k : Fin (m + 1)) (a : A) :
    (∃ b, σ k b = a) ∧ (∃ c, σ (k + 1) a = c) :=
  ⟨⟨(σ k).symm a, (σ k).apply_symm_apply a⟩, ⟨_, rfl⟩⟩

/-- **Transport along the path** `0, 1, ..., i`: compose the bijections of edges `1` to `i`. -/
def transport : ℕ → A → A
  | 0 => id
  | i + 1 => fun a ↦ σ ((i + 1 : ℕ) : Fin (m + 1)) (transport i a)

/-- **The holonomy at vertex `0`**: transport once around the cycle, then cross edge `0` back to
the start. -/
def holonomy (a : A) : A := σ 0 (σ.transport m a)

/-- A global section is transported from its value at `0`. -/
theorem globalSection_eq_transport {x : Fin (m + 1) → A} (hx : σ.IsGlobalSection x) (i : ℕ) :
    x i = σ.transport i (x 0) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [hx, natCast_succ_sub_one, ih, transport]

/-- The value of a global section at `0` is fixed by the holonomy. -/
theorem holonomy_globalSection {x : Fin (m + 1) → A} (hx : σ.IsGlobalSection x) :
    σ.holonomy (x 0) = x 0 := by
  rw [holonomy, ← globalSection_eq_transport σ hx m, ← zero_sub_one_eq_natCast, ← hx 0]

/-- A fixed point of the holonomy, transported along the path, is a global section. -/
theorem isGlobalSection_transport {a : A} (ha : σ.holonomy a = a) :
    σ.IsGlobalSection fun k ↦ σ.transport k.val a := by
  intro k
  change σ.transport k.val a = σ k (σ.transport (k - 1).val a)
  by_cases hk : k = 0
  · rw [hk, zero_sub_one_eq_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (Nat.lt_succ_self m)]
    exact ha.symm
  · obtain ⟨i, hi⟩ : ∃ i, k.val = i + 1 :=
      ⟨k.val - 1, by have := Fin.pos_iff_ne_zero.2 hk; omega⟩
    have hk' : k = ((i + 1 : ℕ) : Fin (m + 1)) := by rw [← hi, Fin.cast_val_eq_self]
    have hlt : i + 1 < m + 1 := hi ▸ k.isLt
    rw [hk', natCast_succ_sub_one, Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (by omega), transport]

/-- **Global sections are the fixed points of the holonomy** (M8c). Evaluating at vertex `0` is a
bijection from global sections onto the meanings that the holonomy fixes. -/
def globalSectionEquivFixed : {x // σ.IsGlobalSection x} ≃ {a // σ.holonomy a = a} where
  toFun x := ⟨x.val 0, σ.holonomy_globalSection x.property⟩
  invFun a := ⟨fun k ↦ σ.transport k.val a.val, σ.isGlobalSection_transport a.property⟩
  left_inv x := by
    ext k
    simp only
    rw [← globalSection_eq_transport σ x.property, Fin.cast_val_eq_self]
  right_inv a := rfl

/-- So a global section exists exactly when the holonomy has a fixed point. -/
theorem exists_globalSection_iff : (∃ x, σ.IsGlobalSection x) ↔ ∃ a, σ.holonomy a = a :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x 0, σ.holonomy_globalSection hx⟩,
    fun ⟨_, ha⟩ ↦ ⟨_, σ.isGlobalSection_transport ha⟩⟩

/-! ## Gauge: private relabelings -/

/-- **A gauge** (M8c): a private relabeling `g k` of the meanings at each vertex. The gauged
family translates in the new labels: undo the label at `k - 1`, translate, relabel at `k`. -/
def gauge (g : Fin (m + 1) → A ≃ A) : TranslationFamily m A :=
  fun k ↦ (g (k - 1)).symm.trans ((σ k).trans (g k))

/-- **A gauge moves global sections to global sections.** -/
theorem isGlobalSection_gauge (g : Fin (m + 1) → A ≃ A) (x : Fin (m + 1) → A) :
    σ.IsGlobalSection x ↔ (σ.gauge g).IsGlobalSection fun k ↦ g k (x k) := by
  refine forall_congr' fun k ↦ ?_
  simp only [gauge, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact (g k).injective.eq_iff.symm

/-- Transport in the gauged family is transport in the old one, conjugated by the labels. -/
theorem transport_gauge (g : Fin (m + 1) → A ≃ A) (i : ℕ) (a : A) :
    (σ.gauge g).transport i a = g i (σ.transport i ((g 0).symm a)) := by
  induction i with
  | zero => simp only [transport, id, Nat.cast_zero, Equiv.apply_symm_apply]
  | succ i ih =>
    simp only [transport, ih, gauge, Equiv.trans_apply, natCast_succ_sub_one,
      Equiv.symm_apply_apply]

/-- **A gauge conjugates the holonomy** (M8c): relabeling privately cannot remove a twist. -/
theorem holonomy_gauge (g : Fin (m + 1) → A ≃ A) (a : A) :
    (σ.gauge g).holonomy a = g 0 (σ.holonomy ((g 0).symm a)) := by
  simp only [holonomy, transport_gauge, gauge, Equiv.trans_apply, zero_sub_one_eq_natCast,
    Equiv.symm_apply_apply]

end TranslationFamily

/-! ## Additive families: the signed cycle -/

section Additive

variable [AddCommGroup A]

/-- **An additive family**: meanings form a group, and edge `k` adds the constant `s k`. With
meanings in `ZMod 2` this is the signed cycle: `s k = 1` means "differ", `s k = 0` means "agree".
-/
def additive (s : Fin (m + 1) → A) : TranslationFamily m A := fun k ↦ Equiv.addRight (s k)

/-- Transport in an additive family adds the constants along the path. -/
theorem transport_additive (s : Fin (m + 1) → A) (i : ℕ) (a : A) :
    (additive s).transport i a = a + ∑ j ∈ range i, s ((j + 1 : ℕ) : Fin (m + 1)) := by
  induction i with
  | zero => simp only [TranslationFamily.transport, id, range_zero, sum_empty, add_zero]
  | succ i ih =>
    simp only [TranslationFamily.transport, ih, additive, Equiv.coe_addRight, sum_range_succ,
      add_assoc]

/-- Summing the constants of edges `1` to `m`, then edge `0`, sums every constant. -/
theorem sum_path_add_zero (s : Fin (m + 1) → A) :
    ∑ j ∈ range m, s ((j + 1 : ℕ) : Fin (m + 1)) + s 0 = ∑ k, s k := by
  rw [Fin.sum_univ_succ, add_comm, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine sum_congr rfl fun j _ ↦ congrArg s (Fin.ext ?_)
  rw [Fin.val_succ, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- **The holonomy of an additive family adds the total twist** `∑ s`. -/
theorem holonomy_additive (s : Fin (m + 1) → A) (a : A) :
    (additive s).holonomy a = a + ∑ k, s k := by
  simp only [TranslationFamily.holonomy, transport_additive, additive, Equiv.coe_addRight]
  rw [add_assoc, sum_path_add_zero]

/-- **An additive family glues exactly when its total twist vanishes.** -/
theorem exists_globalSection_additive_iff (s : Fin (m + 1) → A) :
    (∃ x, (additive s).IsGlobalSection x) ↔ ∑ k, s k = 0 := by
  rw [TranslationFamily.exists_globalSection_iff]
  simp only [holonomy_additive, add_eq_left, exists_const]

/-- Shifting every meaning by one constant keeps a global section. -/
theorem isGlobalSection_add_const (s : Fin (m + 1) → A) {x : Fin (m + 1) → A}
    (hx : (additive s).IsGlobalSection x) (c : A) :
    (additive s).IsGlobalSection fun k ↦ x k + c := by
  intro k
  have hk := hx k
  simp only [additive, Equiv.coe_addRight] at hk ⊢
  rw [hk]
  abel

/-- **Remove one context and everything glues** (M8b, cycle case). For any edge `j`, there is an
assignment that every other edge accepts, with any chosen meaning at any chosen vertex. So every
local section on an edge other than `j` extends. -/
theorem extends_off_one (s : Fin (m + 1) → A) (j v : Fin (m + 1)) (a : A) :
    ∃ x : Fin (m + 1) → A, x v = a ∧ ∀ k, k ≠ j → x k = x (k - 1) + s k := by
  classical
  let s' : Fin (m + 1) → A := Function.update s j (s j - ∑ k, s k)
  have htwist : ∑ k, s' k = 0 := by
    rw [Finset.sum_update_of_mem (mem_univ j),
      Finset.sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ j) s]
    abel
  obtain ⟨y, hy⟩ := (exists_globalSection_additive_iff s').2 htwist
  refine ⟨fun k ↦ y k + (a - y v), by simp only [add_sub_cancel], fun k hk ↦ ?_⟩
  have h := isGlobalSection_add_const s' hy (a - y v) k
  simp only [additive, Equiv.coe_addRight, s', Function.update_of_ne hk] at h
  exact h

end Additive

/-! ## The odd cycle of differences -/

/-- **The cycle of differences**: meanings in `ZMod 2`, and every edge says "differ". -/
def differCycle (m : ℕ) : TranslationFamily m (ZMod 2) := additive fun _ ↦ 1

/-- **The odd cycle of differences has no global section** (M8). With an odd number `m + 1` of
aspects that must each differ from the next, no assignment of two meanings satisfies every
context. The holonomy is `a ↦ a + 1`. (Non-self-loop odd cycles correspond to `Even m` with
`2 ≤ m`, as in `triangle_differ` below; `m = 0` is a degenerate self-loop.) -/
theorem differCycle_no_globalSection (hm : Even m) (x : Fin (m + 1) → ZMod 2) :
    ¬ (differCycle m).IsGlobalSection x := by
  intro hx
  have htwist := (exists_globalSection_additive_iff (fun _ : Fin (m + 1) ↦ (1 : ZMod 2))).1 ⟨x, hx⟩
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_one] at htwist
  obtain ⟨r, rfl⟩ := hm
  rw [show ((r + r : ℕ) : ZMod 2) = 2 * r by push_cast; ring,
    show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add] at htwist
  exact one_ne_zero htwist

/-- **The odd cycle of differences is locally coherent** (M8b). Remove any one context: some
assignment satisfies all the others, with any chosen meaning at any chosen aspect. -/
theorem differCycle_extends_off_one (j v : Fin (m + 1)) (a : ZMod 2) :
    ∃ x : Fin (m + 1) → ZMod 2, x v = a ∧ ∀ k, k ≠ j → x k = x (k - 1) + 1 :=
  extends_off_one (fun _ ↦ 1) j v a

/-- **A coarse narrative glues what does not lift** (M13a). Push the odd cycle of differences
forward along the code that merges both meanings. A meaning `b` at every vertex is accepted by
the pushed edge `k` when some local section maps to `(b (k - 1), b k)`. The constant assignment
is accepted everywhere, yet no global section of the original maps onto it, since there is
none. The twist lies in the kernel of the code. The statement is weak. The code sends both
meanings to one point, so the gluing half holds for every family pushed along it. The only
content is the absence of a global section, which is `differCycle_no_globalSection`. -/
theorem differCycle_coarse_glues (hm : Even m) :
    (∀ k : Fin (m + 1), ∃ a : ZMod 2,
        (fun _ : ZMod 2 ↦ ()) a = () ∧ (fun _ : ZMod 2 ↦ ()) ((differCycle m k) a) = ()) ∧
      ¬ ∃ x : Fin (m + 1) → ZMod 2, (differCycle m).IsGlobalSection x :=
  ⟨fun _ ↦ ⟨0, rfl, rfl⟩, fun ⟨x, hx⟩ ↦ differCycle_no_globalSection hm x hx⟩

/-- **Sanity check.** The triangle (`m = 2`) is an odd cycle, so the hypotheses of the two
theorems above hold in a non-degenerate case: the triangle of differences has no global section,
and dropping edge `0` leaves a family that glues with meaning `0` at vertex `0`. -/
theorem triangle_differ :
    (∀ x, ¬ (differCycle 2).IsGlobalSection x) ∧
      ∃ x : Fin 3 → ZMod 2, x 0 = 0 ∧ ∀ k, k ≠ 0 → x k = x (k - 1) + 1 :=
  ⟨differCycle_no_globalSection ⟨1, rfl⟩, differCycle_extends_off_one 0 0 0⟩

end LeanInterp.Improvisation
