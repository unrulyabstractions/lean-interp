import LeanInterp.Improvisation.Translation
import LeanInterp.Improvisation.Drive

/-!
# Closing capacity: below it the drive never closes

This file formalizes result M3 of the improvisation design. A code is **adequate** for a
behavior `g` when it explains `g` and leaves no driving information: its partition refines the
kernel of `g` and is lumpable for the chain. We work with partitions (Mathlib's `Setoid`) rather
than with codes, so that two adequate codes can be joined.

The key fact is that adequate partitions are closed under joins, even infinite ones. So there is
a **coarsest adequate partition** `π*`. Its number of classes is the **closing capacity** `m*`.
Every adequate partition refines `π*`. So a code with fewer than `m*` meanings either fails to
explain `g` or has positive driving information. This holds for every code of that capacity, so
it holds at every step of any sequence of retranslations within that capacity.

The mathematics is known: `π*` is the coarsest probabilistic bisimulation that respects `g`
(Larsen and Skou 1991), computed by lumping algorithms (Buchholz 1994). What is ours is the
reading as a capacity. The theorist chooses `g` and `P`; no subject has access to `π*`.

## Main declarations

* `Improvisation.Saturated`, `Improvisation.IsLumpablePartition`.
* `Improvisation.isLumpablePartition_ker_iff`: the partition version agrees with
  `Chain.IsLumpableCode` on the kernel of a code.
* `Improvisation.isLumpablePartition_sSup`: lumpable partitions are closed under joins.
* `Improvisation.Adequate`, `Improvisation.coarsestAdequate`, `Improvisation.closingCapacity`.
* `Improvisation.adequate_coarsestAdequate`, `Improvisation.le_coarsestAdequate`.
* `Improvisation.drive_or_failure_below_capacity`: below the closing capacity, a code fails to
  explain `g` or has positive driving information.
* `Improvisation.cycle3_binary_never_closes`: a non-degenerate example with `m* = 3`.
-/

namespace LeanInterp.Improvisation

open Finset

variable {Sig N M : Type*} [Fintype Sig]

/-! ## Lumpable partitions -/

/-- A finite set of signals is **saturated** by a partition when it is a union of classes: it
never separates two related signals. -/
def Saturated (s : Setoid Sig) (A : Finset Sig) : Prop := ∀ y z, s y z → (y ∈ A ↔ z ∈ A)

/-- **A lumpable partition** (strong lumpability, Kemeny and Snell): related signals give the same
chance of landing in every union of classes. On a finite set this is the same as asking it for
every single class. -/
def IsLumpablePartition (K : Chain Sig) (s : Setoid Sig) : Prop :=
  ∀ x x', s x x' → ∀ A : Finset Sig, Saturated s A → ∑ y ∈ A, K.P x y = ∑ y ∈ A, K.P x' y

omit [Fintype Sig] in
/-- A coarser partition saturates fewer sets: a set saturated by `t` is saturated by any `s ≤ t`.
-/
theorem Saturated.of_le {s t : Setoid Sig} (hst : s ≤ t) {A : Finset Sig} (hA : Saturated t A) :
    Saturated s A :=
  fun y z hyz ↦ hA y z (hst hyz)

/-- Over a saturated set, the chance of landing there is a sum of next-meaning laws. -/
theorem sum_saturated_eq [DecidableEq N] (K : Chain Sig) (f : Sig → N) {A : Finset Sig}
    (hA : Saturated (Setoid.ker f) A) (x : Sig) :
    ∑ y ∈ A, K.P x y = ∑ n ∈ A.image f, K.meaningLaw f x n := by
  rw [← sum_fiberwise_of_maps_to (fun y hy ↦ mem_image_of_mem f hy)]
  refine sum_congr rfl fun n hn ↦ ?_
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hn
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext y
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  exact fun hy ↦ (hA y a hy).2 ha

/-- **The two notions of lumpability agree** on the partition of a code. -/
theorem isLumpablePartition_ker_iff [DecidableEq N] (K : Chain Sig) (f : Sig → N) :
    IsLumpablePartition K (Setoid.ker f) ↔ K.IsLumpableCode f := by
  constructor
  · intro h x x' hxx
    funext n
    refine h x x' hxx _ fun y z hyz ↦ ?_
    simp only [mem_filter, mem_univ, true_and]
    rw [show f y = f z from hyz]
  · intro h x x' hxx A hA
    rw [sum_saturated_eq K f hA, sum_saturated_eq K f hA, h x x' hxx]

/-- **Lumpable partitions are closed under joins** (M3). The join of any family relates two
signals by a chain of steps, each inside one member. Each step keeps the chance of every set
saturated by the join, because such a set is saturated by each member. -/
theorem isLumpablePartition_sSup (K : Chain Sig) (S : Set (Setoid Sig))
    (h : ∀ s ∈ S, IsLumpablePartition K s) : IsLumpablePartition K (sSup S) := by
  intro x x' hxx A hA
  rw [Setoid.sSup_eq_eqvGen] at hxx
  induction hxx with
  | rel a b hab =>
    obtain ⟨r, hr, hrab⟩ := hab
    exact h r hr a b hrab A (hA.of_le (le_sSup hr))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ## Adequate partitions and the closing capacity -/

/-- **An adequate partition** for a behavior `g` (M3): it refines the kernel of `g`, so it
explains `g`, and it is lumpable, so it leaves no driving information. -/
def Adequate (K : Chain Sig) (g : Sig → M) (s : Setoid Sig) : Prop :=
  s ≤ Setoid.ker g ∧ IsLumpablePartition K s

/-- **The coarsest adequate partition** `π*` (M3): the join of all adequate partitions. -/
def coarsestAdequate (K : Chain Sig) (g : Sig → M) : Setoid Sig := sSup {s | Adequate K g s}

/-- **The coarsest adequate partition is adequate** (M3). So it is the largest adequate
partition. -/
theorem adequate_coarsestAdequate (K : Chain Sig) (g : Sig → M) :
    Adequate K g (coarsestAdequate K g) :=
  ⟨sSup_le fun _ hs ↦ hs.1, isLumpablePartition_sSup K _ fun _ hs ↦ hs.2⟩

/-- Every adequate partition refines the coarsest one. -/
theorem le_coarsestAdequate {K : Chain Sig} {g : Sig → M} {s : Setoid Sig}
    (hs : Adequate K g s) : s ≤ coarsestAdequate K g :=
  le_sSup hs

/-- **The closing capacity** `m*` (M3): the number of classes of the coarsest adequate partition.
It is the fewest meanings an adequate code can have. -/
noncomputable def closingCapacity (K : Chain Sig) (g : Sig → M) : ℕ :=
  Nat.card (Quotient (coarsestAdequate K g))

omit [Fintype Sig] in
/-- A finer partition has at least as many classes. -/
theorem card_quotient_le_of_le [Finite Sig] {s t : Setoid Sig} (hst : s ≤ t) :
    Nat.card (Quotient t) ≤ Nat.card (Quotient s) :=
  Nat.card_le_card_of_surjective (Quotient.map' id fun _ _ h ↦ hst h)
    (Quotient.ind fun a ↦ ⟨Quotient.mk _ a, rfl⟩)

/-- **An adequate code has at least `m*` meanings** (M3). -/
theorem closingCapacity_le_of_adequate {K : Chain Sig} {g : Sig → M} {f : Sig → N}
    (hf : Adequate K g (Setoid.ker f)) : closingCapacity K g ≤ Nat.card (Set.range f) :=
  (card_quotient_le_of_le (le_coarsestAdequate hf)).trans
    (Nat.card_congr (Setoid.quotientKerEquivRange f)).le

/-- **Below the closing capacity the drive never closes** (M3). Let `π` have full support. A code
whose number of meanings is below `m*` either fails to explain `g`, or has positive driving
information. The statement covers every code of that capacity, so it covers every step of every
sequence of retranslations within that capacity. -/
theorem drive_or_failure_below_capacity [Fintype N] [DecidableEq N] (K : Chain Sig)
    {π : Sig → ℝ} (hπ : ∀ x, 0 < π x) (g : Sig → M) (f : Sig → N)
    (hcap : Nat.card (Set.range f) < closingCapacity K g) :
    ¬ Explains f g ∨ 0 < K.drivingInfo π f := by
  by_contra hcon
  obtain ⟨hexp, hD⟩ := not_or.1 hcon
  rw [not_not] at hexp
  rw [not_lt] at hD
  have hzero : K.drivingInfo π f = 0 := le_antisymm hD (K.drivingInfo_nonneg f hπ)
  have hlump := (isLumpablePartition_ker_iff K f).2 ((K.drivingInfo_eq_zero_iff f hπ).1 hzero)
  exact absurd (closingCapacity_le_of_adequate (K := K) ⟨hexp, hlump⟩) (not_le.2 hcap)

/-! ## Sanity: on the three-step cycle no binary code is adequate -/

/-- On the three-step cycle with behavior "is the signal `0`?", the only adequate partition is
the finest one. A partition that merges `1` and `2` breaks lumpability on the class `{0}`. -/
theorem cycle3_adequate_eq_bot {s : Setoid (Fin 3)}
    (hs : Adequate cycle3 (fun x : Fin 3 ↦ decide (x = 0)) s) : s = ⊥ := by
  obtain ⟨hker, hlump⟩ := hs
  have hzero : Saturated s {0} := by
    intro y z hyz
    have hg : decide (y = 0) = decide (z = 0) := hker hyz
    simp only [mem_singleton]
    revert hg
    fin_cases y <;> fin_cases z <;> decide
  refine eq_bot_iff.2 fun x y hxy ↦ ?_
  have hg : decide (x = 0) = decide (y = 0) := hker hxy
  have hsum := hlump x y hxy {0} hzero
  simp only [sum_singleton, cycle3] at hsum
  revert hg hsum
  fin_cases x <;> fin_cases y <;> simp

/-- **Sanity check for M3.** On the three-step cycle, with the binary behavior "is the signal
`0`?", the closing capacity is `3`. So every binary code, which has at most two meanings, either
fails to explain the behavior or has positive driving information under the uniform law. The
behavior is binary, yet the drive needs three meanings to close. -/
theorem cycle3_binary_never_closes (f : Fin 3 → Bool) :
    closingCapacity cycle3 (fun x : Fin 3 ↦ decide (x = 0)) = 3 ∧
      (¬ Explains f (fun x : Fin 3 ↦ decide (x = 0)) ∨
        0 < cycle3.drivingInfo (fun _ ↦ 1 / 3) f) := by
  have hbot := cycle3_adequate_eq_bot (adequate_coarsestAdequate cycle3 _)
  have hcap : closingCapacity cycle3 (fun x : Fin 3 ↦ decide (x = 0)) = 3 := by
    rw [closingCapacity, hbot, ← (Setoid.ker_eq_bot_iff (f := (id : Fin 3 → Fin 3))).2
      Function.injective_id, Nat.card_congr (Setoid.quotientKerEquivRange id), Set.range_id,
      Nat.card_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨hcap, drive_or_failure_below_capacity cycle3 (fun _ ↦ by norm_num) _ f ?_⟩
  rw [hcap]
  calc Nat.card (Set.range f) ≤ Nat.card Bool :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
    _ < 3 := by simp

end LeanInterp.Improvisation
