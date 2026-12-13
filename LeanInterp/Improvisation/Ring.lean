import LeanInterp.Improvisation.CycleCover
import LeanInterp.CategoricalCybernetics.Optic

/-!
# The groove: a delayed ring of listeners circulates its twist

This file formalizes results M9(b), M10 and the parity part of M11 of the improvisation design.

Players sit on a ring of `m + 1` places. Each beat, player `k` hears what player `k - 1` played
on the last beat, translates it through the relation of their edge (add `s k`), and plays the
result. This is the **delayed ring** `x_k(t + 1) = x_{k-1}(t) + s_k`. We build it as a lens
closed by a listening wiring (`Lens.costate`), so it is a Moore ensemble beat: every player
answers the last beat, and the joint beat is always defined. Pressing's reaction time of 400 to
500 ms (1987, p. 8) is the delay that makes mutual listening well defined. With instantaneous
listening, two binary players have no consistent joint play in 2 of 16 profiles.

We prove four facts.

* **Fixed points are global sections.** The ring stands still exactly at an assignment that
  every edge accepts: a global section of the additive family on the cycle.
* **Once around adds the twist.** After `m + 1` beats every player is shifted by the total twist
  `∑ s`. With meanings in `ZMod 2` and an odd twist, every orbit has period dividing `2 (m + 1)`
  and not `m + 1`: the groove never settles yet recurs exactly.
* **The seam circulates.** The out-of-tune set, the edges whose relation the current assignment
  breaks, moves one place per beat.
* **The seam never vanishes.** Over `ZMod 2`, the number of broken edges has the parity of the
  total twist. On the odd cycle of differences every assignment breaks an odd number of contexts.

A gauge (private relabeling `x ↦ x + c`) conjugates the ring to another ring with the same total
twist. Up to relabeling the ring is a rotation (even twist) or the twisted-ring (Johnson, or
Möbius) counter of digital design (odd twist). So this is known mathematics with our reading.

**Where the reading stops.** These agents copy and do not improvise. Pressing's recursion is the
return of a class's defining triple (p. 23), not exact periodicity. A real response is neither
binary nor a function.

## Main declarations

* `Improvisation.ringLens`, `Improvisation.rotate`, `Improvisation.twistedRing`.
* `Improvisation.twistedRing_eq_self_iff`: fixed points are global sections.
* `Improvisation.iterate_twistedRing`, `Improvisation.iterate_twistedRing_once_around`.
* `Improvisation.twistedRing_gauge`, `Improvisation.sum_gaugedTwist`.
* `Improvisation.outOfTune_twistedRing`, `Improvisation.sum_outOfTune`.
* `Improvisation.card_broken_cast`, `Improvisation.differCycle_broken_odd`,
  `Improvisation.differCycle_single_seam_counts` (M11).
* `Improvisation.odd_twist_period`: the period divides `2 (m + 1)` and not `m + 1` (M10).
* `Improvisation.delayedBeat_eq`, `Improvisation.mealy_counts` (M9b).
-/

universe u

namespace LeanInterp.Improvisation

open Finset Fin.NatCast CategoricalCybernetics

variable {m : ℕ} {A : Type u}

/-! ## The ring as a lens closed by a wiring -/

/-- **The ensemble of ring players as one lens.** The state is every player's last cluster, which
each player shows. A player who hears `h` plays `h + s k`: the edge relation applied to what it
heard. -/
def ringLens [Add A] (s : Fin (m + 1) → A) :
    Lens (Fin (m + 1) → A) (Fin (m + 1) → A) (Fin (m + 1) → A) (Fin (m + 1) → A) :=
  ⟨id, fun _ heard ↦ heard + s⟩

/-- **The listening wiring of the ring**: player `k` hears player `k - 1`. -/
def rotate (y : Fin (m + 1) → A) : Fin (m + 1) → A := fun k ↦ y (k - 1)

/-- **The delayed ring** (M10): one ensemble beat, the ring lens closed by the wiring. -/
def twistedRing [Add A] (s : Fin (m + 1) → A) : (Fin (m + 1) → A) → Fin (m + 1) → A :=
  (ringLens s).costate rotate

/-- One beat: player `k` plays what player `k - 1` played, translated by `s k`. -/
theorem twistedRing_apply [Add A] (s : Fin (m + 1) → A) (x : Fin (m + 1) → A) (k : Fin (m + 1)) :
    twistedRing s x k = x (k - 1) + s k := rfl

section Group

variable [AddCommGroup A]

/-- **Fixed points are global sections** (M10). The ring stands still exactly at an assignment
that every edge relation accepts. -/
theorem twistedRing_eq_self_iff (s : Fin (m + 1) → A) (x : Fin (m + 1) → A) :
    twistedRing s x = x ↔ (additive s).IsGlobalSection x := by
  simp only [funext_iff, twistedRing_apply, TranslationFamily.IsGlobalSection, additive,
    Equiv.coe_addRight]
  exact forall_congr' fun _ ↦ eq_comm

/-- After `j` beats, player `k` plays the cluster of player `k - j`, translated by the edges in
between. -/
theorem iterate_twistedRing (s : Fin (m + 1) → A) (x : Fin (m + 1) → A) (j : ℕ)
    (k : Fin (m + 1)) :
    (twistedRing s)^[j] x k = x (k - j) + ∑ i ∈ range j, s (k - i) := by
  induction j generalizing k with
  | zero => simp only [Function.iterate_zero, id, Nat.cast_zero, sub_zero, range_zero, sum_empty,
      add_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply', twistedRing_apply, ih, sum_range_succ', Nat.cast_zero,
      sub_zero, Nat.cast_succ]
    simp only [Nat.cast_succ, sub_sub, add_comm (1 : Fin (m + 1))]
    abel

/-- Summing over the `m + 1` places counted back from `k` sums over every place. -/
theorem sum_range_sub (s : Fin (m + 1) → A) (k : Fin (m + 1)) :
    ∑ i ∈ range (m + 1), s (k - i) = ∑ z, s z := by
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ s (k - i))]
  simp only [Fin.cast_val_eq_self]
  exact Equiv.sum_comp (Equiv.subLeft k) s

/-- **Once around adds the twist** (M10). After `m + 1` beats every player is shifted by the total
twist `∑ s`. -/
theorem iterate_twistedRing_once_around (s : Fin (m + 1) → A) (x : Fin (m + 1) → A) :
    (twistedRing s)^[m + 1] x = fun k ↦ x k + ∑ z, s z := by
  funext k
  rw [iterate_twistedRing, Fin.natCast_self, sub_zero, sum_range_sub]

/-- **The gauged twist**: relabeling by `c` changes edge `k`'s relation by `c (k - 1) - c k`. -/
def gaugedTwist (s c : Fin (m + 1) → A) : Fin (m + 1) → A := fun k ↦ s k + c (k - 1) - c k

/-- **A gauge conjugates the ring to another ring** (M10). Relabeling every player by `c`, then
playing a beat, is a beat of the ring with the gauged twist, then relabeling. -/
theorem twistedRing_gauge (s c x : Fin (m + 1) → A) :
    twistedRing s (x + c) = twistedRing (gaugedTwist s c) x + c := by
  funext k
  simp only [twistedRing_apply, Pi.add_apply, gaugedTwist]
  abel

/-- **A gauge keeps the total twist.** -/
theorem sum_gaugedTwist (s c : Fin (m + 1) → A) : ∑ k, gaugedTwist s c k = ∑ k, s k := by
  have hshift : ∑ k, c (k - 1) = ∑ k, c k := Equiv.sum_comp (Equiv.subRight 1) c
  simp only [gaugedTwist, sum_sub_distrib, sum_add_distrib]
  rw [hshift, add_sub_cancel_right]

/-! ## The seam -/

/-- **How far edge `k` is out of tune** at assignment `x`: zero exactly when the edge relation
holds. -/
def outOfTune (s x : Fin (m + 1) → A) (k : Fin (m + 1)) : A := x k - x (k - 1) - s k

/-- **The seam circulates one place per beat** (M10). After a beat, edge `k` is out of tune exactly
as edge `k - 1` was before. -/
theorem outOfTune_twistedRing (s x : Fin (m + 1) → A) (k : Fin (m + 1)) :
    outOfTune s (twistedRing s x) k = outOfTune s x (k - 1) := by
  simp only [outOfTune, twistedRing_apply]
  abel

/-- The total out-of-tuneness is minus the total twist, whatever the assignment. -/
theorem sum_outOfTune (s x : Fin (m + 1) → A) : ∑ k, outOfTune s x k = -∑ k, s k := by
  have hshift : ∑ k, x (k - 1) = ∑ k, x k := Equiv.sum_comp (Equiv.subRight 1) x
  simp only [outOfTune, sum_sub_distrib]
  rw [hshift, sub_self, zero_sub]

end Group

/-! ## Binary meanings: parity of the seam and the period -/

/-- **The broken contexts** of an assignment: the edges whose relation it violates. -/
def broken (s x : Fin (m + 1) → ZMod 2) : Finset (Fin (m + 1)) :=
  univ.filter fun k ↦ x k ≠ x (k - 1) + s k

/-- A binary value is `1` exactly when it is nonzero. -/
theorem zmod2_eq_ite (z : ZMod 2) : z = if z ≠ 0 then 1 else 0 := by
  revert z
  decide

/-- **The number of broken contexts has the parity of the total twist** (M11). -/
theorem card_broken_cast (s x : Fin (m + 1) → ZMod 2) :
    ((broken s x).card : ZMod 2) = ∑ k, s k := by
  have hsum := sum_outOfTune s x
  rw [Finset.sum_congr rfl fun k _ ↦ zmod2_eq_ite (outOfTune s x k), sum_boole] at hsum
  have hfilter : (univ.filter fun k ↦ outOfTune s x k ≠ 0) = broken s x := by
    ext k
    simp only [broken, outOfTune, mem_filter, mem_univ, true_and, sub_sub, sub_ne_zero]
  rw [hfilter] at hsum
  rw [hsum, ZMod.neg_eq_self_mod_two]

/-- **On the odd cycle of differences every assignment breaks an odd number of contexts** (M11).
So the seam never vanishes; it can only move. -/
theorem differCycle_broken_odd (hm : Even m) (x : Fin (m + 1) → ZMod 2) :
    Odd (broken (fun _ ↦ 1) x).card := by
  rw [← ZMod.natCast_eq_one_iff_odd, card_broken_cast, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact (ZMod.natCast_eq_one_iff_odd).2 (Even.add_one hm)

/-- **The seam is one context wide in `2 n` ways** (M11, small cases). On the odd cycles of
differences with three and with five aspects, exactly `2 n` assignments break a single context:
two for each place the seam can sit. Checked by enumeration. -/
theorem differCycle_single_seam_counts :
    (univ.filter fun x : Fin 3 → ZMod 2 ↦ (broken (fun _ ↦ 1) x).card = 1).card = 6 ∧
      (univ.filter fun x : Fin 5 → ZMod 2 ↦ (broken (fun _ ↦ 1) x).card = 1).card = 10 := by
  decide

/-- **An odd twist never settles and recurs exactly** (M10). With binary meanings and total twist
`1`, every assignment returns after `2 (m + 1)` beats, but not after `m + 1`. So its least
period divides `2 (m + 1)` and does not divide `m + 1`. -/
theorem odd_twist_period (s : Fin (m + 1) → ZMod 2) (hs : ∑ k, s k = 1) (x : Fin (m + 1) → ZMod 2) :
    Function.minimalPeriod (twistedRing s) x ∣ 2 * (m + 1) ∧
      ¬ Function.minimalPeriod (twistedRing s) x ∣ m + 1 := by
  have honce := iterate_twistedRing_once_around s x
  rw [hs] at honce
  constructor
  · refine Function.isPeriodicPt_iff_minimalPeriod_dvd.1 ?_
    change (twistedRing s)^[2 * (m + 1)] x = x
    rw [two_mul, Function.iterate_add_apply, honce, iterate_twistedRing_once_around, hs]
    funext k
    rw [add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]
  · intro hdvd
    have hper : (twistedRing s)^[m + 1] x = x :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.2 hdvd
    rw [honce] at hper
    have h0 := congrFun hper 0
    simp only [add_eq_left] at h0
    exact one_ne_zero h0

/-- **Sanity check for M10 and M11.** On three players who must each differ from the last, the
total twist is `1`, so `odd_twist_period` applies, and the cycle length is odd, so
`differCycle_broken_odd` applies. -/
theorem triangle_ring_sanity : ∑ _k : Fin 3, (1 : ZMod 2) = 1 ∧ Even 2 := ⟨by decide, even_two⟩

/-! ## Delayed against instantaneous listening -/

/-- **Two delayed listeners** (M9b). Each player shows its last cluster and plays its response
to what it hears. The tensor of the two lenses, closed by the swap wiring, is the joint beat
`(a, b) ↦ (r₁ b, r₂ a)`. It is a total function for every pair of responses. -/
theorem delayedBeat_eq (r₁ r₂ : Bool → Bool) (a b : Bool) :
    ((Lens.tensor (⟨id, fun _ h ↦ r₁ h⟩ : Lens Bool Bool Bool Bool)
        (⟨id, fun _ h ↦ r₂ h⟩ : Lens Bool Bool Bool Bool)).costate Prod.swap) (a, b) =
      (r₁ b, r₂ a) := rfl

/-- **The simultaneous plays** of two instantaneous listeners with responses `r = (r₁, r₂)`: the
pairs `(a, b)` with `a = r₁ b` and `b = r₂ a`. -/
def simultaneousPlays (r : (Bool → Bool) × (Bool → Bool)) : Finset (Bool × Bool) :=
  univ.filter fun ab ↦ ab.fst = r.fst ab.snd ∧ ab.snd = r.snd ab.fst

/-- **Instantaneous listening can fail or fork** (M9b). Simultaneous play needs a fixed point
`a = r₁ b`, `b = r₂ a`. Of the 16 pairs of binary responses, 2 have no simultaneous play and
2 have two. -/
theorem mealy_counts :
    (univ.filter fun r ↦ (simultaneousPlays r).card = 0).card = 2 ∧
      (univ.filter fun r ↦ (simultaneousPlays r).card = 2).card = 2 := by
  decide

end LeanInterp.Improvisation
