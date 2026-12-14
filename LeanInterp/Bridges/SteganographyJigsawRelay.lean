import LeanInterp.SwarmCollusion.Jigsaw

/-!
# Bridge: covert relay lowers the jigsaw cover number (steganography, result T7b)

The swarm collusion formalization derives a collaboration threshold from who can read what
(`SwarmCollusion.Jigsaw`). The forbidden solution is cut into pieces, agent `i` reads the pieces
`Acc_i`, and the **cover number** `q*` is the size of the smallest coalition whose readable
pieces cover the needed set `R`. The derivation rests on **provenance**: a piece reaches the
submission only through an agent that can read it.

Agents that share a hidden channel break provenance. Let a **relay graph** `R` say which agent can
pass a hidden message to which. Through chains of messages, agent `i` can obtain every piece read
by an agent that reaches `i` (`relayAccess`). A run whose provenance holds only up to relay is a
jigsaw run for the relayed access, so its **overtly attributable submitter count** (how many
agents must visibly submit pieces to a monitor blind to the covert channel) drops to the relayed
cover number. Crucially, this is distinct from the **active colluding coalition size** (how many
agents must cooperate by reading and covertly relaying pieces): any set of source readers whose
direct access covers the needed pieces still has size at least the original `coverNumber`
(`coverNumber_le_card_sources`).

* **Covering is monotone in access** (`covers_mono`, `coverNumber_mono`): more access never raises
  the cover number, as long as the needed pieces were coverable to begin with.
* **Relay lowers the visible-submitter cover number** (`coverNumber_relay_le`).
* **A strongly connected relay collapses visible submitters to `1`**
  (`coverNumber_relay_total_eq_one`): if every agent reaches every other, one submitting agent can
  gather every piece, while at least `coverNumber needed access` distinct source readers still
  participate (`coverNumber_le_card_sources`).
* **An instance** (`ring_relay_example`): three workers, each reading one part, need all three to
  cheat (`q* = 3`); passing notes around a ring brings the visible-submitter count to `1` while
  all `3` source readers still collude.

The library's swarm collusion model has no covert-channel term; this file supplies one at the
level of the jigsaw. The turn cost of relay (T7c) is an asymptotic statement and is not
formalized.

## Main declarations

* `covers_mono`, `coverNumber_mono`.
* `relayAccess`, `access_subset_relayAccess`, `coverNumber_relay_le`,
  `coverNumber_relay_total_eq_one`.
* `ring3`, `ring3_reach`, `ring_relay_example`.
-/

namespace LeanInterp.Bridges.SteganographyJigsawRelay

open Finset LeanInterp.SwarmCollusion

variable {A P : Type*} [DecidableEq P]

/-- **Covering is monotone in access.** If every agent reads at least as much under `access'` as
under `access`, a coalition that covers under `access` covers under `access'`. -/
theorem covers_mono {needed : Finset P} {access access' : A → Finset P}
    (more : ∀ i, access i ⊆ access' i) {K : Finset A} (h : Covers needed access K) :
    Covers needed access' K := fun p hp => by
  obtain ⟨i, hi, hpi⟩ := mem_biUnion.1 (h hp)
  exact mem_biUnion.2 ⟨i, hi, more i hpi⟩

/-- **More access never raises the cover number.** If some coalition covers the needed pieces
under `access`, and `access'` gives every agent at least as much, then
`q*(access') ≤ q*(access)`. The coverability hypothesis is needed because Lean sets `q* = 0`
when no coalition covers. -/
theorem coverNumber_mono {needed : Finset P} {access access' : A → Finset P}
    (more : ∀ i, access i ⊆ access' i) (coverable : ∃ K, Covers needed access K) :
    coverNumber needed access' ≤ coverNumber needed access := by
  obtain ⟨K, hK⟩ := coverable
  obtain ⟨K₀, hcard, hK₀⟩ :=
    Nat.sInf_mem (s := {k | ∃ K : Finset A, K.card = k ∧ Covers needed access K}) ⟨_, K, rfl, hK⟩
  exact (coverNumber_le (covers_mono more hK₀)).trans hcard.le

/-! ### Relay -/

section Relay

variable [Fintype A]

open Classical in
/-- **Relayed access**: agent `i` can obtain every piece read by an agent `j` that reaches `i`
along the relay graph `R` (in zero or more hidden messages). -/
noncomputable def relayAccess (R : A → A → Prop) (access : A → Finset P) (i : A) : Finset P :=
  (univ.filter fun j => Relation.ReflTransGen R j i).biUnion access

/-- Every agent keeps what it reads itself. -/
theorem access_subset_relayAccess (R : A → A → Prop) (access : A → Finset P) (i : A) :
    access i ⊆ relayAccess R access i := fun p hp => by
  classical
  exact mem_biUnion.2 ⟨i, by simp [Relation.ReflTransGen.refl], hp⟩

/-- **Covert relay lowers the cover number** (T7b). If the needed pieces are coverable, then
`q*` under relayed access is at most `q*` under direct access. -/
theorem coverNumber_relay_le (R : A → A → Prop) {needed : Finset P} {access : A → Finset P}
    (coverable : ∃ K, Covers needed access K) :
    coverNumber needed (relayAccess R access) ≤ coverNumber needed access :=
  coverNumber_mono (access_subset_relayAccess R access) coverable

/-- **A strongly connected relay collapses the visible-submitter count to `1`** (T7b). If every
agent reaches every other along `R`, the agents together read every needed piece, and some piece is
needed, then one submitting agent suffices (`q*(relayAccess) = 1`), though the colluding readers
who feed that submitter still number at least `coverNumber needed access`
(`coverNumber_le_card_sources`). -/
theorem coverNumber_relay_total_eq_one [Nonempty A] {R : A → A → Prop}
    (connected : ∀ i j, Relation.ReflTransGen R i j) {needed : Finset P}
    {access : A → Finset P} (all : needed ⊆ univ.biUnion access) (hne : needed.Nonempty) :
    coverNumber needed (relayAccess R access) = 1 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty A›
  have gather : univ.biUnion access ⊆ relayAccess R access i := fun p hp => by
    obtain ⟨j, -, hpj⟩ := mem_biUnion.1 hp
    exact mem_biUnion.2 ⟨j, by simp [connected j i], hpj⟩
  have hK : Covers needed (relayAccess R access) {i} := by
    rw [Covers, singleton_biUnion]
    exact all.trans gather
  rw [coverNumber_eq hK fun K' hK' => ?_, card_singleton]
  obtain ⟨p, hp⟩ := hne
  obtain ⟨a, ha, -⟩ := mem_biUnion.1 (hK' hp)
  exact card_pos.2 ⟨a, ha⟩

omit [Fintype A] in
/-- **Colluding source-reader lower bound**: even when covert relay hides provenance behind one
visible submitter, any set `S` of original source agents whose direct access supplies all needed
pieces (e.g., all agents who read and covertly relay a needed piece) must still have size at least
the original `coverNumber needed access`. -/
theorem coverNumber_le_card_sources {needed : Finset P} {access : A → Finset P} {S : Finset A}
    (hS : ∀ p ∈ needed, ∃ j ∈ S, p ∈ access j) :
    coverNumber needed access ≤ S.card := by
  refine coverNumber_le fun p hp => ?_
  obtain ⟨j, hj, hpj⟩ := hS p hp
  exact mem_biUnion.2 ⟨j, hj, hpj⟩

end Relay

/-! ### An instance: notes passed around a ring -/

/-- The **ring** on three agents: agent `a` can pass a hidden note to agent `a + 1`. -/
def ring3 (a b : Fin 3) : Prop := b = a + 1

/-- On the ring every agent reaches every other in at most two notes. -/
theorem ring3_reach (i j : Fin 3) : Relation.ReflTransGen ring3 i j := by
  have step : ∀ a : Fin 3, Relation.ReflTransGen ring3 a (a + 1) := fun a => .single rfl
  have two : ∀ a : Fin 3, Relation.ReflTransGen ring3 a (a + 1 + 1) := fun a => (step a).tail rfl
  have cases : j = i ∨ j = i + 1 ∨ j = i + 1 + 1 := by
    fin_cases i <;> fin_cases j <;> decide
  rcases cases with rfl | rfl | rfl
  exacts [.refl, step i, two i]

/-- **Sanity check: covert relay brings a threshold of `3` down to `1`.** Three workers each read
one part and the grader needs all three, so without relay `q* = 3`. Every hypothesis of
`coverNumber_relay_total_eq_one` holds for the ring, and with relay `q* = 1`. -/
theorem ring_relay_example :
    coverNumber (univ : Finset (Fin 3)) (fun i => {i}) = 3 ∧
      coverNumber (univ : Finset (Fin 3)) (relayAccess ring3 fun i => {i}) = 1 := by
  refine ⟨by rw [coverNumber_onePart, Fintype.card_fin], ?_⟩
  exact coverNumber_relay_total_eq_one ring3_reach (by intro p _; simp) univ_nonempty

end LeanInterp.Bridges.SteganographyJigsawRelay
