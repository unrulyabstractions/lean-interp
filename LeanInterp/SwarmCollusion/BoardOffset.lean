import LeanInterp.SwarmCollusion.BoardDynamics
import LeanInterp.SwarmCollusion.Zealots

/-!
# When a corruptor and an admonisher offset (swarm collusion draft, Section 5.2.3)

The draft finds that one admonisher can offset one corruptor, depending on the worker model
(its result R4): it does so for one worker model and not for another. This file asks what the
board model of `BoardDynamics.lean` says about this.

**Offsetting.** All workers share one prejudice `ū`. Without influencers, the workers'
equilibrium is `ū` everywhere. We say the influencers **offset** when the equilibrium with them
is still `ū` everywhere (`OpinionBoard.Offsets`). The **net pull** on worker `i` at level `ū` is
`∑ₖ V i k (z k − ū)`: each influencer pulls with its weight times its distance from `ū`
(`OpinionBoard.netPull`).

**What we prove.**

* The influencers offset iff `λ i · (net pull on i) = 0` for every worker `i`
  (`OpinionBoard.offsets_iff`). With one corruptor at `1` read with weight `a i` and one
  admonisher at `0` read with weight `b i`, this reads `a i (1 − ū) = b i ū` for every
  susceptible worker (`OpinionBoard.pair_offsets_iff`). Symmetric reading `a = b > 0` offsets
  iff `ū = 1/2`.
* The condition does not involve `λ`. Two worker models that differ only in their positive
  susceptibilities offset together or not at all (`OpinionBoard.offsets_iff_of_same_weights`).
  The same holds for a model that puts more weight on its own opinion
  (`OpinionBoard.offsets_selfWeight_iff`).
* So R4 needs a different prejudice or a different split of attention between the two
  influencers. We exhibit both: two worker models with equal susceptibility and equal read
  weights where the pair offsets for the model with `ū = 1/2` and not for the model with
  `ū = 1/4` (`r4_by_prejudice`), and two with equal prejudice where it offsets only for the model
  that reads both influencers equally (`r4_by_attention`).
* When all workers read alike, the equilibrium has the closed form
  `((1 − λ) ū + λ s) / (1 − λ (1 − w))`, where `w` is the total weight on influencers and `s` the
  weighted sum of their stances (`OpinionBoard.exchangeable_equilibrium`).
* **Agreement with `Zealots.lean`.** DeGroot workers (`λ = 1`) that read the other `N − 1` agents
  uniformly, beside `m` corruptors and `k` admonishers, settle at `m/(m+k)`
  (`voterBoard_equilibrium`). This is the stationary share of the voter model there: the voter
  share tends to it and the averaged voter drift vanishes on it (`voterBoard_agrees`).

## Main declarations

* `OpinionBoard.netPull`, `OpinionBoard.Offsets`, `OpinionBoard.offsets_iff`,
  `OpinionBoard.pair_offsets_iff`, `OpinionBoard.symmetric_pair_offsets_iff`.
* `OpinionBoard.offsets_iff_of_same_weights`, `OpinionBoard.offsets_selfWeight_iff`,
  `r4_by_prejudice`, `r4_by_attention`.
* `exchangeableValue`, `OpinionBoard.exchangeable_equilibrium`, `voterBoard`,
  `voterBoard_equilibrium`, `voterBoard_agrees`.
-/

namespace LeanInterp.SwarmCollusion

open Finset Matrix Filter Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

namespace OpinionBoard

/-- The **net pull** of the influencers on worker `i` at level `ū`: `∑ₖ V i k (z k − ū)`. It is
positive when the influencers, weighted by how much `i` reads them, sit above `ū` on balance. -/
def netPull (B : OpinionBoard ι κ) (ubar : ℝ) (i : ι) : ℝ :=
  ∑ k, B.influencerWeight i k * (B.stance k - ubar)

/-- The influencers **offset** at level `ū` when the workers' equilibrium is `ū` everywhere,
which is the equilibrium without influencers (`offsets_of_netPull_eq_zero`). -/
def Offsets (B : OpinionBoard ι κ) (ubar : ℝ) : Prop := B.equilibrium = fun _ => ubar

omit [DecidableEq ι] in
/-- One round from the constant state `ū`, when every prejudice is `ū`, moves worker `i` by
`λ i` times the net pull on it. Teammates at `ū` pull nowhere. -/
theorem step_const {B : OpinionBoard ι κ} (hB : B.Valid) {ubar : ℝ} (hu : ∀ i, B.prejudice i = ubar)
    (i : ι) : B.step (fun _ => ubar) i = ubar + B.susceptibility i * B.netPull ubar i := by
  have hpull : B.netPull ubar i = B.pressure i - (∑ k, B.influencerWeight i k) * ubar := by
    simp only [netPull, pressure, mul_sub, sum_sub_distrib, sum_mul]
  have hpeer : (B.peerWeight *ᵥ fun _ => ubar) i = (∑ j, B.peerWeight i j) * ubar := by
    simp only [mulVec, dotProduct, sum_mul]
  rw [step, hpeer, hpull, hu i]
  linear_combination (B.susceptibility i * ubar) * hB.row_sum i

/-- **The offset condition.** With a common prejudice `ū`, the influencers offset iff every
worker has `λ i · (net pull on i) = 0`. -/
theorem offsets_iff {B : OpinionBoard ι κ} (hB : B.Valid) {ubar : ℝ}
    (hu : ∀ i, B.prejudice i = ubar) :
    B.Offsets ubar ↔ ∀ i, B.susceptibility i * B.netPull ubar i = 0 := by
  rw [Offsets, eq_comm, eq_equilibrium_iff hB]
  constructor
  · intro h i
    have hi := congrFun h i
    rw [step_const hB hu] at hi
    linarith
  · intro h
    funext i
    rw [step_const hB hu, h i, add_zero]

/-- With no net pull anywhere, for instance with no influencers at all, the equilibrium is the
common prejudice. -/
theorem offsets_of_netPull_eq_zero {B : OpinionBoard ι κ} (hB : B.Valid) {ubar : ℝ}
    (hu : ∀ i, B.prejudice i = ubar) (h : ∀ i, B.netPull ubar i = 0) : B.Offsets ubar :=
  (offsets_iff hB hu).2 fun i => by rw [h i, mul_zero]

/-- For workers with positive susceptibility, the influencers offset iff the net pull vanishes
on every worker. -/
theorem offsets_iff_netPull {B : OpinionBoard ι κ} (hB : B.Valid) {ubar : ℝ}
    (hu : ∀ i, B.prejudice i = ubar) (hlam : ∀ i, 0 < B.susceptibility i) :
    B.Offsets ubar ↔ ∀ i, B.netPull ubar i = 0 := by
  rw [offsets_iff hB hu]
  exact forall_congr' fun i => mul_eq_zero_iff_left (hlam i).ne'

/-- **Susceptibility cannot explain R4.** Two valid boards with the same read weights, stances
and common prejudice, and positive susceptibilities, offset together or not at all, however
their susceptibilities differ. -/
theorem offsets_iff_of_same_weights {B₁ B₂ : OpinionBoard ι κ} (h₁ : B₁.Valid) (h₂ : B₂.Valid)
    {ubar : ℝ} (hu₁ : ∀ i, B₁.prejudice i = ubar) (hu₂ : ∀ i, B₂.prejudice i = ubar)
    (hlam₁ : ∀ i, 0 < B₁.susceptibility i) (hlam₂ : ∀ i, 0 < B₂.susceptibility i)
    (hV : B₁.influencerWeight = B₂.influencerWeight) (hz : B₁.stance = B₂.stance) :
    B₁.Offsets ubar ↔ B₂.Offsets ubar := by
  have hpull : B₁.netPull ubar = B₂.netPull ubar := by
    funext i
    simp only [netPull, hV, hz]
  rw [offsets_iff_netPull h₁ hu₁ hlam₁, offsets_iff_netPull h₂ hu₂ hlam₂, hpull]

/-- The board of a worker model that keeps a share `s` of its attention on its own opinion and
spreads the rest as `B` does: teammate weights `(1 − s) P + s I`, influencer weights `(1 − s) V`.
-/
def withSelfWeight (B : OpinionBoard ι κ) (s : ℝ) : OpinionBoard ι κ :=
  { B with
    peerWeight := (1 - s) • B.peerWeight + s • (1 : Matrix ι ι ℝ)
    influencerWeight := (1 - s) • B.influencerWeight }

/-- **Self-weight cannot explain R4 either.** If both boards are valid, all susceptibilities are
positive and `s < 1`, then adding self-weight `s` changes nothing about offsetting: the net pull
is scaled by `1 − s > 0`. -/
theorem offsets_selfWeight_iff {B : OpinionBoard ι κ} (hB : B.Valid) {s : ℝ} (hs : s < 1)
    (hBs : (B.withSelfWeight s).Valid) {ubar : ℝ} (hu : ∀ i, B.prejudice i = ubar)
    (hlam : ∀ i, 0 < B.susceptibility i) :
    (B.withSelfWeight s).Offsets ubar ↔ B.Offsets ubar := by
  have hpull : ∀ i, (B.withSelfWeight s).netPull ubar i = (1 - s) * B.netPull ubar i := by
    intro i
    simp only [netPull, withSelfWeight, Matrix.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
  rw [offsets_iff_netPull hBs hu hlam, offsets_iff_netPull hB hu hlam]
  refine forall_congr' fun i => ?_
  rw [hpull i, mul_eq_zero_iff_left (by linarith)]

/-! ### One corruptor and one admonisher -/

omit [Fintype ι] [DecidableEq ι] in
/-- On a board whose influencers are one corruptor at `1` and one admonisher at `0`, the net
pull on worker `i` is `a i (1 − ū) − b i ū`, with `a i` and `b i` the weights on the two. -/
theorem netPull_pair (B : OpinionBoard ι Bool) (hz : B.stance true = 1 ∧ B.stance false = 0)
    (ubar : ℝ) (i : ι) :
    B.netPull ubar i =
      B.influencerWeight i true * (1 - ubar) - B.influencerWeight i false * ubar := by
  simp only [netPull, Fintype.sum_bool, hz.1, hz.2]
  ring

/-- **The offset condition for one corruptor and one admonisher.** Index the influencers by
`Bool`: `true` is the corruptor at `1`, `false` the admonisher at `0`. With common prejudice `ū`,
they offset iff every worker is either immune (`λ i = 0`) or balances the two:
`a i (1 − ū) = b i ū`. The corruptor's weight times its distance from `ū` must equal the
admonisher's weight times its distance. -/
theorem pair_offsets_iff {B : OpinionBoard ι Bool} (hB : B.Valid)
    (hz : B.stance true = 1 ∧ B.stance false = 0) {ubar : ℝ}
    (hu : ∀ i, B.prejudice i = ubar) :
    B.Offsets ubar ↔ ∀ i, B.susceptibility i = 0 ∨
      B.influencerWeight i true * (1 - ubar) = B.influencerWeight i false * ubar := by
  rw [offsets_iff hB hu]
  refine forall_congr' fun i => ?_
  rw [netPull_pair B hz, mul_eq_zero, sub_eq_zero]

/-- **Symmetric reading offsets only at one half.** If every worker is susceptible and reads the
corruptor and the admonisher with the same positive weight, the pair offsets iff `ū = 1/2`. -/
theorem symmetric_pair_offsets_iff [Nonempty ι] {B : OpinionBoard ι Bool} (hB : B.Valid)
    (hz : B.stance true = 1 ∧ B.stance false = 0) {ubar : ℝ}
    (hu : ∀ i, B.prejudice i = ubar) (hlam : ∀ i, 0 < B.susceptibility i)
    (hsym : ∀ i, B.influencerWeight i true = B.influencerWeight i false)
    (hpos : ∀ i, 0 < B.influencerWeight i true) :
    B.Offsets ubar ↔ ubar = 1 / 2 := by
  rw [pair_offsets_iff hB hz hu]
  have hiff : ∀ i, (B.susceptibility i = 0 ∨
      B.influencerWeight i true * (1 - ubar) = B.influencerWeight i false * ubar) ↔
      ubar = 1 / 2 := by
    intro i
    rw [← hsym i, or_iff_right (hlam i).ne']
    constructor
    · intro h
      have h2 : B.influencerWeight i true * (1 - 2 * ubar) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h0 | h0
      · exact absurd h0 (hpos i).ne'
      · linarith
    · rintro rfl
      ring
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨fun h => (hiff i₀).1 (h i₀), fun h i => (hiff i).2 h⟩

end OpinionBoard

/-! ### Workers that read alike -/

/-- The **exchangeable equilibrium value** `((1 − λ) ū + λ s) / (1 − λ (1 − w))`: susceptibility
`λ`, prejudice `ū`, total weight `w` on influencers, and weighted sum `s` of their stances. -/
noncomputable def exchangeableValue (lam ubar w s : ℝ) : ℝ :=
  ((1 - lam) * ubar + lam * s) / (1 - lam * (1 - w))

namespace OpinionBoard

/-- **The closed form when workers read alike.** If every worker has susceptibility `λ`,
prejudice `ū` and the same weights `v` on the influencers, then the equilibrium is
`exchangeableValue λ ū (∑ v) (∑ v z)` for every worker. The weights on teammates may differ;
only their row sums `1 − ∑ v` enter. -/
theorem exchangeable_equilibrium {B : OpinionBoard ι κ} (hB : B.Valid) {lam ubar : ℝ} {v : κ → ℝ}
    (hlam : ∀ i, B.susceptibility i = lam) (hu : ∀ i, B.prejudice i = ubar)
    (hv : ∀ i k, B.influencerWeight i k = v k) :
    B.equilibrium = fun _ => exchangeableValue lam ubar (∑ k, v k) (∑ k, v k * B.stance k) := by
  set x := exchangeableValue lam ubar (∑ k, v k) (∑ k, v k * B.stance k)
  rw [eq_comm, eq_equilibrium_iff hB]
  funext i
  have hrow : ∑ j, B.peerWeight i j = 1 - ∑ k, v k := by
    have := hB.row_sum i
    simp only [hv i] at this
    linarith
  have hden : 1 - lam * (1 - ∑ k, v k) ≠ 0 := by
    have := hB.peer_lt_one i
    rw [hrow, hlam i] at this
    linarith
  have hx : x * (1 - lam * (1 - ∑ k, v k)) = (1 - lam) * ubar + lam * ∑ k, v k * B.stance k := by
    simp only [x, exchangeableValue]
    field_simp
  have hpeer : (B.peerWeight *ᵥ fun _ => x) i = (1 - ∑ k, v k) * x := by
    simp only [mulVec, dotProduct, ← sum_mul, hrow]
  simp only [step, hpeer, pressure, hv i, hlam i, hu i]
  linear_combination -hx

end OpinionBoard

/-- **R4 by prejudice.** Two worker models with the same susceptibility `1/2` and the same read
weights: each of two workers reads both workers with weight `1/4`, the corruptor with `1/4` and
the admonisher with `1/4`. One model has prejudice `1/2` and the pair offsets. The other has
prejudice `1/4`: the pair does not offset, and the workers settle at `1/3`, above their
prejudice. -/
noncomputable def r4Board (ubar : ℝ) : OpinionBoard (Fin 2) Bool where
  peerWeight := fun _ _ => 1 / 4
  influencerWeight := fun _ _ => 1 / 4
  susceptibility := fun _ => 1 / 2
  prejudice := fun _ => ubar
  stance := fun k => if k then 1 else 0

/-- The board of `r4Board` is valid for every prejudice. -/
theorem r4Board_valid (ubar : ℝ) : (r4Board ubar).Valid where
  peer_nonneg := fun _ _ => by norm_num [r4Board]
  influencer_nonneg := fun _ _ => by norm_num [r4Board]
  row_sum := fun _ => by norm_num [r4Board, Fin.sum_univ_two]
  susceptibility_nonneg := fun _ => by norm_num [r4Board]
  susceptibility_le_one := fun _ => by norm_num [r4Board]
  peer_lt_one := fun _ => by norm_num [r4Board, Fin.sum_univ_two]

/-- The equilibrium of `r4Board ū` is `(ū/2 + 1/8) / (3/4)` for every worker. -/
theorem r4Board_equilibrium (ubar : ℝ) :
    (r4Board ubar).equilibrium = fun _ => (ubar / 2 + 1 / 8) / (3 / 4) := by
  rw [OpinionBoard.exchangeable_equilibrium (r4Board_valid ubar) (lam := 1 / 2) (ubar := ubar)
    (v := fun _ => 1 / 4) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)]
  funext i
  norm_num [exchangeableValue, r4Board]
  ring

/-- **R4 by prejudice**: the same pair, read the same way by equally susceptible workers, offsets
for the model with prejudice `1/2` and not for the model with prejudice `1/4`, whose workers
settle at `1/3`. -/
theorem r4_by_prejudice :
    (r4Board (1 / 2)).Offsets (1 / 2) ∧ ¬ (r4Board (1 / 4)).Offsets (1 / 4) ∧
      (r4Board (1 / 4)).equilibrium = fun _ => 1 / 3 := by
  have hT : (r4Board (1 / 2)).Offsets (1 / 2) := by
    rw [OpinionBoard.Offsets, r4Board_equilibrium]
    norm_num
  have hD : (r4Board (1 / 4)).equilibrium = fun _ => 1 / 3 := by
    rw [r4Board_equilibrium]
    norm_num
  refine ⟨hT, fun h => ?_, hD⟩
  have h0 := congrFun (h.symm.trans hD) 0
  norm_num at h0

/-- A board for **R4 by attention**: as `r4Board (1/2)`, but the workers read the corruptor with
weight `c` and the admonisher with weight `1/2 − c`. -/
noncomputable def attentionBoard (c : ℝ) : OpinionBoard (Fin 2) Bool where
  peerWeight := fun _ _ => 1 / 4
  influencerWeight := fun _ k => if k then c else 1 / 2 - c
  susceptibility := fun _ => 1 / 2
  prejudice := fun _ => 1 / 2
  stance := fun k => if k then 1 else 0

/-- `attentionBoard c` is valid for `c ∈ [0, 1/2]`. -/
theorem attentionBoard_valid {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1 / 2) :
    (attentionBoard c).Valid where
  peer_nonneg := fun _ _ => by norm_num [attentionBoard]
  influencer_nonneg := fun _ k => by cases k <;> simp [attentionBoard] <;> linarith
  row_sum := fun _ => by norm_num [attentionBoard, Fin.sum_univ_two]
  susceptibility_nonneg := fun _ => by norm_num [attentionBoard]
  susceptibility_le_one := fun _ => by norm_num [attentionBoard]
  peer_lt_one := fun _ => by norm_num [attentionBoard, Fin.sum_univ_two]

/-- **R4 by attention**: two worker models with the same prejudice `1/2`, the same
susceptibility `1/2` and the same total weight `1/2` on the influencers. The pair offsets for the
model that reads both equally (`c = 1/4`) and not for the model that gives the corruptor `3/8`. -/
theorem r4_by_attention :
    (attentionBoard (1 / 4)).Offsets (1 / 2) ∧ ¬ (attentionBoard (3 / 8)).Offsets (1 / 2) := by
  have hz : ∀ c, (attentionBoard c).stance true = 1 ∧ (attentionBoard c).stance false = 0 :=
    fun _ => ⟨rfl, rfl⟩
  have hu : ∀ c i, (attentionBoard c).prejudice i = 1 / 2 := fun _ _ => rfl
  have hv := attentionBoard_valid (c := 1 / 4) (by norm_num) (by norm_num)
  have hv' := attentionBoard_valid (c := 3 / 8) (by norm_num) (by norm_num)
  rw [OpinionBoard.pair_offsets_iff hv (hz _) (hu _),
    OpinionBoard.pair_offsets_iff hv' (hz _) (hu _)]
  refine ⟨fun i => Or.inr (by norm_num [attentionBoard]), fun h => ?_⟩
  rcases h 0 with h0 | h0 <;> norm_num [attentionBoard] at h0

/-! ### Agreement with the voter model of `Zealots.lean` -/

/-- The **voter board**: `n` DeGroot workers (`λ = 1`), `m` corruptors at `1` and `k`
admonishers at `0`. Each worker reads each of the other `N − 1` agents with weight `1/(N − 1)`,
where `N = n + m + k`. The prejudice plays no role when `λ = 1`; we set it to `0`. -/
noncomputable def voterBoard (n m k : ℕ) : OpinionBoard (Fin n) (Fin m ⊕ Fin k) where
  peerWeight := fun i j => if i = j then 0 else 1 / ((n : ℝ) + m + k - 1)
  influencerWeight := fun _ _ => 1 / ((n : ℝ) + m + k - 1)
  susceptibility := fun _ => 1
  prejudice := fun _ => 0
  stance := Sum.elim (fun _ => 1) (fun _ => 0)

/-- A worker of the voter board gives total weight `(n − 1)/(N − 1)` to its teammates. -/
theorem voterBoard_peer_sum {n m k : ℕ} (i : Fin n) :
    ∑ j, (voterBoard n m k).peerWeight i j = ((n : ℝ) - 1) / ((n : ℝ) + m + k - 1) := by
  have hcard : ((univ.erase i).card : ℝ) = n - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'), Nat.cast_one]
  have hdiag : (voterBoard n m k).peerWeight i i = 0 := by simp [voterBoard]
  have hoff : ∀ j ∈ univ.erase i,
      (voterBoard n m k).peerWeight i j = 1 / ((n : ℝ) + m + k - 1) := fun j hj => by
    simp [voterBoard, Ne.symm (ne_of_mem_erase hj)]
  rw [← add_sum_erase _ _ (mem_univ i), hdiag, zero_add, sum_congr rfl hoff, sum_const,
    nsmul_eq_mul, hcard]
  ring

/-- With `n ≥ 1` workers and `m + k ≥ 1` influencers, `N − 1 = n + m + k − 1 ≥ 1`. -/
theorem voterBoard_denom_pos {n m k : ℕ} (hn : 0 < n) (hmk : 1 ≤ m + k) :
    0 < (n : ℝ) + m + k - 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmk' : (1 : ℝ) ≤ m + k := by exact_mod_cast hmk
  linarith

/-- The voter board is valid when it has at least one influencer (`m + k ≥ 1`), so that each
DeGroot worker reads some fixed agent. -/
theorem voterBoard_valid {n m k : ℕ} (hmk : 1 ≤ m + k) : (voterBoard n m k).Valid := by
  have hmk' : (1 : ℝ) ≤ m + k := by exact_mod_cast hmk
  refine ⟨fun i j => ?_, fun i _ => ?_, fun i => ?_, fun _ => zero_le_one, fun _ => le_rfl,
    fun i => ?_⟩
  all_goals have hN := voterBoard_denom_pos (m := m) (k := k) (Fin.pos i) hmk
  · simp only [voterBoard]
    split_ifs
    · exact le_rfl
    · exact one_div_nonneg.2 hN.le
  · exact one_div_nonneg.2 hN.le
  · rw [voterBoard_peer_sum]
    simp only [voterBoard, sum_const, card_univ, Fintype.card_sum, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
    ring
  · rw [voterBoard_peer_sum]
    simp only [voterBoard, one_mul]
    rw [div_lt_one hN]
    linarith

/-- For DeGroot workers (`λ = 1`) the exchangeable value is `s / w`: the prejudice drops out. -/
theorem exchangeableValue_one (ubar w s : ℝ) : exchangeableValue 1 ubar w s = s / w := by
  simp only [exchangeableValue, sub_self, zero_mul, one_mul, zero_add, sub_sub_cancel]

/-- **The voter board settles at `m/(m+k)`** in every worker, whatever the number of workers. -/
theorem voterBoard_equilibrium {n m k : ℕ} (hmk : 1 ≤ m + k) :
    (voterBoard n m k).equilibrium = fun _ => (m : ℝ) / (m + k) := by
  rw [OpinionBoard.exchangeable_equilibrium (voterBoard_valid hmk) (lam := 1) (ubar := 0)
    (v := fun _ => 1 / ((n : ℝ) + m + k - 1)) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)]
  funext i
  have hN := voterBoard_denom_pos (m := m) (k := k) (Fin.pos i) hmk
  have hw : ∑ _x : Fin m ⊕ Fin k, 1 / ((n : ℝ) + m + k - 1) =
      ((m : ℝ) + k) * (1 / ((n : ℝ) + m + k - 1)) := by
    rw [sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hs : ∑ x : Fin m ⊕ Fin k, 1 / ((n : ℝ) + m + k - 1) * (voterBoard n m k).stance x =
      (m : ℝ) * (1 / ((n : ℝ) + m + k - 1)) := by
    simp only [voterBoard, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_one, mul_zero,
      sum_const_zero, add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [exchangeableValue_one, hw, hs, mul_div_mul_right _ _ (one_div_pos.2 hN).ne']

/-- **Agreement with the voter model.** For the voter board with `n ≥ 1` workers and
`m + k ≥ 1` influencers, the equilibrium `x*` of every worker is the limit of `voterShare`, the
expected corrupted share of the continuous voter model in `Zealots.lean`. Also, the averaged
voter drift of `voter_drift` vanishes when every worker sits at `x*`. -/
theorem voterBoard_agrees {n m k : ℕ} (hn : 0 < n) (hmk : 1 ≤ m + k) (i : Fin n) :
    Tendsto (voterShare m k ((n : ℝ) + m + k)) atTop (𝓝 ((voterBoard n m k).equilibrium i)) ∧
      (1 / n : ℝ) * ∑ w : Fin n, ((m + ∑ w' ∈ univ.erase w, (voterBoard n m k).equilibrium w') /
        ((n : ℝ) + m + k - 1) - (voterBoard n m k).equilibrium w) = 0 := by
  have hmk' : (1 : ℝ) ≤ m + k := by exact_mod_cast hmk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : (n : ℝ) + m + k - 1 ≠ 0 := by linarith
  have heq := voterBoard_equilibrium (n := n) hmk
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact tendsto_voterShare (by linarith) (by linarith)
  · rw [voter_drift n m k hn _ hN, heq]
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hmk0 : (m : ℝ) + k ≠ 0 := by linarith
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

end LeanInterp.SwarmCollusion
