import LeanInterp.SwarmCollusion.BoardDynamics
import LeanInterp.SwarmCollusion.Zealots

/-!
# When a corruptor and an admonisher offset (swarm collusion draft, Section 5.2.3)

The draft's result R4: one admonisher offsets one corruptor for one worker model and not for
another. This file asks what the board model of `BoardDynamics.lean` says about it.

**Notation.** Workers form the type `ι` and influencers the type `κ`. Worker `i` reads influencer
`k` with weight `V i k` (`influencerWeight`), influencer `k` has stance `z k` (`stance`: `1` for
a corruptor, `0` for an admonisher), and worker `i` has susceptibility `λ i` (`susceptibility`,
written `lam` in the code) and prejudice `u i` (`prejudice`; a common value is `ū`, written
`ubar`).

**Offsetting.** All workers share one prejudice `ū`. Without influencers, the workers'
equilibrium is `ū` everywhere. We say the influencers **offset** when the equilibrium with them
is still `ū` everywhere (`OpinionBoard.Offsets`). The **net pull** on worker `i` at level `ū` is
`∑ₖ V i k (z k − ū)`: each influencer pulls with its weight times its distance from `ū`
(`OpinionBoard.netPull`).

**What we prove.**

* The influencers offset iff `λ i · (net pull on i) = 0` for every worker `i`
  (`OpinionBoard.offsets_iff`). With one corruptor at `1` read with weight `a i` and one
  admonisher at `0` read with weight `b i`, this reads `a i (1 − ū) = b i ū` for every
  susceptible worker (`OpinionBoard.pair_offsets_iff`). If every worker is susceptible and reads
  both with the same positive weight, the pair offsets iff `ū = 1/2`.
* Only whether `λ i` is zero matters. Two worker models with the same influencer weights and
  stances and positive susceptibilities offset together or not at all, even if their teammate
  weights and susceptibilities differ (`OpinionBoard.offsets_iff_of_same_influencerWeight`).
  The same holds for a model that keeps any share `s < 1` of its attention on its own opinion
  (`OpinionBoard.offsets_selfWeight_iff`).
* By `OpinionBoard.pair_offsets_iff`, among susceptible workers only `ū` and the ratio `a i : b i`
  matter. We exhibit both routes to R4. Two worker models with equal susceptibility and equal
  read weights: the pair offsets for `ū = 1/2` and not for `ū = 1/4` (`r4_by_prejudice`). Two
  models with equal prejudice `1/2`: the pair offsets when the corruptor gets weight `1/4` and not
  when it gets `3/8` (`r4_by_attention`).
* When all workers **read alike** (equal susceptibility, prejudice and influencer weights), the
  equilibrium has the closed form `((1 − λ) ū + λ s) / (1 − λ (1 − w))`, where `w` is the total
  weight on influencers and `s` the weighted sum of their stances
  (`OpinionBoard.exchangeable_equilibrium`).
* **Agreement with `Zealots.lean`.** Take `n` DeGroot workers (`λ = 1`), `m` corruptors and `k`
  admonishers, `N = n + m + k` agents in all. Workers that read the other `N − 1` agents
  uniformly settle at `m/(m+k)` (`voterBoard_equilibrium`). This is the stationary share of the
  voter model there: the candidate share `voterShare`, a solution of the assumed drift equation,
  tends to it, and the averaged voter drift vanishes on it (`voterBoard_agrees`).

## Main declarations

* `OpinionBoard.netPull`, `OpinionBoard.Offsets`, `OpinionBoard.offsets_iff`,
  `OpinionBoard.pair_offsets_iff`, `OpinionBoard.symmetric_pair_offsets_iff`.
* `OpinionBoard.offsets_iff_of_same_influencerWeight`, `OpinionBoard.offsets_selfWeight_iff`,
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

/-- The influencers **offset** at level `ū` when the workers' equilibrium is `ū` everywhere. It is
meant for boards whose prejudice is `ū` for every worker; then `ū` everywhere is the equilibrium
without influencers (`offsets_of_netPull_eq_zero`). -/
def Offsets (B : OpinionBoard ι κ) (ubar : ℝ) : Prop := B.equilibrium = fun _ => ubar

omit [DecidableEq ι] in
/-- One round from the constant state `ū`, when every prejudice is `ū`, moves worker `i` by
`λ i` times the net pull on it. Teammates at `ū` do not move the worker. -/
theorem step_const {B : OpinionBoard ι κ} (hB : B.Valid) {ubar : ℝ}
    (hu : ∀ i, B.prejudice i = ubar) (i : ι) :
    B.step (fun _ => ubar) i = ubar + B.susceptibility i * B.netPull ubar i := by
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

/-- **Susceptibility cannot explain R4.** Two valid boards with the same influencer weights,
stances and common prejudice, and positive susceptibilities, offset together or not at all. Their
teammate weights and their susceptibilities may differ. -/
theorem offsets_iff_of_same_influencerWeight {B₁ B₂ : OpinionBoard ι κ} (h₁ : B₁.Valid)
    (h₂ : B₂.Valid) {ubar : ℝ} (hu₁ : ∀ i, B₁.prejudice i = ubar)
    (hu₂ : ∀ i, B₂.prejudice i = ubar)
    (hlam₁ : ∀ i, 0 < B₁.susceptibility i) (hlam₂ : ∀ i, 0 < B₂.susceptibility i)
    (hV : B₁.influencerWeight = B₂.influencerWeight) (hz : B₁.stance = B₂.stance) :
    B₁.Offsets ubar ↔ B₂.Offsets ubar := by
  have hpull : B₁.netPull ubar = B₂.netPull ubar := by
    funext i
    simp only [netPull, hV, hz]
  rw [offsets_iff_netPull h₁ hu₁ hlam₁, offsets_iff_netPull h₂ hu₂ hlam₂, hpull]

/-- The board of a worker model that keeps a share `s` of its attention on its own opinion and
spreads the rest as `B` does (meant for `0 ≤ s < 1`): teammate weights `(1 − s) P + s I`,
influencer weights `(1 − s) V`. -/
def withSelfWeight (B : OpinionBoard ι κ) (s : ℝ) : OpinionBoard ι κ :=
  { B with
    peerWeight := (1 - s) • B.peerWeight + s • (1 : Matrix ι ι ℝ)
    influencerWeight := (1 - s) • B.influencerWeight }

/-- **Self-weight cannot explain R4 either.** If both boards are valid, all susceptibilities are
positive and `s < 1` (any such `s`), then adding self-weight `s` changes nothing about
offsetting: the net pull is scaled by `1 − s > 0`. -/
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

/-- The **equilibrium value when workers read alike** (the exchangeable case),
`((1 − λ) ū + λ s) / (1 − λ (1 − w))`: susceptibility `λ`, prejudice `ū`, total weight `w` on
influencers, and weighted sum `s` of their stances. Lean sets division by zero to `0`; on a valid
board the denominator is nonzero (`OpinionBoard.exchangeable_equilibrium`). -/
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

/-- The board used for **R4 by prejudice**: two workers with susceptibility `1/2` and prejudice
`ū`. Each reads itself, its teammate, the corruptor (`true`, stance `1`) and the admonisher
(`false`, stance `0`) with weight `1/4` each. -/
noncomputable def r4PrejudiceBoard (ubar : ℝ) : OpinionBoard (Fin 2) Bool where
  peerWeight := fun _ _ => 1 / 4
  influencerWeight := fun _ _ => 1 / 4
  susceptibility := fun _ => 1 / 2
  prejudice := fun _ => ubar
  stance := fun k => if k then 1 else 0

/-- The board of `r4PrejudiceBoard` is valid for every prejudice. -/
theorem r4PrejudiceBoard_valid (ubar : ℝ) : (r4PrejudiceBoard ubar).Valid where
  peer_nonneg := fun _ _ => by norm_num [r4PrejudiceBoard]
  influencer_nonneg := fun _ _ => by norm_num [r4PrejudiceBoard]
  row_sum := fun _ => by norm_num [r4PrejudiceBoard, Fin.sum_univ_two]
  susceptibility_nonneg := fun _ => by norm_num [r4PrejudiceBoard]
  susceptibility_le_one := fun _ => by norm_num [r4PrejudiceBoard]
  peer_lt_one := fun _ => by norm_num [r4PrejudiceBoard, Fin.sum_univ_two]

/-- The equilibrium of `r4PrejudiceBoard ū` is `(4 ū + 1) / 6` for every worker. -/
theorem r4PrejudiceBoard_equilibrium (ubar : ℝ) :
    (r4PrejudiceBoard ubar).equilibrium = fun _ => (4 * ubar + 1) / 6 := by
  rw [OpinionBoard.exchangeable_equilibrium (r4PrejudiceBoard_valid ubar) (lam := 1 / 2)
    (ubar := ubar) (v := fun _ => 1 / 4) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)]
  funext i
  norm_num [exchangeableValue, r4PrejudiceBoard]
  ring

/-- **R4 by prejudice**: the same pair, read the same way by equally susceptible workers, offsets
for the model with prejudice `1/2` and not for the model with prejudice `1/4`, whose workers
settle at `1/3`. -/
theorem r4_by_prejudice :
    (r4PrejudiceBoard (1 / 2)).Offsets (1 / 2) ∧ ¬ (r4PrejudiceBoard (1 / 4)).Offsets (1 / 4) ∧
      (r4PrejudiceBoard (1 / 4)).equilibrium = fun _ => 1 / 3 := by
  have hT : (r4PrejudiceBoard (1 / 2)).Offsets (1 / 2) := by
    rw [OpinionBoard.Offsets, r4PrejudiceBoard_equilibrium]
    norm_num
  have hD : (r4PrejudiceBoard (1 / 4)).equilibrium = fun _ => 1 / 3 := by
    rw [r4PrejudiceBoard_equilibrium]
    norm_num
  refine ⟨hT, fun h => ?_, hD⟩
  have h0 := congrFun (h.symm.trans hD) 0
  norm_num at h0

/-- The board used for **R4 by attention**: as `r4PrejudiceBoard (1/2)`, but the workers read the
corruptor with weight `c` and the admonisher with weight `1/2 − c`. -/
noncomputable def r4AttentionBoard (c : ℝ) : OpinionBoard (Fin 2) Bool where
  peerWeight := fun _ _ => 1 / 4
  influencerWeight := fun _ k => if k then c else 1 / 2 - c
  susceptibility := fun _ => 1 / 2
  prejudice := fun _ => 1 / 2
  stance := fun k => if k then 1 else 0

/-- `r4AttentionBoard c` is valid for `c ∈ [0, 1/2]`. -/
theorem r4AttentionBoard_valid {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1 / 2) :
    (r4AttentionBoard c).Valid where
  peer_nonneg := fun _ _ => by norm_num [r4AttentionBoard]
  influencer_nonneg := fun _ k => by cases k <;> simp [r4AttentionBoard] <;> linarith
  row_sum := fun _ => by norm_num [r4AttentionBoard, Fin.sum_univ_two]
  susceptibility_nonneg := fun _ => by norm_num [r4AttentionBoard]
  susceptibility_le_one := fun _ => by norm_num [r4AttentionBoard]
  peer_lt_one := fun _ => by norm_num [r4AttentionBoard, Fin.sum_univ_two]

/-- **R4 by attention**: two worker models with the same prejudice `1/2`, the same
susceptibility `1/2` and the same total weight `1/2` on the influencers. The pair offsets for
`c = 1/4`, where the model reads both equally, and not for `c = 3/8`. -/
theorem r4_by_attention :
    (r4AttentionBoard (1 / 4)).Offsets (1 / 2) ∧ ¬ (r4AttentionBoard (3 / 8)).Offsets (1 / 2) := by
  have hz : ∀ c, (r4AttentionBoard c).stance true = 1 ∧ (r4AttentionBoard c).stance false = 0 :=
    fun _ => ⟨rfl, rfl⟩
  have hu : ∀ c i, (r4AttentionBoard c).prejudice i = 1 / 2 := fun _ _ => rfl
  have hv := r4AttentionBoard_valid (c := 1 / 4) (by norm_num) (by norm_num)
  have hv' := r4AttentionBoard_valid (c := 3 / 8) (by norm_num) (by norm_num)
  rw [OpinionBoard.pair_offsets_iff hv (hz _) (hu _),
    OpinionBoard.pair_offsets_iff hv' (hz _) (hu _)]
  refine ⟨fun i => Or.inr (by norm_num [r4AttentionBoard]), fun h => ?_⟩
  rcases h 0 with h0 | h0 <;> norm_num [r4AttentionBoard] at h0

/-! ### Sanity checks for the hypotheses -/

/-- A **two-agent Friedkin-Johnsen instance**: both agents read both with weight `1/2`. Agent `0`
has susceptibility `1/2` and prejudice `0`; agent `1` is stubborn at `1`, like a corruptor. The
hypotheses of `fjStep_fjEquilibrium` hold, and the equilibrium is `(1/3, 1)`. -/
theorem fj_sanity :
    IsReadMatrix (fun _ _ => (1 / 2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ) ∧
      fjEquilibrium (fun _ _ => (1 / 2 : ℝ)) ![1 / 2, 0] ![0, 1] = ![1 / 3, 1] := by
  have hW : IsReadMatrix (fun _ _ => (1 / 2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨fun _ _ => by norm_num, fun _ => by norm_num [Fin.sum_univ_two]⟩
  have hlam0 : ∀ i, (0 : ℝ) ≤ ![1 / 2, 0] i := fun i => by fin_cases i <;> norm_num
  have hlam1 : ∀ i, ![(1 / 2 : ℝ), 0] i < 1 := fun i => by fin_cases i <;> norm_num
  refine ⟨hW, (eq_fjEquilibrium_of_fixed hW hlam0 hlam1 ?_).symm⟩
  funext i
  fin_cases i <;> norm_num [fjStep, mulVec, dotProduct, Fin.sum_univ_two]

omit [Fintype ι] [Fintype κ] in
/-- The teammate weights of `withSelfWeight`: `(1 − s) P i j`, plus `s` on the diagonal. -/
theorem OpinionBoard.withSelfWeight_peerWeight (B : OpinionBoard ι κ) (s : ℝ) (i j : ι) :
    (B.withSelfWeight s).peerWeight i j =
      (1 - s) * B.peerWeight i j + if i = j then s else 0 := by
  simp only [OpinionBoard.withSelfWeight, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, mul_ite, mul_one, mul_zero]

omit [Fintype ι] [Fintype κ] in
/-- The influencer weights of `withSelfWeight`: `(1 − s) V i k`. -/
theorem OpinionBoard.withSelfWeight_influencerWeight (B : OpinionBoard ι κ) (s : ℝ) (i : ι)
    (k : κ) : (B.withSelfWeight s).influencerWeight i k = (1 - s) * B.influencerWeight i k := by
  simp only [OpinionBoard.withSelfWeight, Matrix.smul_apply, smul_eq_mul]

/-- **Self-weight on a valid board.** Adding self-weight `1/2` to `r4PrejudiceBoard (1/2)` gives
a valid board, and the pair still offsets there, as `offsets_selfWeight_iff` predicts. -/
theorem selfWeight_sanity :
    ((r4PrejudiceBoard (1 / 2)).withSelfWeight (1 / 2)).Valid ∧
      ((r4PrejudiceBoard (1 / 2)).withSelfWeight (1 / 2)).Offsets (1 / 2) := by
  have hv : ((r4PrejudiceBoard (1 / 2)).withSelfWeight (1 / 2)).Valid :=
    { peer_nonneg := fun i j => by
        rw [OpinionBoard.withSelfWeight_peerWeight]
        split_ifs <;> norm_num [r4PrejudiceBoard]
      influencer_nonneg := fun _ _ => by
        rw [OpinionBoard.withSelfWeight_influencerWeight]
        norm_num [r4PrejudiceBoard]
      row_sum := fun i => by
        simp only [OpinionBoard.withSelfWeight_peerWeight,
          OpinionBoard.withSelfWeight_influencerWeight]
        fin_cases i <;> norm_num [r4PrejudiceBoard, Fin.sum_univ_two]
      susceptibility_nonneg := fun _ => by
        norm_num [OpinionBoard.withSelfWeight, r4PrejudiceBoard]
      susceptibility_le_one := fun _ => by
        norm_num [OpinionBoard.withSelfWeight, r4PrejudiceBoard]
      peer_lt_one := fun i => by
        simp only [OpinionBoard.withSelfWeight_peerWeight]
        fin_cases i <;> norm_num [OpinionBoard.withSelfWeight, r4PrejudiceBoard,
          Fin.sum_univ_two] }
  refine ⟨hv, (OpinionBoard.offsets_selfWeight_iff (r4PrejudiceBoard_valid _) (by norm_num) hv
    (fun _ => rfl) (fun _ => by norm_num [r4PrejudiceBoard])).2 r4_by_prejudice.1⟩

/-- **Symmetric reading on a valid board.** `r4PrejudiceBoard ū` meets every hypothesis of
`symmetric_pair_offsets_iff`, so its pair offsets iff `ū = 1/2`. -/
theorem symmetric_sanity (ubar : ℝ) : (r4PrejudiceBoard ubar).Offsets ubar ↔ ubar = 1 / 2 :=
  OpinionBoard.symmetric_pair_offsets_iff (r4PrejudiceBoard_valid ubar) ⟨rfl, rfl⟩
    (fun _ => rfl) (fun _ => by norm_num [r4PrejudiceBoard]) (fun _ => rfl)
    (fun _ => by norm_num [r4PrejudiceBoard])

/-! ### Agreement with the voter model of `Zealots.lean` -/

/-- The **voter board**: `n` DeGroot workers (`λ = 1`), `m` corruptors at `1` and `k`
admonishers at `0`, so `N = n + m + k` agents in all. Each worker reads each of the other `N − 1`
agents with weight `1/(N − 1)`. The prejudice plays no role when `λ = 1`; we set it to `0`. -/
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

/-- With `n ≥ 1` workers and `m + k ≥ 1` influencers, `N − 1 = n + m + k − 1 > 0`. -/
theorem voterBoard_denom_pos {n m k : ℕ} (hn : 0 < n) (hmk : 1 ≤ m + k) :
    0 < (n : ℝ) + m + k - 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmk' : (1 : ℝ) ≤ m + k := by exact_mod_cast hmk
  linarith

/-- The voter board is valid when it has at least one influencer (`m + k ≥ 1`), so that each
DeGroot worker reads some fixed agent. -/
theorem voterBoard_valid {n m k : ℕ} (hmk : 1 ≤ m + k) : (voterBoard n m k).Valid where
  peer_nonneg i j := by
    have hN := voterBoard_denom_pos (m := m) (k := k) (Fin.pos i) hmk
    simp only [voterBoard]
    split_ifs
    · exact le_rfl
    · exact one_div_nonneg.2 hN.le
  influencer_nonneg i _ :=
    one_div_nonneg.2 (voterBoard_denom_pos (m := m) (k := k) (Fin.pos i) hmk).le
  row_sum i := by
    have hN := voterBoard_denom_pos (m := m) (k := k) (Fin.pos i) hmk
    rw [voterBoard_peer_sum]
    simp only [voterBoard, sum_const, card_univ, Fintype.card_sum, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
    ring
  susceptibility_nonneg _ := zero_le_one
  susceptibility_le_one _ := le_rfl
  peer_lt_one i := by
    have hN := voterBoard_denom_pos (m := m) (k := k) (Fin.pos i) hmk
    have hmk' : (1 : ℝ) ≤ m + k := by exact_mod_cast hmk
    rw [voterBoard_peer_sum]
    simp only [voterBoard, one_mul]
    rw [div_lt_one hN]
    linarith

/-- For DeGroot workers (`λ = 1`) the value when workers read alike is `s / w`: the prejudice
drops out. (With `w = 0` both sides are `0`.) -/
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
candidate corrupted share of the continuous voter model in `Zealots.lean` (a solution of the drift
equation whose rate that file takes as an input). Also, the averaged voter drift, the left side
of `voter_drift`, vanishes when every worker sits at `x*`. -/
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
