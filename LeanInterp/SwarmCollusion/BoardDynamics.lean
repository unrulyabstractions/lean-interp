import Mathlib

/-!
# Opinion dynamics on the shared board (swarm collusion draft, Section 4)

In the draft, agents talk through one shared message board. Each round a worker reads at most 10
posts and writes at most 2. Influencers read without limit. This file gives the board a linear
opinion model, the **Friedkin-Johnsen model**, and proves that its equilibrium exists, is unique
and is the limit of the rounds.

**The idea.** Each agent `i` holds an opinion `x i`, a number such as its inclination to cheat.
A **read matrix** `W` says how much weight `i` gives to what agent `j` posts. Its entries are
nonnegative and each row sums to `1`. Agent `i` also has a **prejudice** `u i`, the opinion it
would hold alone, and a **susceptibility** `λ i ∈ [0, 1]` to its peers. One round replaces `x i`
by `(1 − λ i) u i + λ i (W x) i`. A **stubborn** agent has `λ i = 0` and never moves: we model
a corruptor as a stubborn agent at `1` and an admonisher as a stubborn agent at `0`. With
`λ = 1` everywhere the model is **DeGroot averaging**.

**What we prove.**

* A general fact. If every row of `A` has absolute sum at most `ρ < 1`, then `x ↦ A x + c`
  shrinks sup-norm distances by `ρ`. So `1 − A` is invertible, `(1 − A)⁻¹ c` is the unique fixed
  point, and the iterates reach it at rate `ρ^t` (`RowContraction`, `norm_iterate_sub_le`,
  `tendsto_iterate_equilibrium`).
* On all agents, with `λ i < 1` for every `i`, the equilibrium is
  `x* = (1 − Λ W)⁻¹ (1 − Λ) u` with `Λ = diag λ`, and the rounds converge to it from any start
  (`fjEquilibrium`, `fjStep_fjEquilibrium`, `tendsto_fjStep_iterate`). A stubborn agent sits at
  its prejudice (`fjEquilibrium_stubborn`).
* On the workers alone, with the influencers held fixed (`OpinionBoard`), the same holds under a
  weaker condition: `λ i` may be `1` as long as worker `i` gives some weight to an influencer
  (`OpinionBoard.Valid`). The equilibrium is `(1 − Λ P)⁻¹ ((1 − Λ) u + Λ V z)`, where `P` holds
  the weights on teammates, `V` the weights on influencers and `z` their stances
  (`OpinionBoard.equilibrium`, `OpinionBoard.tendsto_iterate`). This form covers DeGroot
  workers.

`BoardOffset.lean` derives when a corruptor and an admonisher offset, and `BoardDilution.lean`
how read caps dilute influencers.

## Main declarations

* `RowContraction`, `affineStep`, `affineEquilibrium`, `isUnit_one_sub`, `affineStep_equilibrium`,
  `eq_equilibrium_of_fixed`, `norm_iterate_sub_le`, `tendsto_iterate_equilibrium`.
* `IsReadMatrix`, `fjStep`, `fjEquilibrium`, `fjStep_fjEquilibrium`, `tendsto_fjStep_iterate`.
* `OpinionBoard`, `OpinionBoard.Valid`, `OpinionBoard.step`, `OpinionBoard.equilibrium`,
  `OpinionBoard.step_equilibrium`, `OpinionBoard.tendsto_iterate`.
-/

namespace LeanInterp.SwarmCollusion

open Matrix Finset Filter Topology

variable {ι : Type*} [Fintype ι]

/-! ### Affine maps that contract in the sup norm -/

/-- **A contraction certificate.** The rate `ρ` lies in `[0, 1)` and every row of `A` has
absolute sum at most `ρ`. Then `x ↦ A x + c` shrinks sup-norm distances by the factor `ρ`. -/
structure RowContraction (A : Matrix ι ι ℝ) (ρ : ℝ) : Prop where
  /-- The rate is nonnegative. -/
  nonneg : 0 ≤ ρ
  /-- The rate is below one. -/
  lt_one : ρ < 1
  /-- Every row has absolute sum at most the rate. -/
  row_le : ∀ i, ∑ j, |A i j| ≤ ρ

/-- **One round of an affine dynamics**: `x ↦ A x + c`. -/
def affineStep (A : Matrix ι ι ℝ) (c x : ι → ℝ) : ι → ℝ := A *ᵥ x + c

/-- The **candidate equilibrium** `(1 − A)⁻¹ c`. It is the unique fixed point when `A` has a
contraction certificate (`affineStep_equilibrium`, `eq_equilibrium_of_fixed`). -/
noncomputable def affineEquilibrium [DecidableEq ι] (A : Matrix ι ι ℝ) (c : ι → ℝ) : ι → ℝ :=
  (1 - A)⁻¹ *ᵥ c

namespace RowContraction

variable {A : Matrix ι ι ℝ} {ρ : ℝ}

/-- Each coordinate of `A v` is at most `ρ ‖v‖` in absolute value, so `‖A v‖ ≤ ρ ‖v‖` in the
sup norm. -/
theorem norm_mulVec_le (h : RowContraction A ρ) (v : ι → ℝ) : ‖A *ᵥ v‖ ≤ ρ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg h.nonneg (norm_nonneg v))).2 fun i => ?_
  have hcoord : ∀ j, |A i j * v j| ≤ |A i j| * ‖v‖ := fun j => by
    rw [abs_mul, ← Real.norm_eq_abs (v j)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
  calc ‖(A *ᵥ v) i‖ = |∑ j, A i j * v j| := by rw [Real.norm_eq_abs]; rfl
    _ ≤ ∑ j, |A i j * v j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * ‖v‖ := sum_le_sum fun j _ => hcoord j
    _ = (∑ j, |A i j|) * ‖v‖ := (sum_mul _ _ _).symm
    _ ≤ ρ * ‖v‖ := mul_le_mul_of_nonneg_right (h.row_le i) (norm_nonneg v)

/-- A vector that `A` leaves fixed is zero: `‖v‖ ≤ ρ ‖v‖` with `ρ < 1` forces `‖v‖ = 0`. -/
theorem eq_zero_of_mulVec_eq_self (h : RowContraction A ρ) {v : ι → ℝ} (hv : A *ᵥ v = v) :
    v = 0 := by
  have hle := h.norm_mulVec_le v
  rw [hv] at hle
  have hnorm : ‖v‖ = 0 := by nlinarith [norm_nonneg v, h.lt_one]
  exact norm_eq_zero.1 hnorm

/-- **`1 − A` is invertible.** Its kernel is trivial by `eq_zero_of_mulVec_eq_self`. -/
theorem isUnit_one_sub [DecidableEq ι] (h : RowContraction A ρ) : IsUnit (1 - A) := by
  rw [← mulVec_injective_iff_isUnit]
  intro v w hvw
  simp only [sub_mulVec, one_mulVec] at hvw
  have hfix : A *ᵥ (v - w) = v - w := by
    rw [mulVec_sub]
    exact (sub_eq_sub_iff_sub_eq_sub.1 hvw).symm
  exact sub_eq_zero.1 (h.eq_zero_of_mulVec_eq_self hfix)

/-- The candidate equilibrium solves `(1 − A) x = c`. -/
theorem one_sub_mulVec_equilibrium [DecidableEq ι] (h : RowContraction A ρ) (c : ι → ℝ) :
    (1 - A) *ᵥ affineEquilibrium A c = c := by
  rw [affineEquilibrium, mulVec_mulVec,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h.isUnit_one_sub), one_mulVec]

/-- **The equilibrium exists**: `(1 − A)⁻¹ c` is a fixed point of `x ↦ A x + c`. -/
theorem affineStep_equilibrium [DecidableEq ι] (h : RowContraction A ρ) (c : ι → ℝ) :
    affineStep A c (affineEquilibrium A c) = affineEquilibrium A c := by
  have hsolve := h.one_sub_mulVec_equilibrium c
  rw [sub_mulVec, one_mulVec] at hsolve
  rw [affineStep]
  conv_lhs => arg 2; rw [← hsolve]
  exact add_sub_cancel _ _

/-- One round brings any state closer to the equilibrium: the gap is mapped by `A`. -/
theorem affineStep_sub_equilibrium [DecidableEq ι] (h : RowContraction A ρ) (c x : ι → ℝ) :
    affineStep A c x - affineEquilibrium A c = A *ᵥ (x - affineEquilibrium A c) := by
  conv_lhs => rw [← h.affineStep_equilibrium c]
  rw [affineStep, affineStep, mulVec_sub]
  abel

/-- **The equilibrium is unique**: every fixed point of `x ↦ A x + c` is `(1 − A)⁻¹ c`. -/
theorem eq_equilibrium_of_fixed [DecidableEq ι] (h : RowContraction A ρ) {c x : ι → ℝ}
    (hx : affineStep A c x = x) : x = affineEquilibrium A c := by
  have hgap := h.affineStep_sub_equilibrium c x
  rw [hx] at hgap
  exact sub_eq_zero.1 (h.eq_zero_of_mulVec_eq_self hgap.symm)

/-- **Geometric convergence**: after `t` rounds the sup-norm distance to the equilibrium is at
most `ρ^t` times the starting distance. -/
theorem norm_iterate_sub_le [DecidableEq ι] (h : RowContraction A ρ) (c x : ι → ℝ) (t : ℕ) :
    ‖(affineStep A c)^[t] x - affineEquilibrium A c‖ ≤ ρ ^ t * ‖x - affineEquilibrium A c‖ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', h.affineStep_sub_equilibrium, pow_succ']
    calc ‖A *ᵥ ((affineStep A c)^[t] x - affineEquilibrium A c)‖
        ≤ ρ * ‖(affineStep A c)^[t] x - affineEquilibrium A c‖ := h.norm_mulVec_le _
      _ ≤ ρ * (ρ ^ t * ‖x - affineEquilibrium A c‖) := mul_le_mul_of_nonneg_left ih h.nonneg
      _ = ρ * ρ ^ t * ‖x - affineEquilibrium A c‖ := by ring

/-- **The iterates converge to the equilibrium** from every starting state. -/
theorem tendsto_iterate_equilibrium [DecidableEq ι] (h : RowContraction A ρ) (c x : ι → ℝ) :
    Tendsto (fun t => (affineStep A c)^[t] x) atTop (𝓝 (affineEquilibrium A c)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hgeom : Tendsto (fun t : ℕ => ρ ^ t * ‖x - affineEquilibrium A c‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.nonneg h.lt_one).mul_const
      ‖x - affineEquilibrium A c‖
  exact squeeze_zero (fun t => norm_nonneg _) (h.norm_iterate_sub_le c x) hgeom

end RowContraction

omit [Fintype ι] in
/-- On a finite set, numbers in `[0, 1)` have a common bound `ρ < 1`. -/
theorem exists_rate_of_lt_one [Finite ι] (f : ι → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i < 1) :
    ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ i, f i ≤ ρ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, le_rfl, zero_lt_one, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_max f
    exact ⟨f i₀, h0 i₀, h1 i₀, hi₀⟩

/-! ### The Friedkin-Johnsen model on all agents -/

/-- A **read matrix**: nonnegative weights, each row summing to `1`. Row `i` says how agent `i`
splits its attention over the posts of the agents. -/
structure IsReadMatrix (W : Matrix ι ι ℝ) : Prop where
  /-- Weights are nonnegative. -/
  nonneg : ∀ i j, 0 ≤ W i j
  /-- Each row sums to one. -/
  row_sum : ∀ i, ∑ j, W i j = 1

/-- **One Friedkin-Johnsen round**: agent `i` moves to `(1 − λ i) u i + λ i (W x) i`, a blend of
its prejudice `u i` and what it reads. -/
def fjStep (W : Matrix ι ι ℝ) (lam u x : ι → ℝ) : ι → ℝ :=
  fun i => (1 - lam i) * u i + lam i * (W *ᵥ x) i

/-- The **Friedkin-Johnsen equilibrium** `x* = (1 − Λ W)⁻¹ (1 − Λ) u`, with `Λ = diag λ`. -/
noncomputable def fjEquilibrium [DecidableEq ι] (W : Matrix ι ι ℝ) (lam u : ι → ℝ) : ι → ℝ :=
  (1 - diagonal lam * W)⁻¹ *ᵥ ((1 - diagonal lam) *ᵥ u)

/-- A Friedkin-Johnsen round is the affine step with matrix `Λ W` and offset `(1 − Λ) u`. -/
theorem fjStep_eq_affineStep [DecidableEq ι] (W : Matrix ι ι ℝ) (lam u : ι → ℝ) :
    fjStep W lam u = affineStep (diagonal lam * W) ((1 - diagonal lam) *ᵥ u) := by
  funext x i
  simp only [fjStep, affineStep, Pi.add_apply, sub_mulVec, one_mulVec, Pi.sub_apply,
    mulVec_diagonal, ← mulVec_mulVec]
  ring

/-- The equilibrium of the Friedkin-Johnsen model is the general `affineEquilibrium`. -/
theorem fjEquilibrium_eq [DecidableEq ι] (W : Matrix ι ι ℝ) (lam u : ι → ℝ) :
    fjEquilibrium W lam u = affineEquilibrium (diagonal lam * W) ((1 - diagonal lam) *ᵥ u) := rfl

/-- With a read matrix and susceptibilities in `[0, ρ]`, the matrix `Λ W` has rate `ρ`: row `i`
has absolute sum exactly `λ i`. -/
theorem rowContraction_fj [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : IsReadMatrix W) {lam : ι → ℝ}
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hlam0 : ∀ i, 0 ≤ lam i) (hlam : ∀ i, lam i ≤ ρ) :
    RowContraction (diagonal lam * W) ρ := by
  refine ⟨hρ0, hρ1, fun i => ?_⟩
  have hrow : ∑ j, |(diagonal lam * W) i j| = lam i := by
    simp only [diagonal_mul, abs_mul, abs_of_nonneg (hlam0 i), abs_of_nonneg (hW.nonneg i _),
      ← mul_sum, hW.row_sum i, mul_one]
  rw [hrow]
  exact hlam i

/-- With every susceptibility in `[0, 1)`, some single rate `ρ < 1` certifies `Λ W`. -/
theorem exists_rowContraction_fj [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : IsReadMatrix W)
    {lam : ι → ℝ} (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∀ i, lam i < 1) :
    ∃ ρ, RowContraction (diagonal lam * W) ρ := by
  obtain ⟨ρ, hρ0, hρ1, hle⟩ := exists_rate_of_lt_one lam hlam0 hlam1
  exact ⟨ρ, rowContraction_fj hW hρ0 hρ1 hlam0 hle⟩

/-- **The Friedkin-Johnsen equilibrium exists**: it is a fixed point of the round. -/
theorem fjStep_fjEquilibrium [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : IsReadMatrix W)
    {lam : ι → ℝ} (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∀ i, lam i < 1) (u : ι → ℝ) :
    fjStep W lam u (fjEquilibrium W lam u) = fjEquilibrium W lam u := by
  obtain ⟨ρ, hρ⟩ := exists_rowContraction_fj hW hlam0 hlam1
  rw [fjStep_eq_affineStep]
  exact hρ.affineStep_equilibrium _

/-- **The Friedkin-Johnsen equilibrium is unique.** -/
theorem eq_fjEquilibrium_of_fixed [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : IsReadMatrix W)
    {lam : ι → ℝ} (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∀ i, lam i < 1) {u x : ι → ℝ}
    (hx : fjStep W lam u x = x) : x = fjEquilibrium W lam u := by
  obtain ⟨ρ, hρ⟩ := exists_rowContraction_fj hW hlam0 hlam1
  rw [fjStep_eq_affineStep] at hx
  exact hρ.eq_equilibrium_of_fixed hx

/-- **The rounds converge to the Friedkin-Johnsen equilibrium** from every starting state. -/
theorem tendsto_fjStep_iterate [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : IsReadMatrix W)
    {lam : ι → ℝ} (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∀ i, lam i < 1) (u x : ι → ℝ) :
    Tendsto (fun t => (fjStep W lam u)^[t] x) atTop (𝓝 (fjEquilibrium W lam u)) := by
  obtain ⟨ρ, hρ⟩ := exists_rowContraction_fj hW hlam0 hlam1
  rw [fjStep_eq_affineStep]
  exact hρ.tendsto_iterate_equilibrium _ x

/-- **A stubborn agent sits at its prejudice.** If `λ i = 0`, then `x* i = u i`. This is how a
corruptor at `1` and an admonisher at `0` enter the model. -/
theorem fjEquilibrium_stubborn [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : IsReadMatrix W)
    {lam : ι → ℝ} (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∀ i, lam i < 1) (u : ι → ℝ) {i : ι}
    (hi : lam i = 0) : fjEquilibrium W lam u i = u i := by
  have hfix := congrFun (fjStep_fjEquilibrium hW hlam0 hlam1 u) i
  simp only [fjStep, hi, sub_zero, one_mul, zero_mul, add_zero] at hfix
  exact hfix.symm

/-! ### The board seen from the workers -/

/-- **The board seen from the workers.** Workers `ι` update; influencers `κ` hold fixed
stances. Worker `i` gives weight `peerWeight i j` to the posts of teammate `j` and
`influencerWeight i k` to the posts of influencer `k`. A corruptor has stance `1`, an
admonisher stance `0`. -/
structure OpinionBoard (ι κ : Type*) where
  /-- Weight that worker `i` gives to the posts of worker `j` (the matrix `P`). -/
  peerWeight : Matrix ι ι ℝ
  /-- Weight that worker `i` gives to the posts of influencer `k` (the matrix `V`). -/
  influencerWeight : Matrix ι κ ℝ
  /-- Susceptibility `λ i` of worker `i` to what it reads. -/
  susceptibility : ι → ℝ
  /-- Prejudice `u i`: the opinion worker `i` would hold alone. -/
  prejudice : ι → ℝ
  /-- Stance `z k` of influencer `k`: `1` for a corruptor, `0` for an admonisher. -/
  stance : κ → ℝ

namespace OpinionBoard

variable {κ : Type*} [Fintype κ] (B : OpinionBoard ι κ)

/-- The **influencer pressure** on worker `i`: `(V z) i = ∑ₖ V i k z k`. -/
def pressure (i : ι) : ℝ := ∑ k, B.influencerWeight i k * B.stance k

/-- **One round for the workers**: `x i ↦ (1 − λ i) u i + λ i ((P x) i + (V z) i)`. -/
def step (x : ι → ℝ) : ι → ℝ :=
  fun i => (1 - B.susceptibility i) * B.prejudice i +
    B.susceptibility i * ((B.peerWeight *ᵥ x) i + B.pressure i)

/-- **A valid board.** Weights are nonnegative, each worker's weights on teammates and
influencers sum to `1`, susceptibilities lie in `[0, 1]`, and `λ i ∑ⱼ P i j < 1`. The last
condition holds when `λ i < 1`, or when `λ i = 1` and worker `i` reads some influencer. -/
structure Valid : Prop where
  /-- Weights on teammates are nonnegative. -/
  peer_nonneg : ∀ i j, 0 ≤ B.peerWeight i j
  /-- Weights on influencers are nonnegative. -/
  influencer_nonneg : ∀ i k, 0 ≤ B.influencerWeight i k
  /-- Each worker's weights sum to one. -/
  row_sum : ∀ i, ∑ j, B.peerWeight i j + ∑ k, B.influencerWeight i k = 1
  /-- Susceptibilities are nonnegative. -/
  susceptibility_nonneg : ∀ i, 0 ≤ B.susceptibility i
  /-- Susceptibilities are at most one. -/
  susceptibility_le_one : ∀ i, B.susceptibility i ≤ 1
  /-- The weight a worker moves along with its teammates is below one. -/
  peer_lt_one : ∀ i, B.susceptibility i * ∑ j, B.peerWeight i j < 1

variable [DecidableEq ι]

/-- The matrix `Λ P` of the workers' round. -/
def peerMatrix : Matrix ι ι ℝ := diagonal B.susceptibility * B.peerWeight

/-- The constant part `(1 − Λ) u + Λ V z` of the workers' round. -/
def drive : ι → ℝ := fun i => (1 - B.susceptibility i) * B.prejudice i +
  B.susceptibility i * B.pressure i

/-- The **workers' equilibrium** `x* = (1 − Λ P)⁻¹ ((1 − Λ) u + Λ V z)`. -/
noncomputable def equilibrium : ι → ℝ :=
  affineEquilibrium B.peerMatrix B.drive

/-- The workers' round is the affine step with matrix `Λ P` and offset `(1 − Λ) u + Λ V z`. -/
theorem step_eq_affineStep : B.step = affineStep B.peerMatrix B.drive := by
  funext x i
  simp only [step, affineStep, peerMatrix, drive, Pi.add_apply, ← mulVec_mulVec,
    mulVec_diagonal]
  ring

/-- A valid board has a contraction certificate: row `i` of `Λ P` has absolute sum
`λ i ∑ⱼ P i j < 1`. -/
theorem Valid.exists_isContraction {B : OpinionBoard ι κ} (hB : B.Valid) :
    ∃ ρ, RowContraction B.peerMatrix ρ := by
  have hrow : ∀ i, ∑ j, |B.peerMatrix i j| = B.susceptibility i * ∑ j, B.peerWeight i j :=
    fun i => by
      simp only [peerMatrix, diagonal_mul, abs_mul, abs_of_nonneg (hB.susceptibility_nonneg i),
        abs_of_nonneg (hB.peer_nonneg i _), ← mul_sum]
  have hnonneg : ∀ i, 0 ≤ B.susceptibility i * ∑ j, B.peerWeight i j := fun i =>
    mul_nonneg (hB.susceptibility_nonneg i) (sum_nonneg fun j _ => hB.peer_nonneg i j)
  obtain ⟨ρ, hρ0, hρ1, hle⟩ := exists_rate_of_lt_one _ hnonneg hB.peer_lt_one
  exact ⟨ρ, hρ0, hρ1, fun i => (hrow i).symm ▸ hle i⟩

/-- **The workers' equilibrium exists**: it is a fixed point of the round. -/
theorem step_equilibrium {B : OpinionBoard ι κ} (hB : B.Valid) :
    B.step B.equilibrium = B.equilibrium := by
  obtain ⟨ρ, hρ⟩ := hB.exists_isContraction
  rw [step_eq_affineStep]
  exact hρ.affineStep_equilibrium _

/-- **The workers' equilibrium is unique.** -/
theorem eq_equilibrium_of_fixed {B : OpinionBoard ι κ} (hB : B.Valid) {x : ι → ℝ}
    (hx : B.step x = x) : x = B.equilibrium := by
  obtain ⟨ρ, hρ⟩ := hB.exists_isContraction
  rw [step_eq_affineStep] at hx
  exact hρ.eq_equilibrium_of_fixed hx

/-- **The workers' rounds converge to the equilibrium** from every starting state. -/
theorem tendsto_iterate {B : OpinionBoard ι κ} (hB : B.Valid) (x : ι → ℝ) :
    Tendsto (fun t => B.step^[t] x) atTop (𝓝 B.equilibrium) := by
  obtain ⟨ρ, hρ⟩ := hB.exists_isContraction
  rw [step_eq_affineStep]
  exact hρ.tendsto_iterate_equilibrium _ x

/-- A state is the equilibrium exactly when one round leaves it in place. -/
theorem eq_equilibrium_iff {B : OpinionBoard ι κ} (hB : B.Valid) {x : ι → ℝ} :
    x = B.equilibrium ↔ B.step x = x :=
  ⟨fun hx => hx ▸ step_equilibrium hB, eq_equilibrium_of_fixed hB⟩

end OpinionBoard

end LeanInterp.SwarmCollusion
