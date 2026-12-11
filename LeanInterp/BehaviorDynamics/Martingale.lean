import LeanInterp.BehaviorDynamics.Filtration

/-!
# Behavior along generation is a martingale; forking mass is fixed by the base rate

Theorem 1 of the behavior-dynamics program. Take a behavior `b` scoring finished texts in
`[0, 1]` and let `M t` be its conditional expectation given the prefix of length `t`. At time
`0` this is the **base rate** `p = E[b]`. At time `N` it is `b` itself.

* `IsMartingale F P M`: the process `M` is known at each time and has orthogonal increments
  against everything known earlier.
* `isMartingale_condExp`: the default-behavior process `t ↦ condExp P b t` is a martingale.
  This is the tower property `textDefault_tower` of the Homogenization bridge, written for whole
  texts.
* `sum_sq_increments`: **orthogonality of increments.** The expected squared steps add up:
  `∑_{t<n} E[(M_{t+1} - M_t)²] = E[(M_n - M_0)²]`.
* `forking_mass`: for a behavior in `[0,1]`, the total expected squared step is
  `E[(b - p)²] ≤ p (1 - p)`, with equality for an indicator.
* `expected_forkCount_le`: a **forking step** is one with `|M_{t+1} - M_t| ≥ δ`. The expected
  number of forking steps is at most `p (1 - p) / δ²`. This makes precise the "forking tokens"
  of Bigelow et al. (arXiv 2412.07961).
* `twoFlips_forking`: a non-degenerate example with two fair coin flips.

Hypotheses beyond the statement of the theorem: `P` is a probability vector with full support
(every finished text is possible), and the prefix of length `N` determines the text's score.
-/

namespace LeanInterp.BehaviorDynamics

open Finset

variable {Ω S : Type*} [Fintype Ω]

/-- **A martingale on a prefix filtration.** `M t y` is known at time `t`, and each step
`M (t+1) - M t` has zero `P`-weighted sum against every function known at time `t`. -/
structure IsMartingale (F : PrefixFiltration Ω S) (P : Ω → ℝ) (M : ℕ → Ω → ℝ) : Prop where
  /-- The value at time `t` depends only on the prefix of length `t`. -/
  adapted : ∀ t, F.Known t (M t)
  /-- Each step is orthogonal to everything known at the earlier time. -/
  step : ∀ t g, F.Known t g → ∑ y, P y * (M (t + 1) y - M t y) * g y = 0

namespace IsMartingale

variable {F : PrefixFiltration Ω S} {P : Ω → ℝ} {M : ℕ → Ω → ℝ}

/-- **Many steps.** The increment from time `s` to time `n` is orthogonal to everything known
at time `s`. -/
theorem multi_step (hM : IsMartingale F P M) {g : Ω → ℝ} {s : ℕ} (hg : F.Known s g) :
    ∀ n, s ≤ n → ∑ y, P y * (M n y - M s y) * g y = 0 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hsn ih =>
    have h1 := hM.step n g (hg.mono hsn)
    have : ∑ y, P y * (M (n + 1) y - M s y) * g y
        = ∑ y, P y * (M (n + 1) y - M n y) * g y + ∑ y, P y * (M n y - M s y) * g y := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [this, h1, ih, add_zero]

/-- **Pythagoras for martingales.** For `s ≤ n`,
`E[(M_n - M_s)²] = E[M_n²] - E[M_s²]`. -/
theorem sum_sq_sub (hM : IsMartingale F P M) {s n : ℕ} (hsn : s ≤ n) :
    ∑ y, P y * (M n y - M s y) ^ 2 = ∑ y, P y * M n y ^ 2 - ∑ y, P y * M s y ^ 2 := by
  have h0 := hM.multi_step (hM.adapted s) n hsn
  have : ∀ y, P y * (M n y - M s y) ^ 2
      = P y * M n y ^ 2 - P y * M s y ^ 2 - 2 * (P y * (M n y - M s y) * M s y) := by
    intro y; ring
  rw [sum_congr rfl fun y _ => this y, sum_sub_distrib, sum_sub_distrib, ← mul_sum, h0]
  ring

end IsMartingale

/-! ### Conditional expectation is a martingale -/

namespace PrefixFiltration

variable {F : PrefixFiltration Ω S} {P : Ω → ℝ}

/-- **The default behavior along generation is a martingale.** Conditional expectations of one
fixed `f` given longer and longer prefixes form a martingale. Mathematically this is the tower
property; for texts it is `textDefault_tower` in `Bridges/HomogenizationGeneration.lean`. -/
theorem isMartingale_condExp (hP : ∀ y, 0 ≤ P y) (f : Ω → ℝ) :
    IsMartingale F P (F.condExp P f) where
  adapted t := F.condExp_known P f t
  step t g hg := by
    have h1 := F.condExp_mul hP f (hg.mono (Nat.le_succ t))
    have h2 := F.condExp_mul hP f hg
    have : ∑ y, P y * (F.condExp P f (t + 1) y - F.condExp P f t y) * g y
        = ∑ y, P y * F.condExp P f (t + 1) y * g y - ∑ y, P y * F.condExp P f t y * g y := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [this, h1, h2, sub_self]

/-- If `f` is known at time `t` and the cell has positive mass, the conditional expectation is
`f` itself. -/
theorem condExp_of_known (hP : ∀ y, 0 < P y) {f : Ω → ℝ} {t : ℕ} (hf : F.Known t f) (y : Ω) :
    F.condExp P f t y = f y := by
  have hcell : ∀ z ∈ F.cell t y, f z = f y := fun z hz =>
    hf z y (by simpa only [cell, mem_filter, mem_univ, true_and] using hz)
  have hpos : 0 < ∑ z ∈ F.cell t y, P z :=
    sum_pos (fun z _ => hP z) ⟨y, F.mem_cell_self t y⟩
  rw [condExp, sum_congr rfl fun z hz => by rw [hcell z hz], ← sum_mul]
  exact mul_div_cancel_left₀ _ hpos.ne'

/-- **At time `0` the conditional expectation is the mean.** If every text has the same prefix
of length `0`, the cell is everything. -/
theorem condExp_zero (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) (hP1 : ∑ y, P y = 1)
    (f : Ω → ℝ) (y : Ω) : F.condExp P f 0 y = ∑ z, P z * f z := by
  classical
  have hcell : F.cell 0 y = univ := by
    ext z; simp [cell, hroot z y]
  rw [condExp, hcell, hP1, div_one]

end PrefixFiltration

/-! ### Theorem 1: forking mass -/

section Forking

variable {F : PrefixFiltration Ω S} {P : Ω → ℝ} {b : Ω → ℝ} {N : ℕ}

/-- **Orthogonality of increments.** The expected squared steps add up to the expected squared
total displacement: `∑_{t<n} E[(M_{t+1} - M_t)²] = E[(M_n - M_0)²]`. -/
theorem IsMartingale.sum_sq_increments {M : ℕ → Ω → ℝ} (hM : IsMartingale F P M) (n : ℕ) :
    ∑ t ∈ range n, ∑ y, P y * (M (t + 1) y - M t y) ^ 2 = ∑ y, P y * (M n y - M 0 y) ^ 2 := by
  have hstep : ∀ t, ∑ y, P y * (M (t + 1) y - M t y) ^ 2
      = ∑ y, P y * M (t + 1) y ^ 2 - ∑ y, P y * M t y ^ 2 := fun t =>
    hM.sum_sq_sub (Nat.le_succ t)
  rw [sum_congr rfl fun t _ => hstep t,
    sum_range_sub (fun t => ∑ y, P y * M t y ^ 2) n, hM.sum_sq_sub (Nat.zero_le n)]

/-- **Forking mass is fixed by the base rate** (Theorem 1). Let `b` be a behavior with values in
`[0, 1]` that the prefix of length `N` determines, `P` a probability vector with full support,
and every text have the same prefix at time `0`. With `p = E[b]` the base rate and `M_t` the
conditional expectation of `b` given the prefix of length `t`, the expected total squared step
is `E[(b - p)²] = E[b²] - p²`. -/
theorem forking_mass_eq (hP : ∀ y, 0 < P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) (hb : F.Known N b) :
    ∑ t ∈ range N, ∑ y, P y * (F.condExp P b (t + 1) y - F.condExp P b t y) ^ 2
      = ∑ y, P y * b y ^ 2 - (∑ y, P y * b y) ^ 2 := by
  have hM := F.isMartingale_condExp (fun y => (hP y).le) b
  rw [hM.sum_sq_increments N]
  have h0 : ∀ y, F.condExp P b 0 y = ∑ z, P z * b z := F.condExp_zero hroot hP1 b
  have hN : ∀ y, F.condExp P b N y = b y := F.condExp_of_known hP hb
  set p := ∑ z, P z * b z with hp
  have : ∀ y, P y * (F.condExp P b N y - F.condExp P b 0 y) ^ 2
      = P y * b y ^ 2 - 2 * p * (P y * b y) + p ^ 2 * P y := by
    intro y; rw [hN y, h0 y]; ring
  rw [sum_congr rfl fun y _ => this y, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    hP1, ← hp]
  ring

/-- **Forking mass is at most `p (1 - p)`** for a behavior with values in `[0, 1]`
(Theorem 1, inequality), with the hypotheses of `forking_mass_eq`. -/
theorem forking_mass_le (hP : ∀ y, 0 < P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) (hb : F.Known N b)
    (hb01 : ∀ y, 0 ≤ b y ∧ b y ≤ 1) :
    ∑ t ∈ range N, ∑ y, P y * (F.condExp P b (t + 1) y - F.condExp P b t y) ^ 2
      ≤ (∑ y, P y * b y) * (1 - ∑ y, P y * b y) := by
  rw [forking_mass_eq hP hP1 hroot hb]
  have : ∑ y, P y * b y ^ 2 ≤ ∑ y, P y * b y :=
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (by nlinarith [(hb01 y).1, (hb01 y).2]) (hP y).le
  nlinarith

/-- **For an indicator, forking mass equals `p (1 - p)` exactly** (Theorem 1, equality). -/
theorem forking_mass_indicator (hP : ∀ y, 0 < P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) (hb : F.Known N b)
    (hbool : ∀ y, b y = 0 ∨ b y = 1) :
    ∑ t ∈ range N, ∑ y, P y * (F.condExp P b (t + 1) y - F.condExp P b t y) ^ 2
      = (∑ y, P y * b y) * (1 - ∑ y, P y * b y) := by
  rw [forking_mass_eq hP hP1 hroot hb]
  have : ∀ y, b y ^ 2 = b y := fun y => by rcases hbool y with h | h <;> simp [h]
  simp only [this]
  ring

/-- **The number of forking steps along a text**: how many times `t < n` the conditional
expectation moves by at least `δ` in one token. -/
noncomputable def forkCount (M : ℕ → Ω → ℝ) (δ : ℝ) (n : ℕ) (y : Ω) : ℝ :=
  ∑ t ∈ range n, if δ ≤ |M (t + 1) y - M t y| then 1 else 0

/-- **Chebyshev for forks.** For any martingale, the expected number of forking steps is at most
the expected sum of squared steps divided by `δ²`. -/
theorem IsMartingale.expected_forkCount_le_sum_sq {M : ℕ → Ω → ℝ} (hP : ∀ y, 0 ≤ P y)
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∑ y, P y * forkCount M δ n y
      ≤ (∑ t ∈ range n, ∑ y, P y * (M (t + 1) y - M t y) ^ 2) / δ ^ 2 := by
  have hδ2 : 0 < δ ^ 2 := by positivity
  rw [le_div_iff₀ hδ2]
  calc (∑ y, P y * forkCount M δ n y) * δ ^ 2
      = ∑ t ∈ range n, ∑ y, P y * (if δ ≤ |M (t + 1) y - M t y| then (1 : ℝ) else 0) * δ ^ 2 := by
        simp only [forkCount, mul_sum, sum_mul]
        exact sum_comm
    _ ≤ ∑ t ∈ range n, ∑ y, P y * (M (t + 1) y - M t y) ^ 2 := by
        refine sum_le_sum fun t _ => sum_le_sum fun y _ => ?_
        by_cases hf : δ ≤ |M (t + 1) y - M t y|
        · have : δ ^ 2 ≤ (M (t + 1) y - M t y) ^ 2 := by
            rw [← sq_abs (M (t + 1) y - M t y)]
            exact pow_le_pow_left₀ hδ.le hf 2
          simp only [hf, ite_true]
          nlinarith [hP y]
        · simp only [hf, ite_false]
          nlinarith [hP y, sq_nonneg (M (t + 1) y - M t y)]

/-- **The expected number of forking steps is at most `p (1 - p) / δ²`** (Theorem 1,
corollary). A behavior with base rate `p` can have only a few tokens that move its conditional
probability by `δ` or more: this is the precise form of "forking tokens" (Bigelow et al.,
arXiv 2412.07961). -/
theorem expected_forkCount_le (hP : ∀ y, 0 < P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) (hb : F.Known N b)
    (hb01 : ∀ y, 0 ≤ b y ∧ b y ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∑ y, P y * forkCount (F.condExp P b) δ N y
      ≤ (∑ y, P y * b y) * (1 - ∑ y, P y * b y) / δ ^ 2 :=
  (IsMartingale.expected_forkCount_le_sum_sq (fun y => (hP y).le) hδ N).trans
    (div_le_div_of_nonneg_right (forking_mass_le hP hP1 hroot hb hb01) (by positivity))

end Forking

/-! ### A non-degenerate example: two fair coin flips -/

section TwoFlips

/-- Two flips of a fair coin: the finished texts. -/
abbrev TwoFlips : Type := Bool × Bool

/-- The prefix of length `t`: nothing at `t = 0`, the first flip at `t = 1`, both from `t = 2`. -/
def twoFlipsFiltration : PrefixFiltration TwoFlips TwoFlips where
  pre t y := match t with
    | 0 => (false, false)
    | 1 => (y.1, false)
    | _ => y
  coarser t y z h := by
    rcases t with _ | _ | t
    · rfl
    · simp only at h ⊢
      simp [h]
    · simp only at h ⊢
      cases y; cases z; simp_all

/-- The behavior "both flips came up heads". Its base rate is `1/4`. -/
def bothHeads (y : TwoFlips) : ℝ := if y.1 = true ∧ y.2 = true then 1 else 0

/-- **Forking mass in a concrete case.** With two fair flips, `b` = "both heads": every
hypothesis of Theorem 1 holds, the base rate is `1/4`, and the expected squared steps sum to
`3/16 = p (1 - p)`. Both tokens fork at `δ = 1/4`: the expected number of forks is at most
`(3/16) / (1/16) = 3`. -/
theorem twoFlips_forking :
    (∀ _y : TwoFlips, (0 : ℝ) < 1 / 4) ∧ ∑ _y : TwoFlips, (1 / 4 : ℝ) = 1 ∧
      twoFlipsFiltration.Known 2 bothHeads ∧
      ∑ y : TwoFlips, (1 / 4 : ℝ) * bothHeads y = 1 / 4 ∧
      ∑ t ∈ range 2, ∑ y : TwoFlips, (1 / 4 : ℝ) *
          (twoFlipsFiltration.condExp (fun _ => 1 / 4) bothHeads (t + 1) y
            - twoFlipsFiltration.condExp (fun _ => 1 / 4) bothHeads t y) ^ 2 = 3 / 16 := by
  have hP : ∀ y : TwoFlips, (0 : ℝ) < 1 / 4 := fun _ => by norm_num
  have hP1 : ∑ _y : TwoFlips, (1 / 4 : ℝ) = 1 := by simp [Fintype.card_prod]
  have hroot : ∀ y z : TwoFlips, twoFlipsFiltration.pre 0 y = twoFlipsFiltration.pre 0 z :=
    fun _ _ => rfl
  have hb : twoFlipsFiltration.Known 2 bothHeads := fun y z h => by
    have : y = z := h
    rw [this]
  have hbool : ∀ y, bothHeads y = 0 ∨ bothHeads y = 1 := fun y => by
    unfold bothHeads; split_ifs <;> simp
  have hbase : ∑ y : TwoFlips, (1 / 4 : ℝ) * bothHeads y = 1 / 4 := by
    simp [bothHeads, Fintype.sum_prod_type]
  refine ⟨hP, hP1, hb, hbase, ?_⟩
  rw [forking_mass_indicator (F := twoFlipsFiltration) (P := fun _ => 1 / 4) hP hP1 hroot hb
    hbool, hbase]
  norm_num

end TwoFlips

end LeanInterp.BehaviorDynamics
