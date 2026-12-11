import LeanInterp.Homogenization.PopulationsBudgets
import LeanInterp.BehaviorDynamics.Pinsker

/-!
# Where the diversity of one generation is lost: forking steps

A model answers a prompt one token at a time. Before the first token, many outcomes are still
possible. At the end, one outcome is fixed. We ask where along the way the diversity of the
possible outcomes is lost, and whether we can see it happen while decoding.

The object is the **pull** `M t`: the default behavior (Homogenization, Eq. 6) of the
continuations of the prefix of length `t`. It is a vector with one entry per behavior axis, and
each entry is a martingale (`pullProcess_isMartingale`). We measure diversity by the
**Gini-Simpson index** `GS(m) = 1 - ∑ᵢ mᵢ²` (`giniSimpson`, Eq. B.30).

* `expected_giniSimpson_fall`, `giniSimpson_loss_eq_sum`: the expected fall of `GS` in one step is
  the expected squared jump `E‖M_{t+1} - M_t‖²`, so the total loss is the sum of these.
* `pull_giniSimpson_budget_oneHot`: under a one-hot characterization the whole Gini-Simpson
  index of the prompt's default is spent along the generation.
* `forkingLoss_add_quietLoss`, `quietLoss_le_travel`, `travel_le_quietMass`,
  `forkingLoss_ge`: **localization.** Call step `t` **forking** when the jump has length at least
  `δ` and **quiet** otherwise. Quiet steps carry at most `δ²` per step, so on `N` steps at least
  `total - N δ²` of the loss happens on forking steps.
* `expected_vecForkCount_le_sum_sq`, `expected_pullForkCount_le`,
  `expected_pullForkCount_le_giniSimpson`: **few forks.** The expected number of forking steps is
  at most `∑ᵢ pᵢ(1 - pᵢ) / δ²`, and at most `GS(p) / δ²` when every score vector has squared
  length at most `1`. `giniSimpson_bound_needs_small_scores` shows that the second bound fails
  without that hypothesis.
* `giniSimpson_jensen_gap`, `condExp_stepSq_eq_children`, `local_giniSimpson_loss`: **locating
  forks.** At each prefix, the expected loss of the next step is
  `∑_children p(child) ‖M_child - M_prefix‖²`. It needs only the next-token distribution and the
  children's defaults, so a detector can run at decoding time with a one-step lookahead.
* `nextStepLoss_le_two_mul_forkingMagnitude`, `nextStepLoss_le_two_mul_entropy`: the local loss is
  at most twice the expected forking magnitude of Eq. B.26, and so at most twice the entropy of the
  next token.

Standing hypotheses, named in each theorem: `hP`, every text has positive probability; `hP1`, the
probabilities add up to `1`; `hroot`, all texts share the prompt at time `0`; `hB`, the prefix
of length `N` fixes every score.
-/

namespace LeanInterp.BehaviorDynamics

open Finset Real LeanInterp.Homogenization

variable {Ω S : Type*} {n : ℕ}

/-! ### The jump of a vector process -/

section Steps

/-- **The squared jump** of the vector process `M` at step `t` on the text `y`:
`‖M_{t+1}(y) - M_t(y)‖²`, the squared Euclidean length of the move. -/
def stepSq (M : ℕ → Ω → Fin n → ℝ) (t : ℕ) (y : Ω) : ℝ :=
  ∑ i, (M (t + 1) y i - M t y i) ^ 2

/-- **The length of the jump** `‖M_{t+1}(y) - M_t(y)‖` at step `t` on the text `y`. -/
noncomputable def stepSize (M : ℕ → Ω → Fin n → ℝ) (t : ℕ) (y : Ω) : ℝ :=
  √(stepSq M t y)

variable {M : ℕ → Ω → Fin n → ℝ}

/-- A squared jump is nonnegative. -/
theorem stepSq_nonneg (t : ℕ) (y : Ω) : 0 ≤ stepSq M t y :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- The length of a jump is nonnegative. -/
theorem stepSize_nonneg (t : ℕ) (y : Ω) : 0 ≤ stepSize M t y :=
  sqrt_nonneg _

/-- The squared length of the jump is the squared jump. -/
theorem stepSize_mul_self (t : ℕ) (y : Ω) : stepSize M t y * stepSize M t y = stepSq M t y :=
  mul_self_sqrt (stepSq_nonneg t y)

/-- With one axis, the length of the jump is the absolute value of the scalar step. -/
theorem stepSize_fin_one (m : ℕ → Ω → ℝ) (t : ℕ) (y : Ω) :
    stepSize (fun t y (_ : Fin 1) => m t y) t y = |m (t + 1) y - m t y| := by
  simp only [stepSize, stepSq, Fin.sum_univ_one, sqrt_sq_eq_abs]

/-- **The squared jump is `n` times the dimension-normalized one.** So the Gini-Simpson budget is
`n` times the deviance budget of Eq. B.32 (`deviance_budget`), which uses `rms`. -/
theorem stepSq_eq_mul_rms_sq (hn : 0 < n) (t : ℕ) (y : Ω) :
    stepSq M t y = n * rms (M (t + 1) y - M t y) ^ 2 := by
  rw [rms_sq hn, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0), stepSq]
  simp only [Pi.sub_apply]

end Steps

/-! ### The Gini-Simpson budget -/

section Budget

variable [Fintype Ω] {F : PrefixFiltration Ω S} {P : Ω → ℝ} {M : ℕ → Ω → Fin n → ℝ}

/-- **The expected Gini-Simpson index** of the process at time `t`: `E[GS(M_t)]`. -/
noncomputable def expectedGiniSimpson (P : Ω → ℝ) (M : ℕ → Ω → Fin n → ℝ) (t : ℕ) : ℝ :=
  ∑ y, P y * giniSimpson (M t y)

/-- `E[GS(m)] = E[1] - ∑ᵢ E[mᵢ²]`: the expected index splits by axis. -/
theorem expectedGiniSimpson_eq (P : Ω → ℝ) (M : ℕ → Ω → Fin n → ℝ) (t : ℕ) :
    expectedGiniSimpson P M t = ∑ y, P y - ∑ i, ∑ y, P y * M t y i ^ 2 := by
  simp only [expectedGiniSimpson, giniSimpson, mul_sub, mul_one, sum_sub_distrib, mul_sum]
  rw [sum_comm]

/-- **One step of the Gini-Simpson budget.** If every axis of `M` is a martingale, the expected
fall of the Gini-Simpson index in step `t` is the expected squared jump:
`E[GS(M_t)] - E[GS(M_{t+1})] = E‖M_{t+1} - M_t‖²`. The steps of a martingale are orthogonal to
the past, so the cross term vanishes. -/
theorem expected_giniSimpson_fall (hM : ∀ i, IsMartingale F P fun t y => M t y i) (t : ℕ) :
    expectedGiniSimpson P M t - expectedGiniSimpson P M (t + 1) = ∑ y, P y * stepSq M t y := by
  have haxis : ∀ i, ∑ y, P y * (M (t + 1) y i - M t y i) ^ 2
      = ∑ y, P y * M (t + 1) y i ^ 2 - ∑ y, P y * M t y i ^ 2 := fun i =>
    (hM i).sum_sq_sub (Nat.le_succ t)
  have hswap : ∑ y, P y * stepSq M t y = ∑ i, ∑ y, P y * (M (t + 1) y i - M t y i) ^ 2 := by
    simp only [stepSq, mul_sum]
    exact sum_comm
  rw [hswap, sum_congr rfl fun i _ => haxis i, sum_sub_distrib, expectedGiniSimpson_eq,
    expectedGiniSimpson_eq]
  ring

/-- **The Gini-Simpson budget.** If every axis of `M` is a martingale, the expected loss of
Gini-Simpson diversity from time `0` to time `N` is the sum of the expected squared jumps. -/
theorem giniSimpson_loss_eq_sum (hM : ∀ i, IsMartingale F P fun t y => M t y i) (N : ℕ) :
    expectedGiniSimpson P M 0 - expectedGiniSimpson P M N =
      ∑ t ∈ range N, ∑ y, P y * stepSq M t y := by
  rw [← sum_range_sub' (expectedGiniSimpson P M) N]
  exact sum_congr rfl fun t _ => expected_giniSimpson_fall hM t

variable {B : BehaviorCharacterization Ω n}

/-- **The budget for the pull.** Under the standing hypotheses, the Gini-Simpson index of the
prompt's default minus the expected index of the final score vectors is the sum over steps of the
expected squared jump of the pull. -/
theorem pull_giniSimpson_budget (hP : ∀ y, 0 < P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) {N : ℕ} (hB : ∀ i, F.Known N fun z => B.score z i) :
    giniSimpson (promptDefault P B) - ∑ y, P y * giniSimpson (B.score y) =
      ∑ t ∈ range N, ∑ y, P y * stepSq (pullProcess F P B) t y := by
  rw [← giniSimpson_loss_eq_sum (fun i => pullProcess_isMartingale (fun y => (hP y).le) i) N]
  simp only [expectedGiniSimpson, pullProcess_zero hroot hP1, pullProcess_terminal hP hB,
    ← sum_mul, hP1, one_mul]

omit [Fintype Ω] in
/-- A one-hot score vector has Gini-Simpson index `0`: it has no diversity left. -/
theorem giniSimpson_score_oneHot (hone : IsOneHot B) (y : Ω) : giniSimpson (B.score y) = 0 := by
  rw [giniSimpson]
  simp only [hone.score_sq, hone.sum_score, sub_self]

/-- **The whole index is spent** (one-hot characterization). The Gini-Simpson index of the
prompt's default equals the sum over steps of the expected squared jump of the pull. -/
theorem pull_giniSimpson_budget_oneHot (hP : ∀ y, 0 < P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) {N : ℕ} (hB : ∀ i, F.Known N fun z => B.score z i)
    (hone : IsOneHot B) :
    giniSimpson (promptDefault P B) = ∑ t ∈ range N, ∑ y, P y * stepSq (pullProcess F P B) t y := by
  rw [← pull_giniSimpson_budget hP hP1 hroot hB]
  simp only [giniSimpson_score_oneHot hone, mul_zero, sum_const_zero, sub_zero]

end Budget

/-! ### Result 1: the loss is carried by forking steps -/

section Localization

variable [Fintype Ω] {P : Ω → ℝ} {M : ℕ → Ω → Fin n → ℝ}

/-- **The loss carried by forking steps**: the expected sum of the squared jumps of length at
least `δ`, over the first `N` steps. -/
noncomputable def forkingLoss (P : Ω → ℝ) (M : ℕ → Ω → Fin n → ℝ) (δ : ℝ) (N : ℕ) : ℝ :=
  ∑ t ∈ range N, ∑ y, P y * if δ ≤ stepSize M t y then stepSq M t y else 0

/-- **The loss carried by quiet steps**: the expected sum of the squared jumps of length below
`δ`, over the first `N` steps. -/
noncomputable def quietLoss (P : Ω → ℝ) (M : ℕ → Ω → Fin n → ℝ) (δ : ℝ) (N : ℕ) : ℝ :=
  ∑ t ∈ range N, ∑ y, P y * if δ ≤ stepSize M t y then 0 else stepSq M t y

/-- **The distance travelled on quiet steps**: the expected sum of the lengths of the jumps
below `δ`. -/
noncomputable def quietTravel (P : Ω → ℝ) (M : ℕ → Ω → Fin n → ℝ) (δ : ℝ) (N : ℕ) : ℝ :=
  ∑ t ∈ range N, ∑ y, P y * if δ ≤ stepSize M t y then 0 else stepSize M t y

/-- **The expected number of quiet steps** among the first `N`. -/
noncomputable def quietMass (P : Ω → ℝ) (M : ℕ → Ω → Fin n → ℝ) (δ : ℝ) (N : ℕ) : ℝ :=
  ∑ t ∈ range N, ∑ y, P y * if δ ≤ stepSize M t y then 0 else 1

/-- **The number of forking steps along a text**: how many of the first `N` jumps have length
at least `δ`. It is `forkCount` for a vector process. -/
noncomputable def vecForkCount (M : ℕ → Ω → Fin n → ℝ) (δ : ℝ) (N : ℕ) (y : Ω) : ℝ :=
  ∑ t ∈ range N, if δ ≤ stepSize M t y then 1 else 0

omit [Fintype Ω] in
/-- With one axis, `vecForkCount` is the scalar `forkCount` of `Martingale.lean`. -/
theorem vecForkCount_fin_one (m : ℕ → Ω → ℝ) (δ : ℝ) (N : ℕ) (y : Ω) :
    vecForkCount (fun t y (_ : Fin 1) => m t y) δ N y = forkCount m δ N y := by
  simp only [vecForkCount, forkCount, stepSize_fin_one]

/-- The loss splits into the part on forking steps and the part on quiet steps. -/
theorem forkingLoss_add_quietLoss (δ : ℝ) (N : ℕ) :
    forkingLoss P M δ N + quietLoss P M δ N = ∑ t ∈ range N, ∑ y, P y * stepSq M t y := by
  simp only [forkingLoss, quietLoss, ← sum_add_distrib, ← mul_add]
  refine sum_congr rfl fun t _ => sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- **A quiet step costs at most `δ` per unit of travel.** On a quiet step the jump is shorter
than `δ`, so its square is at most `δ` times its length. -/
theorem quietLoss_le_travel (hP : ∀ y, 0 ≤ P y) (δ : ℝ) (N : ℕ) :
    quietLoss P M δ N ≤ δ * quietTravel P M δ N := by
  simp only [quietLoss, quietTravel, mul_sum]
  refine sum_le_sum fun t _ => sum_le_sum fun y _ => ?_
  split_ifs with h
  · simp
  · have hlen : stepSize M t y * stepSize M t y ≤ δ * stepSize M t y :=
      mul_le_mul_of_nonneg_right (not_le.1 h).le (stepSize_nonneg t y)
    rw [← stepSize_mul_self]
    nlinarith [hP y]

/-- **A quiet step travels less than `δ`.** So `δ` times the quiet travel is at most `δ²` times
the expected number of quiet steps. -/
theorem travel_le_quietMass (hP : ∀ y, 0 ≤ P y) (δ : ℝ) (N : ℕ) :
    δ * quietTravel P M δ N ≤ δ ^ 2 * quietMass P M δ N := by
  simp only [quietTravel, quietMass, mul_sum]
  refine sum_le_sum fun t _ => sum_le_sum fun y _ => ?_
  split_ifs with h
  · simp
  · have hδ : 0 ≤ δ := (stepSize_nonneg t y).trans (not_le.1 h).le
    have hlen : δ * stepSize M t y ≤ δ ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (not_le.1 h).le hδ
    nlinarith [hP y]

/-- Each of the first `N` steps is either forking or quiet: the expected numbers add up to `N`
when `P` is a probability vector. -/
theorem quietMass_add_forkCount (hP1 : ∑ y, P y = 1) (δ : ℝ) (N : ℕ) :
    quietMass P M δ N + ∑ y, P y * vecForkCount M δ N y = N := by
  have hsplit : ∀ t y, P y * (if δ ≤ stepSize M t y then (0 : ℝ) else 1) +
      P y * (if δ ≤ stepSize M t y then 1 else 0) = P y := fun t y => by
    split_ifs <;> simp
  simp only [quietMass, vecForkCount, mul_sum]
  rw [sum_comm (s := univ), ← sum_add_distrib]
  simp only [← sum_add_distrib, hsplit, hP1, sum_const, card_range, nsmul_eq_mul, mul_one]

/-- The expected number of quiet steps is at most the number of steps. -/
theorem quietMass_le (hP : ∀ y, 0 ≤ P y) (hP1 : ∑ y, P y = 1) (δ : ℝ) (N : ℕ) :
    quietMass P M δ N ≤ N := by
  have hfork : 0 ≤ ∑ y, P y * vecForkCount M δ N y :=
    sum_nonneg fun y _ => mul_nonneg (hP y) (sum_nonneg fun t _ => by split_ifs <;> norm_num)
  linarith [quietMass_add_forkCount (M := M) hP1 δ N]

/-- **Result 1: the loss is carried by forking steps.** Over `N` steps, the loss on forking steps
is at least the total loss minus `δ²` times the expected number of quiet steps, and so at least
`total - N δ²`. No hypothesis on `δ` is needed: for `δ ≤ 0` every step is forking. -/
theorem forkingLoss_ge (hP : ∀ y, 0 ≤ P y) (hP1 : ∑ y, P y = 1) (δ : ℝ) (N : ℕ) :
    ∑ t ∈ range N, ∑ y, P y * stepSq M t y - δ ^ 2 * quietMass P M δ N ≤ forkingLoss P M δ N ∧
      ∑ t ∈ range N, ∑ y, P y * stepSq M t y - N * δ ^ 2 ≤ forkingLoss P M δ N := by
  have hsplit := forkingLoss_add_quietLoss (P := P) (M := M) δ N
  have hquiet := (quietLoss_le_travel (M := M) hP δ N).trans (travel_le_quietMass hP δ N)
  have hmass := mul_le_mul_of_nonneg_left (quietMass_le (M := M) hP hP1 δ N) (sq_nonneg δ)
  constructor <;> nlinarith

/-- **Result 1 for the pull, one-hot.** Under the standing hypotheses and a one-hot
characterization, the Gini-Simpson loss carried by steps whose jump has length at least `δ` is at
least `GS(⟨B⟩(x₀)) - N δ²`. -/
theorem pull_forkingLoss_ge {S : Type*} {F : PrefixFiltration Ω S}
    {B : BehaviorCharacterization Ω n} (hP : ∀ y, 0 < P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) {N : ℕ} (hB : ∀ i, F.Known N fun z => B.score z i)
    (hone : IsOneHot B) (δ : ℝ) :
    giniSimpson (promptDefault P B) - N * δ ^ 2 ≤ forkingLoss P (pullProcess F P B) δ N := by
  rw [pull_giniSimpson_budget_oneHot hP hP1 hroot hB hone]
  exact (forkingLoss_ge (fun y => (hP y).le) hP1 δ N).2

end Localization

/-! ### Result 2: few forking steps -/

section ForkCount

variable [Fintype Ω] {P : Ω → ℝ} {M : ℕ → Ω → Fin n → ℝ}

/-- **Chebyshev for vector forks.** The expected number of jumps of length at least `δ` is at most
the expected sum of squared jumps divided by `δ²`. With one axis this is
`IsMartingale.expected_forkCount_le_sum_sq` (see `vecForkCount_fin_one`). -/
theorem expected_vecForkCount_le_sum_sq (hP : ∀ y, 0 ≤ P y) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∑ y, P y * vecForkCount M δ N y ≤ (∑ t ∈ range N, ∑ y, P y * stepSq M t y) / δ ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  calc (∑ y, P y * vecForkCount M δ N y) * δ ^ 2
      = ∑ t ∈ range N, ∑ y, P y * (if δ ≤ stepSize M t y then (1 : ℝ) else 0) * δ ^ 2 := by
        simp only [vecForkCount, mul_sum, sum_mul]
        exact sum_comm
    _ ≤ ∑ t ∈ range N, ∑ y, P y * stepSq M t y := by
        refine sum_le_sum fun t _ => sum_le_sum fun y _ => ?_
        split_ifs with h
        · have hsq : δ ^ 2 ≤ stepSq M t y := by
            rw [← stepSize_mul_self, ← sq]
            exact pow_le_pow_left₀ hδ.le h 2
          nlinarith [hP y]
        · nlinarith [hP y, stepSq_nonneg (M := M) t y]

variable {S : Type*} {F : PrefixFiltration Ω S} {B : BehaviorCharacterization Ω n}

/-- The total expected squared jump of the pull, axis by axis. -/
theorem sum_stepSq_pull_eq_sum_axes (N : ℕ) :
    ∑ t ∈ range N, ∑ y, P y * stepSq (pullProcess F P B) t y =
      ∑ i, ∑ t ∈ range N, ∑ y, P y *
        (pullProcess F P B (t + 1) y i - pullProcess F P B t y i) ^ 2 := by
  calc ∑ t ∈ range N, ∑ y, P y * stepSq (pullProcess F P B) t y
      = ∑ t ∈ range N, ∑ i, ∑ y, P y *
          (pullProcess F P B (t + 1) y i - pullProcess F P B t y i) ^ 2 :=
        sum_congr rfl fun t _ => by
          simp only [stepSq, mul_sum]
          exact sum_comm
    _ = _ := sum_comm

/-- **The vector forking mass is at most `∑ᵢ pᵢ (1 - pᵢ)`.** Under the standing hypotheses, the
expected total squared jump of the pull is at most `∑ᵢ pᵢ (1 - pᵢ)`, with `p` the prompt's
default. This is `forking_mass_le` summed over the axes. -/
theorem pull_sum_stepSq_le (hP : ∀ y, 0 < P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) {N : ℕ} (hB : ∀ i, F.Known N fun z => B.score z i) :
    ∑ t ∈ range N, ∑ y, P y * stepSq (pullProcess F P B) t y ≤
      ∑ i, promptDefault P B i * (1 - promptDefault P B i) := by
  rw [sum_stepSq_pull_eq_sum_axes]
  exact sum_le_sum fun i _ => forking_mass_le hP hP1 hroot (hB i) fun y => B.score_mem y i

/-- **Result 2: few forking steps.** Under the standing hypotheses, the expected number of steps
at which the pull jumps by at least `δ` is at most `∑ᵢ pᵢ (1 - pᵢ) / δ²`. With one axis this is
`expected_forkCount_le`. -/
theorem expected_pullForkCount_le (hP : ∀ y, 0 < P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) {N : ℕ} (hB : ∀ i, F.Known N fun z => B.score z i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∑ y, P y * vecForkCount (pullProcess F P B) δ N y ≤
      (∑ i, promptDefault P B i * (1 - promptDefault P B i)) / δ ^ 2 :=
  (expected_vecForkCount_le_sum_sq (fun y => (hP y).le) hδ N).trans
    (div_le_div_of_nonneg_right (pull_sum_stepSq_le hP hP1 hroot hB) (by positivity))

/-- **Result 2 with the Gini-Simpson index.** Assume the standing hypotheses and that every score
vector has squared length at most `1`, as for a one-hot characterization or for scores that add
up to at most `1`. Then the expected number of steps at which the pull jumps by at least `δ` is at
most `GS(⟨B⟩(x₀)) / δ²`. -/
theorem expected_pullForkCount_le_giniSimpson (hP : ∀ y, 0 < P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) {N : ℕ} (hB : ∀ i, F.Known N fun z => B.score z i)
    (hB2 : ∀ y, ∑ i, B.score y i ^ 2 ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∑ y, P y * vecForkCount (pullProcess F P B) δ N y ≤
      giniSimpson (promptDefault P B) / δ ^ 2 := by
  refine (expected_vecForkCount_le_sum_sq (fun y => (hP y).le) hδ N).trans
    (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [← pull_giniSimpson_budget hP hP1 hroot hB, sub_le_self_iff]
  exact sum_nonneg fun y _ => mul_nonneg (hP y).le (sub_nonneg.2 (hB2 y))

omit [Fintype Ω] in
/-- Under a one-hot characterization every score vector has squared length `1`. -/
theorem sum_score_sq_le_of_oneHot (hone : IsOneHot B) (y : Ω) : ∑ i, B.score y i ^ 2 ≤ 1 := by
  simp only [hone.score_sq, hone.sum_score, le_refl]

end ForkCount

/-! ### The Gini-Simpson form of Result 2 needs small score vectors -/

section Counterexample

/-- Two axes on which every run of two coin flips scores `1`. -/
def allOnesAxes : BehaviorCharacterization TwoFlips 2 where
  score _ _ := 1
  score_mem _ _ := ⟨zero_le_one, le_rfl⟩

/-- **The hypothesis `hB2` of `expected_pullForkCount_le_giniSimpson` is needed.** Two fair flips
with the uniform law and two axes that always score `1` meet every standing hypothesis. The pull
never moves, so no step forks. But the Gini-Simpson index of the prompt's default is
`1 - 2 = -1`, so the bound `GS(p) / δ²` fails at `δ = 1`. The bound `∑ᵢ pᵢ (1 - pᵢ) / δ² = 0` of
`expected_pullForkCount_le` still holds. -/
theorem giniSimpson_bound_needs_small_scores :
    (∀ _y : TwoFlips, (0 : ℝ) < 1 / 4) ∧ ∑ _y : TwoFlips, (1 / 4 : ℝ) = 1 ∧
      (∀ y z, twoFlipsFiltration.pre 0 y = twoFlipsFiltration.pre 0 z) ∧
      (∀ i, twoFlipsFiltration.Known 2 fun z => allOnesAxes.score z i) ∧
      giniSimpson (promptDefault (fun _ => 1 / 4) allOnesAxes) = -1 ∧
      ¬ (∑ y, (1 / 4 : ℝ) * vecForkCount (pullProcess twoFlipsFiltration (fun _ => 1 / 4)
          allOnesAxes) 1 2 y ≤
        giniSimpson (promptDefault (fun _ => 1 / 4) allOnesAxes) / 1 ^ 2) := by
  have hP : ∀ _y : TwoFlips, (0 : ℝ) < 1 / 4 := fun _ => by norm_num
  have hP1 : ∑ _y : TwoFlips, (1 / 4 : ℝ) = 1 := by simp [Fintype.card_prod]
  have hconst : ∀ t y, pullProcess twoFlipsFiltration (fun _ => 1 / 4) allOnesAxes t y =
      fun _ => 1 := fun t y => funext fun _ =>
    PrefixFiltration.condExp_of_known hP (PrefixFiltration.known_const t 1) y
  have hGS : giniSimpson (promptDefault (fun _ => 1 / 4) allOnesAxes) = -1 := by
    simp only [giniSimpson, promptDefault, allOnesAxes, mul_one, hP1, Fin.sum_univ_two]
    norm_num
  have hcount : ∀ y, vecForkCount (pullProcess twoFlipsFiltration (fun _ => 1 / 4) allOnesAxes)
      1 2 y = 0 := fun y => by
    simp only [vecForkCount, stepSize, stepSq, hconst, sub_self]
    norm_num
  refine ⟨hP, hP1, fun _ _ => rfl, fun _ => PrefixFiltration.known_const 2 1, hGS, ?_⟩
  simp only [hcount, mul_zero, sum_const_zero, hGS]
  norm_num

end Counterexample

end LeanInterp.BehaviorDynamics
