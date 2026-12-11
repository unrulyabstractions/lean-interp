import LeanInterp.BehaviorDynamics.Martingale
import LeanInterp.Homogenization.PopulationsVariance
import LeanInterp.Homogenization.Dynamics

/-!
# Budgets along one generation (Rios-Sialer, Appendix B.9.2, Eqs. B.31 to B.33, and Eq. B.42)

Appendix B.9.2 locates where along a generation the diversity of its outcomes is decided. The
**pull** `φ_k` at a prefix (Eq. B.20) is the default behavior of its continuations. It is the
probability-weighted average of the pulls of its children. A process with this property is a
**martingale**: its expected next value, given the current prefix, is its current value. A
**budget** writes a quantity at the prompt as a sum of expected steps along the generation. We
prove three budgets and the lottery.

We model generation with the prefix filtrations of `BehaviorDynamics`. The finished texts form a
finite type `Ω` with probabilities `P`. Time `t` knows the prefix of length `t`. The pull at time
`t` is the conditional expectation of the score vector given that prefix (`pullProcess`). The
standing hypotheses are those of `BehaviorDynamics.forking_mass_eq`. `hP`: every text has
positive probability. `hP1`: the probabilities sum to `1`. `hroot`: all texts share the prompt at
time `0`. `hB`: the prefix of length `N` fixes every score. At time `N` the pull equals the text's
own score `B(y)` (`pullProcess_terminal`).

## Main declarations

* `pullProcess`, `pullProcess_isMartingale`, `pullProcess_no_drift`: Eq. B.31. The pull has no
  expected direction.
* `deviance_budget`: Eq. B.32. The mean squared deviance at the prompt is the total expected
  squared step of the pull.
* `entropy_budget`, `entropy_budget_forkingMagnitude`: Eq. B.33. Under a one-hot
  characterization the entropy of the prompt's default is the total expected forking magnitude.
* `convention_budget`: Eq. B.42 of Appendix B.9.7. The Gini-Simpson index of the conventions is
  the total expected squared step of the conditional law of the convention.
* `lottery_eq_initial_share`: a martingale group default that has reached a convention by round
  `T` picks name `i` with probability equal to its initial share (Appendix B.9.4, "Lottery or
  bias").
-/

namespace LeanInterp.Homogenization

open Finset Real LeanInterp.BehaviorDynamics

variable {Ω S : Type*} [Fintype Ω] {n : ℕ}

/-! ### Eq. B.31: the pull is a martingale -/

section Pull

variable {F : PrefixFiltration Ω S} {P : Ω → ℝ} {B : BehaviorCharacterization Ω n}

/-- **The pull along generation** (Eq. B.20 on a prefix filtration). Axis `i` of the pull at time
`t` on the text `y` is the `P`-weighted mean of axis `i` over the texts that share `y`'s prefix of
length `t`. This is the default behavior (Eq. 6) of the continuations of that prefix. -/
noncomputable def pullProcess (F : PrefixFiltration Ω S) (P : Ω → ℝ)
    (B : BehaviorCharacterization Ω n) (t : ℕ) (y : Ω) : Fin n → ℝ :=
  fun i => F.condExp P (fun z => B.score z i) t y

/-- **The default behavior at the prompt**, `⟨B⟩(x_0) = ∑_y P(y) B(y)`. -/
def promptDefault (P : Ω → ℝ) (B : BehaviorCharacterization Ω n) : Fin n → ℝ :=
  fun i => ∑ z, P z * B.score z i

/-- **Eq. B.31: every axis of the pull is a martingale** under the model's own sampling. -/
theorem pullProcess_isMartingale (hP : ∀ y, 0 ≤ P y) (i : Fin n) :
    IsMartingale F P (fun t y => pullProcess F P B t y i) :=
  F.isMartingale_condExp hP _

/-- **The pull has no expected direction** (Eq. B.31). The expected step `E[φ_{t+1} - φ_t]` is
zero on every axis. We sum the martingale identity with weight `1`. -/
theorem pullProcess_no_drift (hP : ∀ y, 0 ≤ P y) (i : Fin n) (t : ℕ) :
    ∑ y, P y * (pullProcess F P B (t + 1) y i - pullProcess F P B t y i) = 0 := by
  simpa using (pullProcess_isMartingale (B := B) hP i).step t (fun _ => 1)
    (PrefixFiltration.known_const t 1)

/-- At time `0` the pull is the prompt's default behavior. -/
theorem pullProcess_zero (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) (hP1 : ∑ y, P y = 1) (y : Ω) :
    pullProcess F P B 0 y = promptDefault P B :=
  funext fun _ => F.condExp_zero hroot hP1 _ y

/-- Once the prefix of length `N` fixes the scores, the pull at time `N` is the text's own score
vector. -/
theorem pullProcess_terminal (hP : ∀ y, 0 < P y) {N : ℕ}
    (hB : ∀ i, F.Known N fun z => B.score z i) (y : Ω) : pullProcess F P B N y = B.score y :=
  funext fun i => PrefixFiltration.condExp_of_known hP (hB i) y

end Pull

/-! ### Eq. B.32: the deviance budget -/

section Deviance

variable {F : PrefixFiltration Ω S} {P : Ω → ℝ} {B : BehaviorCharacterization Ω n}

/-- The `P`-weighted mean of squared dimension-normalized norms is the average over axes of the
`P`-weighted mean squares. -/
theorem sum_mul_rms_sq (hn : 0 < n) (P : Ω → ℝ) (v : Ω → Fin n → ℝ) :
    ∑ y, P y * rms (v y) ^ 2 = (∑ i, ∑ y, P y * v y i ^ 2) / n := by
  simp only [rms_sq hn, mul_div_assoc', ← sum_div, mul_sum]
  rw [sum_comm]

/-- **Eq. B.32: the deviance budget.** The expected squared deviance at the prompt,
`E[∂(y | x_0)²]`, equals the total expected squared step of the pull, `∑_k E‖φ_k - φ_{k-1}‖²`, in
the dimension-normalized norm. The steps of a martingale are orthogonal, and the potential at the
prompt is the sum of the later steps. -/
theorem deviance_budget (hP : ∀ y, 0 < P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) {N : ℕ} (hB : ∀ i, F.Known N fun z => B.score z i)
    (hn : 0 < n) :
    ∑ y, P y * deviance B (promptDefault P B) y ^ 2 =
      ∑ t ∈ range N, ∑ y, P y * rms (pullProcess F P B (t + 1) y - pullProcess F P B t y) ^ 2 := by
  have hstep : ∀ i, ∑ t ∈ range N, ∑ y, P y *
      (pullProcess F P B (t + 1) y i - pullProcess F P B t y i) ^ 2 =
      ∑ y, P y * (B.score y i - promptDefault P B i) ^ 2 := fun i => by
    rw [(pullProcess_isMartingale (fun y => (hP y).le) i).sum_sq_increments N]
    refine sum_congr rfl fun y _ => ?_
    rw [pullProcess_terminal hP hB y, pullProcess_zero hroot hP1 y]
  simp only [deviance, sum_mul_rms_sq hn, ← sum_div]
  rw [sum_comm (s := range N)]
  congr 1
  exact sum_congr rfl fun i _ => (hstep i).symm

end Deviance

/-! ### Eq. B.33: the entropy budget -/

section Entropy

variable {F : PrefixFiltration Ω S} {P : Ω → ℝ}

/-- A conditional expectation of a nonnegative function under nonnegative weights is
nonnegative. -/
theorem condExp_nonneg (hP : ∀ y, 0 ≤ P y) {f : Ω → ℝ} (hf : ∀ y, 0 ≤ f y) (t : ℕ) (y : Ω) :
    0 ≤ F.condExp P f t y :=
  div_nonneg (sum_nonneg fun z _ => mul_nonneg (hP z) (hf z)) (sum_nonneg fun z _ => hP z)

/-- **Zero stays zero.** If a nonnegative function has conditional mean `0` given the prefix of
length `t`, it has conditional mean `0` given every longer prefix. The finer cell sits inside the
coarser one. -/
theorem condExp_succ_eq_zero (hP : ∀ y, 0 < P y) {f : Ω → ℝ} (hf : ∀ y, 0 ≤ f y) {t : ℕ}
    {y : Ω} (h : F.condExp P f t y = 0) : F.condExp P f (t + 1) y = 0 := by
  classical
  have hden : 0 < ∑ z ∈ F.cell t y, P z := sum_pos (fun z _ => hP z) ⟨y, F.mem_cell_self t y⟩
  have hnum : ∑ z ∈ F.cell t y, P z * f z = 0 := by
    rcases div_eq_zero_iff.1 h with h | h
    · exact h
    · exact absurd h hden.ne'
  have hzero := (sum_eq_zero_iff_of_nonneg fun z _ => mul_nonneg (hP z).le (hf z)).1 hnum
  have hsub : ∀ z ∈ F.cell (t + 1) y, P z * f z = 0 := fun z hz => by
    refine hzero z ?_
    simp only [PrefixFiltration.cell, mem_filter, mem_univ, true_and] at hz ⊢
    exact F.coarser t z y hz
  rw [PrefixFiltration.condExp, sum_eq_zero hsub, zero_div]

/-- KL divergence as a difference of two sums, when `b` vanishes only where `a` does. -/
theorem klDiv_eq_sub {a b : Fin n → ℝ} (hab : ∀ i, b i = 0 → a i = 0) :
    klDiv a b = ∑ i, a i * log (a i) - ∑ i, a i * log (b i) := by
  rw [klDiv, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases ha : a i = 0
  · simp [ha]
  · rw [log_div ha fun hb => ha (hab i hb), mul_sub]

variable {B : BehaviorCharacterization Ω n}

/-- The expected `∑ᵢ φᵢ ln φᵢ` of the pull at time `t`, the negative expected entropy. -/
noncomputable def pullNegEntropy (F : PrefixFiltration Ω S) (P : Ω → ℝ)
    (B : BehaviorCharacterization Ω n) (t : ℕ) : ℝ :=
  ∑ y, P y * ∑ i, pullProcess F P B t y i * log (pullProcess F P B t y i)

/-- **One step of the entropy budget.** The expected forking magnitude of step `t + 1` is the
expected fall of the entropy of the pull. The cross term uses the martingale property against
`ln φ_t`, which is known at time `t`. -/
theorem expected_klDiv_step (hP : ∀ y, 0 < P y) (t : ℕ) :
    ∑ y, P y * klDiv (pullProcess F P B (t + 1) y) (pullProcess F P B t y) =
      pullNegEntropy F P B (t + 1) - pullNegEntropy F P B t := by
  have hkl : ∀ y, klDiv (pullProcess F P B (t + 1) y) (pullProcess F P B t y) =
      ∑ i, pullProcess F P B (t + 1) y i * log (pullProcess F P B (t + 1) y i) -
        ∑ i, pullProcess F P B (t + 1) y i * log (pullProcess F P B t y i) := fun y =>
    klDiv_eq_sub fun i h => condExp_succ_eq_zero hP (fun z => (B.score_mem z i).1) h
  have hcross : ∀ i, ∑ y, P y * (pullProcess F P B (t + 1) y i *
      log (pullProcess F P B t y i)) =
      ∑ y, P y * (pullProcess F P B t y i * log (pullProcess F P B t y i)) := fun i => by
    have hg : F.Known t fun y => log (pullProcess F P B t y i) := fun y z h => by
      simp only [pullProcess, F.condExp_known P _ t y z h]
    have h0 := (pullProcess_isMartingale (B := B) (fun y => (hP y).le) i).step t _ hg
    rw [← sub_eq_zero, ← h0, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  simp only [hkl, mul_sub, sum_sub_distrib, pullNegEntropy]
  congr 1
  simp only [mul_sum]
  rw [sum_comm, sum_comm (f := fun y i => P y * (pullProcess F P B t y i *
    log (pullProcess F P B t y i)))]
  exact sum_congr rfl fun i _ => hcross i

/-- **Eq. B.33: the entropy budget.** Assume a one-hot characterization and the standing
hypotheses. Then the entropy of the prompt's default equals the summed expected forking
magnitude. The **forking magnitude** of step `t` (Eq. B.26) is the KL divergence of the pull at
`t + 1` from the pull at `t`. The pull is a probability vector here (`pullProcess_sum_one`), so
it is its own profile. -/
theorem entropy_budget (hP : ∀ y, 0 < P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) {N : ℕ} (hB : ∀ i, F.Known N fun z => B.score z i)
    (hone : IsOneHot B) :
    shannonEntropy (promptDefault P B) =
      ∑ t ∈ range N, ∑ y, P y * klDiv (pullProcess F P B (t + 1) y) (pullProcess F P B t y) := by
  simp only [expected_klDiv_step hP]
  rw [sum_range_sub (pullNegEntropy F P B) N]
  have hN : pullNegEntropy F P B N = 0 := by
    refine sum_eq_zero fun y _ => ?_
    rw [pullProcess_terminal hP hB y]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun i _ => ?_)
    have h := hone.score_sq y i
    have hfac : B.score y i * (B.score y i - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 hfac with h0 | h1
    · rw [h0, zero_mul]
    · rw [sub_eq_zero.1 h1, log_one, mul_zero]
  have h0 : pullNegEntropy F P B 0 = ∑ i, promptDefault P B i * log (promptDefault P B i) := by
    simp only [pullNegEntropy, pullProcess_zero hroot hP1, ← sum_mul, hP1, one_mul]
  rw [hN, h0, shannonEntropy, zero_sub, ← sum_neg_distrib]
  simp only [negMulLog, neg_mul]

/-- Under a one-hot characterization the pull adds up to `1`: it is a probability vector, and so
it equals its own profile. -/
theorem pullProcess_sum_one (hP : ∀ y, 0 < P y) (hone : IsOneHot B) (t : ℕ) (y : Ω) :
    ∑ i, pullProcess F P B t y i = 1 := by
  have hden : 0 < ∑ z ∈ F.cell t y, P z := sum_pos (fun z _ => hP z) ⟨y, F.mem_cell_self t y⟩
  simp only [pullProcess, PrefixFiltration.condExp, ← sum_div]
  rw [sum_comm]
  simp only [← mul_sum, hone.sum_score, mul_one]
  exact div_self hden.ne'

/-- **Eq. B.33 with the forking magnitude of Eq. B.26.** Under the hypotheses of
`entropy_budget`, the entropy of the prompt's default equals the summed expected
`forkingMagnitude` of the pull. -/
theorem entropy_budget_forkingMagnitude (hP : ∀ y, 0 < P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) {N : ℕ} (hB : ∀ i, F.Known N fun z => B.score z i)
    (hone : IsOneHot B) :
    shannonEntropy (promptDefault P B) = ∑ t ∈ range N, ∑ y, P y *
      forkingMagnitude (pullProcess F P B t y) (pullProcess F P B (t + 1) y) := by
  rw [entropy_budget hP hP1 hroot hB hone]
  refine sum_congr rfl fun t _ => sum_congr rfl fun y _ => ?_
  rw [forkingMagnitude_of_sum_one (pullProcess_sum_one hP hone t y)
    (pullProcess_sum_one hP hone (t + 1) y)]

end Entropy

/-! ### Eq. B.42 and the lottery: conventions across runs -/

section Conventions

variable {F : PrefixFiltration Ω S} {P : Ω → ℝ}

/-- The indicator that run `y` ends on name `i`. -/
def winsIndicator (winner : Ω → Fin n) (i : Fin n) (y : Ω) : ℝ := if winner y = i then 1 else 0

/-- **Eq. B.42: the convention budget.** Let `Ω` be the finished runs of a population, with
probabilities `P` and the convention `winner y` each run ends on. The transcript before round `T`
fixes the winner. Let `q` be the law of the convention. Let `Q_t(i)` be its conditional law given
the transcript before round `t`, that is `F.condExp P (winsIndicator winner i) t`. Then
`1 - ∑ᵢ qᵢ² = ∑_{t < T} E‖Q_{t+1} - Q_t‖²₂`. The left side is the Gini-Simpson index of `q`. -/
theorem convention_budget (hP : ∀ y, 0 < P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) (winner : Ω → Fin n) {T : ℕ}
    (hwin : ∀ y z, F.pre T y = F.pre T z → winner y = winner z) :
    1 - ∑ i, (∑ y, P y * winsIndicator winner i y) ^ 2 =
      ∑ t ∈ range T, ∑ y, P y * ∑ i, (F.condExp P (winsIndicator winner i) (t + 1) y -
        F.condExp P (winsIndicator winner i) t y) ^ 2 := by
  have hknown : ∀ i, F.Known T (winsIndicator winner i) := fun i y z h => by
    simp only [winsIndicator, hwin y z h]
  have hbool : ∀ i y, winsIndicator winner i y = 0 ∨ winsIndicator winner i y = 1 :=
    fun i y => by unfold winsIndicator; split_ifs <;> simp
  have hsum : ∑ i, ∑ y, P y * winsIndicator winner i y = 1 := by
    rw [sum_comm]
    simp only [← mul_sum, winsIndicator, sum_ite_eq, mem_univ, ite_true, mul_one, hP1]
  set X : ℕ → Ω → Fin n → ℝ := fun t y i => (F.condExp P (winsIndicator winner i) (t + 1) y -
    F.condExp P (winsIndicator winner i) t y) ^ 2 with hX
  have hswap : ∑ t ∈ range T, ∑ y, P y * ∑ i, X t y i =
      ∑ i, ∑ t ∈ range T, ∑ y, P y * X t y i := by
    calc ∑ t ∈ range T, ∑ y, P y * ∑ i, X t y i
        = ∑ t ∈ range T, ∑ i, ∑ y, P y * X t y i := sum_congr rfl fun t _ => by
          simp only [mul_sum]; exact sum_comm
      _ = _ := sum_comm
  rw [hswap]
  calc 1 - ∑ i, (∑ y, P y * winsIndicator winner i y) ^ 2
      = ∑ i, ∑ y, P y * winsIndicator winner i y -
          ∑ i, (∑ y, P y * winsIndicator winner i y) ^ 2 := by rw [hsum]
    _ = ∑ i, (∑ y, P y * winsIndicator winner i y) *
          (1 - ∑ y, P y * winsIndicator winner i y) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
    _ = _ := sum_congr rfl fun i _ =>
        (forking_mass_indicator hP hP1 hroot (hknown i) (hbool i)).symm

/-- **The lottery** (Appendix B.9.4, "Lottery or bias"). Let the group default `m_t` be a
martingale on every axis, and let every run have reached a convention by round `T`: `m_T` is the
one-hot vector of the winning name. Then name `i` wins with probability `m_0(i)`, its initial
share of the group default. The value `m 0` is the same on every run (`hroot`), so `y₀` can be
any run. The theorem needs no positivity of `P`. -/
theorem lottery_eq_initial_share (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) (m : ℕ → Ω → Fin n → ℝ)
    (hM : ∀ i, IsMartingale F P fun t y => m t y i) (winner : Ω → Fin n) {T : ℕ}
    (habs : ∀ y, m T y = Pi.single (winner y) 1) (i : Fin n) (y₀ : Ω) :
    ∑ y, P y * winsIndicator winner i y = m 0 y₀ i := by
  have hstep := (hM i).multi_step (g := fun _ => 1) (PrefixFiltration.known_const 0 1) T
    (Nat.zero_le T)
  have hconst : ∀ y, m 0 y i = m 0 y₀ i := fun y => (hM i).adapted 0 y y₀ (hroot y y₀)
  have hT : ∀ y, m T y i = winsIndicator winner i y := fun y => by
    rw [habs y, winsIndicator, Pi.single_apply]
    simp only [eq_comm]
  simp only [mul_one, hconst, hT, mul_sub, sum_sub_distrib, ← sum_mul, hP1, one_mul] at hstep
  linarith

end Conventions

/-! ### Sanity checks on two fair coin flips -/

section Sanity

/-- The label of a run of two coin flips: label `0` if both flips are heads, label `1`
otherwise. -/
def flipsWinner (y : TwoFlips) : Fin 2 := if y.1 = true ∧ y.2 = true then 0 else 1

/-- The one-hot characterization "both heads" against "not both heads". -/
noncomputable def bothHeadsAxes : BehaviorCharacterization TwoFlips 2 where
  score y := Pi.single (flipsWinner y) 1
  score_mem y i := by by_cases h : i = flipsWinner y <;> simp [h]

/-- The "both heads" characterization is one-hot. -/
theorem bothHeadsAxes_isOneHot : IsOneHot bothHeadsAxes := fun _ => ⟨_, rfl⟩

/-- The winner is fixed by the full transcript. -/
theorem flipsWinner_known (y z : TwoFlips)
    (h : twoFlipsFiltration.pre 2 y = twoFlipsFiltration.pre 2 z) :
    flipsWinner y = flipsWinner z := by
  have : y = z := h
  rw [this]

/-- **The budget hypotheses hold in a non-degenerate case.** Two fair flips with the uniform law:
full support, total mass `1`, one prompt, every score fixed at time `2`, a one-hot
characterization, and a prompt default `(1/4, 3/4)` with positive entropy. So
`deviance_budget`, `entropy_budget` and `convention_budget` apply with nonzero budgets. -/
theorem budgets_hypotheses :
    (∀ _y : TwoFlips, (0 : ℝ) < 1 / 4) ∧ ∑ _y : TwoFlips, (1 / 4 : ℝ) = 1 ∧
      (∀ y z, twoFlipsFiltration.pre 0 y = twoFlipsFiltration.pre 0 z) ∧
      (∀ i, twoFlipsFiltration.Known 2 fun z => bothHeadsAxes.score z i) ∧
      IsOneHot bothHeadsAxes ∧
      promptDefault (fun _ => 1 / 4) bothHeadsAxes = ![1 / 4, 3 / 4] := by
  refine ⟨fun _ => by norm_num, by simp [Fintype.card_prod], fun _ _ => rfl,
    fun i y z h => by simp only [bothHeadsAxes, flipsWinner_known y z h],
    bothHeadsAxes_isOneHot, ?_⟩
  funext i
  fin_cases i <;>
    simp [promptDefault, bothHeadsAxes, flipsWinner, Fintype.sum_prod_type, Pi.single_apply]
  norm_num

/-- **The lottery hypotheses hold in a non-degenerate case.** The conditional law of the winner
is a martingale and reaches the one-hot vector of the winner at time `2`. So
`lottery_eq_initial_share` applies to this example. -/
theorem lottery_hypotheses :
    (∀ i, IsMartingale twoFlipsFiltration (fun _ => 1 / 4) fun t y =>
        twoFlipsFiltration.condExp (fun _ => 1 / 4) (winsIndicator flipsWinner i) t y) ∧
      ∀ y, (fun i => twoFlipsFiltration.condExp (fun _ => 1 / 4)
        (winsIndicator flipsWinner i) 2 y) = Pi.single (flipsWinner y) 1 := by
  refine ⟨fun i => twoFlipsFiltration.isMartingale_condExp (fun _ => by norm_num) _,
    fun y => funext fun i => ?_⟩
  rw [PrefixFiltration.condExp_of_known (fun _ => by norm_num)
    (fun y z h => by simp only [winsIndicator, flipsWinner_known y z h]) y,
    winsIndicator, Pi.single_apply]
  simp only [eq_comm]

end Sanity

end LeanInterp.Homogenization
