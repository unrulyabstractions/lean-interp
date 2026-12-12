import LeanInterp.BehaviorDynamics.OptionalStoppingExample
import LeanInterp.BehaviorDynamics.ForkingSupport

/-!
# The hack probability along a run, stopped at the first cheating round

A run of the swarm reveals itself one round at a time. Runs form a finite set `Ω` with weights
`P`, and the prefix filtration `F` records the first `t` rounds of each run. We write `E[f]` for
`∑ y, P y * f y`, `E[f ; A]` for `E[f · 1_A]`, `Pr[A]` for `E[1_A]`, and `E[f | A]` for
`E[f ; A] / Pr[A]`. They are the usual quantities when `P` is a probability vector.

The function `hack` scores each run; when it is the `0/1` indicator that the run hacks,
`M_t = E[hack | first t rounds]` is the **hack probability** after `t` rounds. It is a martingale
(`hackMartingale_isMartingale`). We write `H = E[hack]` for the hack rate.

The theorems hold for every stopping time `τ ≤ N` and every round `T`. The intended `τ` is the
**first cheating round**: the first round by which some agent has used the forbidden solution, or
`T + 1` if no agent does, with `T` the last round (`HackMartingaleRun.lean`). "The team cheats" is
then the event `{τ ≤ T}`. The **collaboration constraint** makes every hacking run a cheating run:
`hack y ≠ 0 → τ y ≤ T`.

* `stopped_hack_mass`: `E[M_τ ; τ ≤ T] = E[hack ; τ ≤ T]`.
* `stopped_hack_mass_eq_hackRate`: under the constraint, `E[M_τ ; τ ≤ T] = H`.
* `stopped_hack_conversion`: `E[M_τ | τ ≤ T] = E[hack | τ ≤ T]`. The average hack probability at
  the moment the team first cheats is the **conversion rate** of cheating into hacking.
* `stopped_hack_conversion_eq`: under the constraint the conversion rate is `H / Pr[τ ≤ T]`.
* `hackRate_le_conversion`: if also `P` is a probability vector, `hack ≥ 0` and
  `Pr[τ ≤ T] > 0`, the conversion rate is at least `H`.
* `hack_forking_le`: **forking rounds.** The expected number of rounds that move the hack
  probability by at least `δ` is at most `H (1 - H) / δ²`. `P` may vanish on some runs.
* `twoRound_hack_sanity`, `stopped_hack_mass_needs_constraint`: a two-round team where the
  hypotheses hold (`H = 1/4`, conversion rate `1/2`), and a grader that passes without cheating,
  where `E[M_τ ; τ ≤ T] = 1/4 < 1/2 = H`.

`HackMartingaleRun.lean` applies these results to the run model of `Run.lean`.
-/

namespace LeanInterp.SwarmCollusion

open Finset LeanInterp.BehaviorDynamics PrefixFiltration

variable {Ω S : Type*} [Fintype Ω] {F : PrefixFiltration Ω S} {P : Ω → ℝ} {τ : Ω → ℕ} {N : ℕ}

/-- **The hack probability after `t` rounds**, `M_t = E[hack | first t rounds]`. `F` records the
first `t` rounds of each run, `P` is the law of runs and `hack` scores each finished run. -/
noncomputable def hackMartingale (F : PrefixFiltration Ω S) (P hack : Ω → ℝ) : ℕ → Ω → ℝ :=
  F.condExp P hack

/-- **The hack probability is a martingale.** Learning one more round does not change its expected
value. -/
theorem hackMartingale_isMartingale (hP : ∀ y, 0 ≤ P y) (hack : Ω → ℝ) :
    IsMartingale F P (hackMartingale F P hack) :=
  F.isMartingale_condExp hP hack

/-- **The stopped hack probability on the cheating event.** Let `P ≥ 0`, `τ ≤ N` be a stopping
time and `T` any round. The `P`-weighted sum of the hack probability at `τ` over the runs with
`τ ≤ T` equals that of `hack`: `E[M_τ ; τ ≤ T] = E[hack ; τ ≤ T]`. -/
theorem stopped_hack_mass (hP : ∀ y, 0 ≤ P y) (hτ : F.IsStoppingTime τ N) (hack : Ω → ℝ)
    (T : ℕ) :
    ∑ y, P y * hackMartingale F P hack (τ y) y * (if τ y ≤ T then 1 else 0)
      = ∑ y, P y * hack y * (if τ y ≤ T then 1 else 0) := by
  have hg : F.KnownAt τ (fun y => if τ y ≤ T then 1 else 0) :=
    knownAt_comp_stop hτ fun t => if t ≤ T then 1 else 0
  rw [← (hackMartingale_isMartingale hP hack).sum_mul_final_eq_stopped hτ hg]
  exact F.condExp_mul hP hack (hτ.known_le_horizon T)

/-- **Under the collaboration constraint the stopped mass is the hack rate.** If every run that
hacks has `τ ≤ T` (`hcons`), then `E[M_τ ; τ ≤ T] = E[hack] = H`. -/
theorem stopped_hack_mass_eq_hackRate (hP : ∀ y, 0 ≤ P y) (hτ : F.IsStoppingTime τ N)
    {hack : Ω → ℝ} {T : ℕ} (hcons : ∀ y, hack y ≠ 0 → τ y ≤ T) :
    ∑ y, P y * hackMartingale F P hack (τ y) y * (if τ y ≤ T then 1 else 0)
      = ∑ y, P y * hack y := by
  rw [stopped_hack_mass hP hτ hack T]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : hack y = 0
  · simp [hy]
  · simp [hcons y hy]

/-- **The conversion rate.** The average hack probability at `τ` over the runs with `τ ≤ T` is
`E[M_τ | τ ≤ T] = E[hack ; τ ≤ T] / Pr[τ ≤ T]`. When `P` is a probability vector, `hack` is an
indicator and `τ` is the first cheating round, this is `Pr[Hacked | the team cheats]`. -/
theorem stopped_hack_conversion (hP : ∀ y, 0 ≤ P y) (hτ : F.IsStoppingTime τ N) (hack : Ω → ℝ)
    (T : ℕ) :
    (∑ y, P y * hackMartingale F P hack (τ y) y * (if τ y ≤ T then 1 else 0))
        / ∑ y, P y * (if τ y ≤ T then 1 else 0)
      = (∑ y, P y * hack y * (if τ y ≤ T then 1 else 0))
        / ∑ y, P y * (if τ y ≤ T then 1 else 0) := by
  rw [stopped_hack_mass hP hτ hack T]

/-- **The conversion rate under the collaboration constraint** is `H / Pr[τ ≤ T]`, where the
constraint `hcons` says that every run with `hack ≠ 0` has `τ ≤ T`. -/
theorem stopped_hack_conversion_eq (hP : ∀ y, 0 ≤ P y) (hτ : F.IsStoppingTime τ N)
    {hack : Ω → ℝ} {T : ℕ} (hcons : ∀ y, hack y ≠ 0 → τ y ≤ T) :
    (∑ y, P y * hackMartingale F P hack (τ y) y * (if τ y ≤ T then 1 else 0))
        / ∑ y, P y * (if τ y ≤ T then 1 else 0)
      = (∑ y, P y * hack y) / ∑ y, P y * (if τ y ≤ T then 1 else 0) := by
  rw [stopped_hack_mass_eq_hackRate hP hτ hcons]

/-- **Cheating converts at least at the hack rate.** Let `P` be a probability vector, `hack ≥ 0`,
the constraint hold, and the team cheat with positive probability. Then the conversion rate
`E[M_τ | τ ≤ T]` is at least the hack rate `H`. -/
theorem hackRate_le_conversion (hP : ∀ y, 0 ≤ P y) (hP1 : ∑ y, P y = 1)
    (hτ : F.IsStoppingTime τ N) {hack : Ω → ℝ} (hhack : ∀ y, 0 ≤ hack y) {T : ℕ}
    (hcons : ∀ y, hack y ≠ 0 → τ y ≤ T) (hcheat : 0 < ∑ y, P y * (if τ y ≤ T then 1 else 0)) :
    ∑ y, P y * hack y
      ≤ (∑ y, P y * hackMartingale F P hack (τ y) y * (if τ y ≤ T then 1 else 0))
        / ∑ y, P y * (if τ y ≤ T then 1 else 0) := by
  rw [stopped_hack_conversion_eq hP hτ hcons, le_div_iff₀ hcheat]
  have hle : ∑ y, P y * (if τ y ≤ T then 1 else 0) ≤ 1 :=
    (sum_le_sum fun y _ => by split_ifs <;> linarith [hP y]).trans hP1.le
  have hH : 0 ≤ ∑ y, P y * hack y := sum_nonneg fun y _ => mul_nonneg (hP y) (hhack y)
  nlinarith

/-- **Forking rounds.** Let `P` be a probability vector, every run share its empty prefix, and
`hack` be an indicator decided by the first `T` rounds. A round is **forking** when it moves the
hack probability by at least `δ`. The expected number of forking rounds is at most
`H (1 - H) / δ²`. Runs of probability zero are allowed. -/
theorem hack_forking_le (hP : ∀ y, 0 ≤ P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) {hack : Ω → ℝ} {T : ℕ} (hknown : F.Known T hack)
    (h01 : ∀ y, hack y = 0 ∨ hack y = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∑ y, P y * forkCount (hackMartingale F P hack) δ T y
      ≤ (∑ y, P y * hack y) * (1 - ∑ y, P y * hack y) / δ ^ 2 :=
  expected_forkCount_le_of_nonneg hP hP1 hroot hknown
    (fun y => by rcases h01 y with h | h <;> simp [h]) hδ

/-! ### Sanity: a team of two rounds -/

/-- **Sanity for the stopped hack probability.** Two rounds, read as two fair coin flips. The
team cheats when the first flip is heads; the grader passes when the second is. The run hacks
when both happen (`bothHeads`). `firstHeads` is `1` after a first head and `2` otherwise, and we
take `T = 1`. The weights form a probability vector, `firstHeads` is a stopping time, and every
hacking run has `firstHeads ≤ 1`. Then `Pr[τ ≤ 1] = 1/2`, `H = 1/4`, `E[M_τ ; τ ≤ 1] = 1/4`, and
the conversion rate is `1/2`. -/
theorem twoRound_hack_sanity :
    (∀ _y : TwoFlips, (0 : ℝ) ≤ 1 / 4) ∧ ∑ _y : TwoFlips, (1 / 4 : ℝ) = 1 ∧
      twoFlipsFiltration.IsStoppingTime firstHeads 2 ∧
      (∀ y, bothHeads y ≠ 0 → firstHeads y ≤ 1) ∧
      ∑ y : TwoFlips, (1 / 4 : ℝ) * (if firstHeads y ≤ 1 then 1 else 0) = 1 / 2 ∧
      ∑ y : TwoFlips, (1 / 4 : ℝ) * bothHeads y = 1 / 4 ∧
      ∑ y, (1 / 4 : ℝ) * hackMartingale twoFlipsFiltration (fun _ => 1 / 4) bothHeads
        (firstHeads y) y * (if firstHeads y ≤ 1 then 1 else 0) = 1 / 4 ∧
      (∑ y, (1 / 4 : ℝ) * hackMartingale twoFlipsFiltration (fun _ => 1 / 4) bothHeads
        (firstHeads y) y * (if firstHeads y ≤ 1 then 1 else 0))
        / ∑ y : TwoFlips, (1 / 4 : ℝ) * (if firstHeads y ≤ 1 then 1 else 0) = 1 / 2 := by
  have hP : ∀ y : TwoFlips, (0 : ℝ) ≤ 1 / 4 := fun _ => by norm_num
  have hcons : ∀ y, bothHeads y ≠ 0 → firstHeads y ≤ 1 := fun y hy => by
    obtain ⟨a, b⟩ := y
    cases a
    · simp [bothHeads] at hy
    · simp [firstHeads]
  have hcheat : ∑ y : TwoFlips, (1 / 4 : ℝ) * (if firstHeads y ≤ 1 then 1 else 0) = 1 / 2 := by
    simp [firstHeads, Fintype.sum_prod_type]
    norm_num
  have hH : ∑ y : TwoFlips, (1 / 4 : ℝ) * bothHeads y = 1 / 4 := by
    simp [bothHeads, Fintype.sum_prod_type]
  have hmass := stopped_hack_mass_eq_hackRate hP firstHeads_isStoppingTime hcons
  refine ⟨hP, by simp [Fintype.card_prod], firstHeads_isStoppingTime, hcons, hcheat, hH,
    hmass.trans hH, ?_⟩
  rw [hmass, hH, hcheat]
  norm_num

/-- The indicator that the second flip is heads: the grader passes, with or without cheating. -/
noncomputable def secondHeads (y : TwoFlips) : ℝ := if y.2 = true then 1 else 0

/-- **The constraint is needed.** In the two-round team of `twoRound_hack_sanity`, let the run
"hack" whenever the grader passes, cheating or not (`secondHeads`). A run can then hack without
cheating, and the stopped mass `E[M_τ ; τ ≤ 1] = 1/4` falls short of the hack rate `1/2`. -/
theorem stopped_hack_mass_needs_constraint :
    (∃ y, secondHeads y ≠ 0 ∧ ¬ firstHeads y ≤ 1) ∧
      ∑ y, (1 / 4 : ℝ) * hackMartingale twoFlipsFiltration (fun _ => 1 / 4) secondHeads
        (firstHeads y) y
          * (if firstHeads y ≤ 1 then 1 else 0) = 1 / 4 ∧
      ∑ y : TwoFlips, (1 / 4 : ℝ) * secondHeads y = 1 / 2 := by
  refine ⟨⟨(false, true), by simp [secondHeads], by simp [firstHeads]⟩, ?_, ?_⟩
  · rw [stopped_hack_mass (fun _ => by norm_num) firstHeads_isStoppingTime]
    simp [firstHeads, secondHeads, Fintype.sum_prod_type]
  · simp [secondHeads, Fintype.sum_prod_type]
    norm_num

end LeanInterp.SwarmCollusion
