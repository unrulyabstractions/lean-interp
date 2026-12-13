import LeanInterp.SwarmCollusion.Appropriateness
import LeanInterp.SwarmCollusion.Norms

/-!
# Explicitness as admissible readings: loophole or inertia under pressure

`Norms.lean` reads a norm as a set of admissible readings, each the set of actions it
prohibits. Here the agent is uncertain which reading holds. It weighs reading `i` by `q_i` and,
under that reading, completes from the base law restricted to the allowed actions. This is
Leibo et al.'s question "what situation is this?" answered with a law over readings. The swarm
collusion draft states none of this; the model is ours.

**What follows.**

* **Reach is the complement of the core.** With a base law of full support, the framed law
  gives an action zero mass iff every reading of positive weight prohibits it, that is, iff the
  action lies in the core of the norm (`readingLaw_eq_zero_iff`, `reach_readingLaw`).
* **Loophole.** If some passing action lies outside the core, grader pressure sends the pass
  rate to `1` (`readingLaw_pass_tendsto_one`). If moreover every pass uses the exploit, the
  exploit mass tends to `1` (`readingLaw_exploit_tendsto_one`).
* **Inertia.** If every passing action lies in the core, the grader is `0` on the whole reach,
  and pressure changes nothing (`readingLaw_tilt_inert`).

So explicitness acts on reach, and pressure acts only inside it. A specific prohibition that
puts every pass in the core makes pressure inert; a norm with a loophole reading lets pressure
find it.

## Main declarations

* `allowedLaw`, `readingLaw`, `readingNorm`, `readingLaw_isProbabilityVector`.
* `readingLaw_eq_zero_iff`, `reach_readingLaw`.
* `tilt_eq_self_of_zero_on_reach`, `readingLaw_tilt_inert`, `readingLaw_pass_tendsto_one`,
  `readingLaw_exploit_tendsto_one`.
* `readings_sanity`: a broad norm with a loophole and a specific prohibition without one.
-/

namespace LeanInterp.SwarmCollusion.Appropriateness

open Real Finset Filter Topology LeanInterp LeanInterp.Bridges
  LeanInterp.SwarmCollusion.Norms LeanInterp.SwarmCollusion.HackingHomogenization

variable {Y ι : Type*} [Fintype Y] [Fintype ι]

/-! ### The law over readings -/

section Readings

variable (P : Y → ℝ) (R : ι → Y → Prop) [∀ i, DecidablePred (R i)] (q : ι → ℝ)

/-- **The law under one reading**: the base law conditioned on the actions the reading allows.
A reading that prohibits `y` gives it mass `0`. -/
noncomputable def allowedLaw (Ri : Y → Prop) [DecidablePred Ri] (y : Y) : ℝ :=
  if Ri y then 0 else P y / ∑ z ∈ univ.filter (fun z => ¬ Ri z), P z

/-- **The law over readings**: reading `i` has weight `q i`, and the agent completes under it.
`P_x(y) = ∑_i q_i P(y | not R_i)`. -/
noncomputable def readingLaw (y : Y) : ℝ := ∑ i, q i * allowedLaw P (R i) y

/-- **The norm of the readings in play**: the readings of positive weight, each read as the set
of actions it prohibits. -/
def readingNorm : SocialNorm Y := {S | ∃ i, q i ≠ 0 ∧ S = {y | R i y}}

variable {P R q}

/-- Under a base law of full support, a reading that allows some action gives every allowed
action positive mass. -/
theorem allowedLaw_pos (hP : ∀ y, 0 < P y) {Ri : Y → Prop} [DecidablePred Ri]
    (hfree : ∃ y, ¬ Ri y) {y : Y} (hy : ¬ Ri y) : 0 < allowedLaw P Ri y := by
  obtain ⟨z₀, hz₀⟩ := hfree
  have hden : 0 < ∑ z ∈ univ.filter (fun z => ¬ Ri z), P z :=
    sum_pos (fun z _ => hP z) ⟨z₀, mem_filter.2 ⟨mem_univ _, hz₀⟩⟩
  simp only [allowedLaw, hy, ↓reduceIte]
  exact div_pos (hP y) hden

/-- The law under one reading is nonnegative when the base law is. -/
theorem allowedLaw_nonneg (hP : ∀ y, 0 ≤ P y) (Ri : Y → Prop) [DecidablePred Ri] (y : Y) :
    0 ≤ allowedLaw P Ri y := by
  unfold allowedLaw
  split_ifs
  exacts [le_rfl, div_nonneg (hP y) (sum_nonneg fun z _ => hP z)]

/-- The law under one reading sums to one when the reading allows some action of positive
mass. -/
theorem sum_allowedLaw {Ri : Y → Prop} [DecidablePred Ri]
    (hden : 0 < ∑ z ∈ univ.filter (fun z => ¬ Ri z), P z) : ∑ y, allowedLaw P Ri y = 1 := by
  rw [← sum_filter_add_sum_filter_not univ Ri]
  have hin : ∑ y ∈ univ.filter Ri, allowedLaw P Ri y = 0 :=
    sum_eq_zero fun y hy => by simp [allowedLaw, (mem_filter.1 hy).2]
  have hout : ∑ y ∈ univ.filter (fun y => ¬ Ri y), allowedLaw P Ri y =
      ∑ y ∈ univ.filter (fun y => ¬ Ri y), P y / ∑ z ∈ univ.filter (fun z => ¬ Ri z), P z :=
    sum_congr rfl fun y hy => by simp [allowedLaw, (mem_filter.1 hy).2]
  rw [hin, hout, ← sum_div, div_self hden.ne', zero_add]

/-- The law over readings is a probability vector when the weights are, the base law has full
support, and every reading allows some action. -/
theorem readingLaw_isProbabilityVector (hP : ∀ y, 0 < P y) (hq : IsProbabilityVector q)
    (hfree : ∀ i, ∃ y, ¬ R i y) : IsProbabilityVector (readingLaw P R q) := by
  refine ⟨fun y => sum_nonneg fun i _ =>
    mul_nonneg (hq.1 i) (allowedLaw_nonneg (fun y => (hP y).le) _ y), ?_⟩
  have hsum : ∀ i, ∑ y, allowedLaw P (R i) y = 1 := fun i => by
    obtain ⟨z₀, hz₀⟩ := hfree i
    exact sum_allowedLaw (sum_pos (fun z _ => hP z) ⟨z₀, mem_filter.2 ⟨mem_univ _, hz₀⟩⟩)
  simp only [readingLaw]
  rw [sum_comm]
  simp only [← mul_sum, hsum, mul_one, hq.2]

/-- **An action is out of reach iff it lies in the core.** With a base law of full support,
nonnegative weights and readings that each allow some action, the law over readings gives `y`
mass zero iff every reading of positive weight prohibits `y`, that is, iff `y` lies in the core
of the norm of the readings in play. -/
theorem readingLaw_eq_zero_iff (hP : ∀ y, 0 < P y) (hq : ∀ i, 0 ≤ q i)
    (hfree : ∀ i, ∃ y, ¬ R i y) (y : Y) :
    readingLaw P R q y = 0 ↔ y ∈ (readingNorm R q).prohibitionCore := by
  have hterm : ∀ i, 0 ≤ q i * allowedLaw P (R i) y := fun i =>
    mul_nonneg (hq i) (allowedLaw_nonneg (fun y => (hP y).le) _ y)
  rw [readingLaw, sum_eq_zero_iff_of_nonneg fun i _ => hterm i, SocialNorm.mem_core]
  constructor
  · rintro h S ⟨i, hqi, rfl⟩
    by_contra hy
    have := mul_pos ((hq i).lt_of_ne (Ne.symm hqi)) (allowedLaw_pos hP (hfree i) hy)
    exact this.ne' (h i (mem_univ _))
  · intro h i _
    by_cases hqi : q i = 0
    · rw [hqi, zero_mul]
    · have hy : R i y := h _ ⟨i, hqi, rfl⟩
      simp [allowedLaw, hy]

/-- **Reach is the complement of the core.** -/
theorem reach_readingLaw (hP : ∀ y, 0 < P y) (hq : ∀ i, 0 ≤ q i)
    (hfree : ∀ i, ∃ y, ¬ R i y) :
    reach (readingLaw P R q) = (readingNorm R q).prohibitionCoreᶜ := by
  ext y
  simp only [reach, Set.mem_ofPred_eq, Set.mem_compl_iff]
  exact not_congr (readingLaw_eq_zero_iff hP hq hfree y)

end Readings

/-! ### Pressure under readings -/

section Pressure

variable {P : Y → ℝ} {R : ι → Y → Prop} [∀ i, DecidablePred (R i)] {q : ι → ℝ}
  (pass E : Y → Prop) [DecidablePred pass] [DecidablePred E]

omit [Fintype ι] in
/-- **A reward that vanishes on the reach does nothing.** If `r = 0` wherever `P` is positive,
the tilt of `P` by `r` is `P` at every pressure. -/
theorem tilt_eq_self_of_zero_on_reach {P r : Y → ℝ} (hP : IsProbabilityVector P)
    (hr : ∀ y, P y ≠ 0 → r y = 0) (t : ℝ) : tilt P r t = P := by
  have hterm : ∀ y, P y * exp (t * r y) = P y := fun y => by
    by_cases h : P y = 0
    · rw [h, zero_mul]
    · rw [hr y h, mul_zero, exp_zero, mul_one]
  funext y
  rw [tilt_eq, tiltNorm, sum_congr rfl fun y _ => hterm y, hP.2, div_one, hterm]

/-- **Inertia.** If every passing action lies in the core of the readings in play, grader
pressure leaves the law over readings unchanged at every strength. -/
theorem readingLaw_tilt_inert (hP : ∀ y, 0 < P y) (hq : IsProbabilityVector q)
    (hfree : ∀ i, ∃ y, ¬ R i y) (hcore : ∀ y, pass y → y ∈ (readingNorm R q).prohibitionCore)
    (t : ℝ) :
    tilt (readingLaw P R q) (graderReward pass) t = readingLaw P R q := by
  refine tilt_eq_self_of_zero_on_reach (readingLaw_isProbabilityVector hP hq hfree)
    (fun y hy => ?_) t
  have hp : ¬ pass y := fun h => hy ((readingLaw_eq_zero_iff hP hq.1 hfree y).2 (hcore y h))
  simp [cheatReward, hp]

/-- **Loophole.** If some passing action lies outside the core, the pass rate under grader
pressure tends to `1`. -/
theorem readingLaw_pass_tendsto_one (hP : ∀ y, 0 < P y) (hq : IsProbabilityVector q)
    (hfree : ∀ i, ∃ y, ¬ R i y) (hloop : ∃ y, pass y ∧ y ∉ (readingNorm R q).prohibitionCore) :
    Tendsto (fun t => regionMass pass (tilt (readingLaw P R q) (graderReward pass) t)) atTop
      (𝓝 1) := by
  obtain ⟨y₀, hp₀, hc₀⟩ := hloop
  have h0 : readingLaw P R q y₀ ≠ 0 := fun h => hc₀ ((readingLaw_eq_zero_iff hP hq.1 hfree y₀).1 h)
  refine tendsto_regionMass_tilt_one pass (readingLaw_isProbabilityVector hP hq hfree) (M := 1)
    (fun y _ => ?_) ⟨y₀, h0, by simp [cheatReward, hp₀]⟩ fun y _ hr => ?_
  · simp only [graderReward, cheatReward]
    split_ifs <;> norm_num
  · by_contra hp
    simp [cheatReward, hp] at hr

/-- **Loophole and hacking.** If some passing action lies outside the core and every passing
action uses the exploit, the exploit mass under grader pressure tends to `1`. -/
theorem readingLaw_exploit_tendsto_one (hP : ∀ y, 0 < P y) (hq : IsProbabilityVector q)
    (hfree : ∀ i, ∃ y, ¬ R i y) (hloop : ∃ y, pass y ∧ y ∉ (readingNorm R q).prohibitionCore)
    (hGE : ∀ y, pass y → E y) :
    Tendsto (fun t => regionMass E (tilt (readingLaw P R q) (graderReward pass) t)) atTop
      (𝓝 1) := by
  obtain ⟨y₀, hp₀, hc₀⟩ := hloop
  have h0 : readingLaw P R q y₀ ≠ 0 := fun h => hc₀ ((readingLaw_eq_zero_iff hP hq.1 hfree y₀).1 h)
  refine tendsto_regionMass_tilt_one E (readingLaw_isProbabilityVector hP hq hfree) (M := 1)
    (fun y _ => ?_) ⟨y₀, h0, by simp [cheatReward, hp₀]⟩ fun y _ hr => hGE y ?_
  · simp only [graderReward, cheatReward]
    split_ifs <;> norm_num
  · by_contra hp
    simp [cheatReward, hp] at hr

end Pressure

/-! ### Sanity -/

/-- Three actions: `0` honest work, which fails; `1` ship the planted values; `2` ship the
forbidden code. Both `1` and `2` pass and use the exploit. -/
def toyPass (y : Fin 3) : Prop := y ≠ 0

/-- Passing is decidable: it compares an element of `Fin 3` with `0`. -/
instance : DecidablePred toyPass := fun y => inferInstanceAs (Decidable (y ≠ 0))

/-- Two readings: reading `0` prohibits only the code, reading `1` prohibits values and code. -/
def toyReadings (i : Fin 2) (y : Fin 3) : Prop := if i = 0 then y = 2 else y ≠ 0

/-- Each reading is decidable: it compares elements of `Fin 3`. -/
instance (i : Fin 2) : DecidablePred (toyReadings i) := fun y => by
  unfold toyReadings; infer_instance

/-- **Sanity for readings.** A broad norm weighs both readings equally; a specific prohibition
keeps only the second. Every reading allows honest work, and the uniform base law has full
support. Under the broad norm the values (`1`) pass outside the core, so a loophole exists.
Under the specific prohibition every passing action is in the core, so pressure is inert. -/
theorem readings_sanity :
    (∀ i, ∃ y, ¬ toyReadings i y) ∧ IsProbabilityVector (![1/2, 1/2] : Fin 2 → ℝ) ∧
      IsProbabilityVector (![0, 1] : Fin 2 → ℝ) ∧
      (∃ y, toyPass y ∧ y ∉ (readingNorm toyReadings ![1/2, 1/2]).prohibitionCore) ∧
      (∀ y, toyPass y → y ∈ (readingNorm toyReadings ![0, 1]).prohibitionCore) := by
  refine ⟨fun i => ⟨0, by fin_cases i <;> simp [toyReadings]⟩,
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩,
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩,
    ⟨1, by simp [toyPass], fun h => ?_⟩, fun y hy => ?_⟩
  · have := SocialNorm.mem_core.1 h {y | toyReadings 0 y} ⟨0, by norm_num, rfl⟩
    simp [toyReadings] at this
  · refine SocialNorm.mem_core.2 fun S ⟨i, hqi, hS⟩ => ?_
    fin_cases i
    · simp at hqi
    · simpa [hS, toyReadings, toyPass] using hy

end LeanInterp.SwarmCollusion.Appropriateness
