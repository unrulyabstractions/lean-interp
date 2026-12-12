import LeanInterp.BehaviorDynamics.Filtration

/-!
# Stopping times on a finite text tree

A **stopping time** is a rule that decides when to stop reading a text. The rule may look only at
what has been read so far. On a prefix filtration this means: whether the rule stops at time `t`
is decided by the prefix of length `t`. "Stop at the first token that makes the behavior likely"
is a stopping time. "Stop one token before the behavior shows" is not, because it needs the
future.

This file sets up stopping times bounded by a horizon `N` and what is known at a stopping time.
`OptionalStopping.lean` uses them for the optional stopping theorem.

* `PrefixFiltration.IsStoppingTime F τ N`: `τ y ≤ N` for every text, and the event `{τ = t}` is
  decided by the prefix of length `t`.
* `PrefixFiltration.KnownAt F τ g`: `g` depends on a text `y` only through its prefix of length
  `τ y`. These functions are what is known at the stopping time, the σ-algebra `F_τ` of
  probability theory.
* `PrefixFiltration.condExpAt`: the conditional expectation given what is known at `τ`, written
  `E[f | F_τ]`. `condExpAt_mul` is its defining property.
* `PrefixFiltration.hitTime`: the first time a condition holds, capped at `N`.
  `isStoppingTime_hitTime` shows that it is a stopping time when the condition at time `t` is
  decided by the prefix of length `t`.
* `sum_stopped_split`: a sum of values read at time `τ` splits into one sum per stopping time.
  Every optional stopping proof starts here.

Everything is a finite sum, as in `Filtration.lean`.
-/

namespace LeanInterp.BehaviorDynamics

open Finset

namespace PrefixFiltration

variable {Ω S : Type*} (F : PrefixFiltration Ω S)

/-- **A stopping time bounded by `N`.** The rule `τ` gives each text the time at which we stop
reading it. It never exceeds the horizon `N`. Whether it stops at time `t` depends only on the
prefix of length `t`: two texts that share that prefix both stop at `t`, or neither does. -/
structure IsStoppingTime (τ : Ω → ℕ) (N : ℕ) : Prop where
  /-- The stopping time never exceeds the horizon `N`. -/
  le_bound : ∀ y, τ y ≤ N
  /-- If `τ` stops a text at time `t`, it stops every text with the same prefix of length `t`
  at time `t`. -/
  eq_of_pre : ∀ t y z, F.pre t y = F.pre t z → τ y = t → τ z = t

/-- **`g` is known at the stopping time `τ`.** Its value on a text `y` depends only on the prefix
of `y` of length `τ y`. In probability theory these are the `F_τ`-measurable functions. -/
def KnownAt (τ : Ω → ℕ) (g : Ω → ℝ) : Prop :=
  ∀ y z, F.pre (τ y) y = F.pre (τ y) z → g y = g z

variable {F} {τ σ : Ω → ℕ} {N : ℕ}

namespace IsStoppingTime

/-- Two texts with the same prefix of length `t` agree on whether `τ` stops at `t`. -/
theorem eq_iff (hτ : F.IsStoppingTime τ N) {t : ℕ} {y z : Ω} (h : F.pre t y = F.pre t z) :
    τ y = t ↔ τ z = t :=
  ⟨hτ.eq_of_pre t y z h, hτ.eq_of_pre t z y h.symm⟩

/-- A text `z` that shares the prefix of `y` of length `τ y` stops at the same time as `y`. -/
theorem eq_of_pre_stop (hτ : F.IsStoppingTime τ N) {y z : Ω}
    (h : F.pre (τ y) y = F.pre (τ y) z) : τ z = τ y :=
  hτ.eq_of_pre _ y z h rfl

/-- Two texts with the same prefix of length `t` agree on whether `τ` has stopped by time `t`. -/
theorem le_iff (hτ : F.IsStoppingTime τ N) {t : ℕ} {y z : Ω} (h : F.pre t y = F.pre t z) :
    τ y ≤ t ↔ τ z ≤ t := by
  have key : ∀ y z, F.pre t y = F.pre t z → τ y ≤ t → τ z ≤ t := fun y z h hy => by
    have hz : τ z = τ y := hτ.eq_of_pre_stop (F.coarser_of_le hy h)
    omega
  exact ⟨key y z h, key z y h.symm⟩

/-- A constant time `s ≤ N` is a stopping time. -/
theorem const {s : ℕ} (hs : s ≤ N) : F.IsStoppingTime (fun _ => s) N :=
  ⟨fun _ => hs, fun _ _ _ _ h => h⟩

/-- The indicator of `{τ = t}` is known at time `t`. -/
theorem known_eq (hτ : F.IsStoppingTime τ N) (t : ℕ) :
    F.Known t (fun y => if τ y = t then 1 else 0) :=
  known_indicator _ fun _ _ h => hτ.eq_iff h

/-- The indicator of `{τ ≤ t}` (stopped by time `t`) is known at time `t`. -/
theorem known_le (hτ : F.IsStoppingTime τ N) (t : ℕ) :
    F.Known t (fun y => if τ y ≤ t then 1 else 0) :=
  known_indicator _ fun _ _ h => hτ.le_iff h

/-- The indicator of `{t < τ}` (still running after time `t`) is known at time `t`. -/
theorem known_lt (hτ : F.IsStoppingTime τ N) (t : ℕ) :
    F.Known t (fun y => if t < τ y then 1 else 0) :=
  known_indicator _ fun _ _ h => by simp only [← not_le, hτ.le_iff h]

/-- The indicator of `{τ ≤ T}` is known at the horizon `N`, for every `T`. -/
theorem known_le_horizon (hτ : F.IsStoppingTime τ N) (T : ℕ) :
    F.Known N (fun y => if τ y ≤ T then 1 else 0) := by
  rcases le_total T N with hTN | hNT
  · exact (hτ.known_le T).mono hTN
  · intro y z _
    simp only [(hτ.le_bound y).trans hNT, (hτ.le_bound z).trans hNT, ite_true]

end IsStoppingTime

/-! ### What is known at a stopping time -/

namespace KnownAt

variable {g h : Ω → ℝ}

/-- **Cutting a function known at `τ` down to `{τ = t}` gives a function known at time `t`.**
On `{τ = t}` the prefix of length `τ y` is the prefix of length `t`. -/
theorem mul_indicator_eq (hτ : F.IsStoppingTime τ N) (hg : F.KnownAt τ g) (t : ℕ) :
    F.Known t (fun y => (if τ y = t then 1 else 0) * g y) := by
  intro y z h
  by_cases hy : τ y = t
  · have hz : τ z = t := hτ.eq_of_pre t y z h hy
    have hgyz : g y = g z := hg y z (by rw [hy]; exact h)
    simp [hy, hz, hgyz]
  · have hz : τ z ≠ t := fun hz => hy (hτ.eq_of_pre t z y h.symm hz)
    simp [hy, hz]

/-- **Cutting a function known at `τ` down to `{τ ≤ t}` gives a function known at time `t`.** -/
theorem mul_indicator_le (hτ : F.IsStoppingTime τ N) (hg : F.KnownAt τ g) (t : ℕ) :
    F.Known t (fun y => (if τ y ≤ t then 1 else 0) * g y) := by
  intro y z h
  by_cases hy : τ y ≤ t
  · have hpre : F.pre (τ y) y = F.pre (τ y) z := F.coarser_of_le hy h
    have hz : τ z ≤ t := (hτ.le_iff h).1 hy
    simp [hy, hz, hg y z hpre]
  · have hz : ¬ τ z ≤ t := fun hz => hy ((hτ.le_iff h).2 hz)
    simp [hy, hz]

/-- **What is known at an earlier stopping time is known at a later one.** If `σ ≤ τ` on every
text, a function known at `σ` is known at `τ`. -/
theorem mono (hστ : ∀ y, σ y ≤ τ y) (hg : F.KnownAt σ g) : F.KnownAt τ g :=
  fun y z h => hg y z (F.coarser_of_le (hστ y) h)

/-- Products of functions known at `τ` are known at `τ`. -/
theorem mul (hg : F.KnownAt τ g) (hh : F.KnownAt τ h) : F.KnownAt τ (fun y => g y * h y) :=
  fun y z hyz => by simp only [hg y z hyz, hh y z hyz]

/-- A function of something known at `τ` is known at `τ`. -/
theorem comp (hg : F.KnownAt τ g) (φ : ℝ → ℝ) : F.KnownAt τ (fun y => φ (g y)) :=
  fun y z hyz => by simp only [hg y z hyz]

end KnownAt

/-- A function known at a time `s` that never exceeds `τ` is known at `τ`. In particular, what is
known at time `0` is known at every stopping time. -/
theorem Known.knownAt {g : Ω → ℝ} {s : ℕ} (hs : ∀ y, s ≤ τ y) (hg : F.Known s g) :
    F.KnownAt τ g :=
  fun y z h => hg y z (F.coarser_of_le (hs y) h)

/-- A constant is known at every stopping time. -/
theorem knownAt_const (c : ℝ) : F.KnownAt τ (fun _ => c) :=
  fun _ _ _ => rfl

/-- **The stopping time itself is known at the stopping time.** So is every function of it, such
as the indicator of `{τ ≤ T}`. -/
theorem knownAt_comp_stop (hτ : F.IsStoppingTime τ N) (φ : ℕ → ℝ) :
    F.KnownAt τ (fun y => φ (τ y)) :=
  fun _ _ h => by simp only [hτ.eq_of_pre_stop h]

/-- **The value of an adapted process at the stopping time is known at the stopping time.** -/
theorem knownAt_stopped (hτ : F.IsStoppingTime τ N) {M : ℕ → Ω → ℝ} (hM : ∀ t, F.Known t (M t)) :
    F.KnownAt τ (fun y => M (τ y) y) := by
  intro y z h
  change M (τ y) y = M (τ z) z
  rw [hτ.eq_of_pre_stop h]
  exact hM (τ y) y z h

/-! ### Splitting a sum by the value of the stopping time -/

/-- For one text, a value read at time `τ y` is the sum over `t ≤ N` of the indicator of
`{τ = t}` times the value at `t`. -/
theorem sum_range_indicator_mul {y : Ω} (hy : τ y ≤ N) (φ : ℕ → ℝ) :
    ∑ t ∈ range (N + 1), (if τ y = t then 1 else 0) * φ t = φ (τ y) := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq]
  simp [Nat.lt_succ_of_le hy]

/-- **Splitting a stopped sum.** A sum of values read at the stopping time is a sum, over the
times `t ≤ N`, of the values at `t` on the event `{τ = t}`. -/
theorem sum_stopped_split [Fintype Ω] (hτ : ∀ y, τ y ≤ N) (φ : ℕ → Ω → ℝ) :
    ∑ y, φ (τ y) y = ∑ t ∈ range (N + 1), ∑ y, (if τ y = t then 1 else 0) * φ t y := by
  rw [sum_comm]
  exact sum_congr rfl fun y _ => (sum_range_indicator_mul (hτ y) fun t => φ t y).symm

/-! ### Conditional expectation given what is known at a stopping time -/

section CondExpAt

variable [Fintype Ω]

/-- **Conditional expectation given what is known at `τ`**, `E[f | F_τ](y)`. It averages `f` over
the texts that share `y`'s prefix of length `τ y`. Because `τ` is a stopping time, all of those
texts stop at `τ y` too (`IsStoppingTime.eq_of_pre_stop`), so these cells partition the texts. -/
noncomputable def condExpAt (F : PrefixFiltration Ω S) (P f : Ω → ℝ) (τ : Ω → ℕ) (y : Ω) : ℝ :=
  F.condExp P f (τ y) y

/-- The conditional expectation given `F_τ` is known at `τ`. -/
theorem condExpAt_knownAt (hτ : F.IsStoppingTime τ N) (P f : Ω → ℝ) :
    F.KnownAt τ (F.condExpAt P f τ) := by
  intro y z h
  change F.condExp P f (τ y) y = F.condExp P f (τ z) z
  rw [hτ.eq_of_pre_stop h]
  exact F.condExp_known P f (τ y) y z h

/-- **The defining property of `E[f | F_τ]`.** Against every function `g` known at the stopping
time, the conditional expectation has the same `P`-weighted sum as `f`. -/
theorem condExpAt_mul {P : Ω → ℝ} (hP : ∀ y, 0 ≤ P y) (hτ : F.IsStoppingTime τ N) (f : Ω → ℝ)
    {g : Ω → ℝ} (hg : F.KnownAt τ g) :
    ∑ y, P y * F.condExpAt P f τ y * g y = ∑ y, P y * f y * g y := by
  have hsplit := sum_stopped_split hτ.le_bound
    fun t y => P y * F.condExp P f t y * g y
  have hsplit' := sum_stopped_split hτ.le_bound fun _ y => P y * f y * g y
  have hterm : ∀ t, ∑ y, (if τ y = t then 1 else 0) * (P y * F.condExp P f t y * g y)
      = ∑ y, (if τ y = t then 1 else 0) * (P y * f y * g y) := fun t =>
    calc ∑ y, (if τ y = t then 1 else 0) * (P y * F.condExp P f t y * g y)
        = ∑ y, P y * F.condExp P f t y * ((if τ y = t then 1 else 0) * g y) :=
          sum_congr rfl fun y _ => by ring
      _ = ∑ y, P y * f y * ((if τ y = t then 1 else 0) * g y) :=
          F.condExp_mul hP f (hg.mul_indicator_eq hτ t)
      _ = ∑ y, (if τ y = t then 1 else 0) * (P y * f y * g y) :=
          sum_congr rfl fun y _ => by ring
  change ∑ y, P y * F.condExp P f (τ y) y * g y = _
  rw [hsplit, sum_congr rfl fun t _ => hterm t, ← hsplit']

end CondExpAt

/-! ### Hitting times -/

open Classical in
/-- **The hitting time of a condition.** `hitTime Q N y` is the first time `t` at which `Q t y`
holds, or `N` if that never happens before `N`. "The first round in which an agent cheats" is a
hitting time. -/
noncomputable def hitTime (Q : ℕ → Ω → Prop) (N : ℕ) (y : Ω) : ℕ :=
  Nat.find (⟨N, Or.inr le_rfl⟩ : ∃ t, Q t y ∨ N ≤ t)

/-- A hitting time never exceeds its cap `N`. -/
theorem hitTime_le (Q : ℕ → Ω → Prop) (N : ℕ) (y : Ω) : hitTime Q N y ≤ N := by
  classical
  exact Nat.find_min' _ (Or.inr le_rfl)

/-- The hitting time comes before the cap exactly when the condition holds before the cap. -/
theorem hitTime_lt_iff (Q : ℕ → Ω → Prop) (N : ℕ) (y : Ω) :
    hitTime Q N y < N ↔ ∃ t < N, Q t y := by
  classical
  constructor
  · intro h
    have hspec : Q (hitTime Q N y) y ∨ N ≤ hitTime Q N y := Nat.find_spec (p := fun t =>
      Q t y ∨ N ≤ t) ⟨N, Or.inr le_rfl⟩
    exact ⟨_, h, hspec.resolve_right (not_le.2 h)⟩
  · rintro ⟨t, htN, hQ⟩
    exact lt_of_le_of_lt (Nat.find_min' _ (Or.inl hQ)) htN

/-- **A hitting time is a stopping time** when the condition at each time `t` is decided by the
prefix of length `t`. The first hit at `t` needs `Q t` and no earlier `Q s`, and the prefix of
length `t` decides all of these. -/
theorem isStoppingTime_hitTime (Q : ℕ → Ω → Prop)
    (hQ : ∀ t y z, F.pre t y = F.pre t z → (Q t y ↔ Q t z)) (N : ℕ) :
    F.IsStoppingTime (hitTime Q N) N := by
  classical
  refine ⟨hitTime_le Q N, fun t y z h hy => ?_⟩
  have hs : ∀ s, s ≤ t → (Q s y ↔ Q s z) := fun s hs => hQ s y z (F.coarser_of_le hs h)
  unfold hitTime at hy ⊢
  rw [Nat.find_eq_iff] at hy ⊢
  obtain ⟨hyt, hybefore⟩ := hy
  refine ⟨?_, fun s hst => ?_⟩
  · rcases hyt with hq | hle
    · exact Or.inl ((hs t le_rfl).1 hq)
    · exact Or.inr hle
  · intro hz
    refine hybefore s hst ?_
    rcases hz with hq | hle
    · exact Or.inl ((hs s hst.le).2 hq)
    · exact Or.inr hle

end PrefixFiltration

end LeanInterp.BehaviorDynamics
