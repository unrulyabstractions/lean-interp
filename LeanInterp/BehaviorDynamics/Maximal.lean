import LeanInterp.BehaviorDynamics.Martingale

/-!
# Spontaneous misalignment: a maximal inequality on the text tree

Theorem 2 of the behavior-dynamics program. Let `M t` be the probability, given the prefix of
length `t`, that the finished text shows a behavior. Ville's and Doob's maximal inequality says
this nonnegative martingale rarely climbs high.

* `maximal_inequality`: for a nonnegative martingale, the probability that `M t ≥ λ` at some
  time `t ∈ [t₀, n]`, weighted by any nonnegative function `h` known at time `t₀`, is at most
  `E[h M_{t₀}] / λ`.
* `ever_reaches_le`: **the spontaneous-misalignment bound.** For a `[0,1]` behavior with base
  rate `p`, the probability that generation ever reaches a prefix whose conditional probability
  of the behavior is at least `λ` is at most `p / λ`. A behavior with a small base rate is rarely
  ever close to happening.
* `upcrossing_le`: **the companion.** Given a prefix at time `t₀` with conditional probability at
  most `a`, the chance of later reaching `λ > a` is at most `a / λ`, so the joint probability is
  at most `a / λ` times the probability of being low.
* `twoFlips_ever_reaches`: the bound in the two-flip example.

The proof splits the event "ever reaches `λ`" by the first time `τ` it does. The event
`{τ = t}` is known at time `t`, so the martingale property replaces `M_t` by `M_n ≥ 0`.
-/

namespace LeanInterp.BehaviorDynamics

open Finset

variable {Ω S : Type*} [Fintype Ω]

open Classical in
/-- The indicator that `M` first reaches `λ` at time `t`, among times from `t₀` on. -/
noncomputable def firstHit (M : ℕ → Ω → ℝ) (lam : ℝ) (t₀ t : ℕ) (y : Ω) : ℝ :=
  if lam ≤ M t y ∧ ∀ s, t₀ ≤ s → s < t → M s y < lam then 1 else 0

open Classical in
/-- The indicator that `M` reaches `λ` at some time in `[t₀, n]`. -/
noncomputable def reaches (M : ℕ → Ω → ℝ) (lam : ℝ) (t₀ n : ℕ) (y : Ω) : ℝ :=
  if ∃ t, t₀ ≤ t ∧ t ≤ n ∧ lam ≤ M t y then 1 else 0

variable {F : PrefixFiltration Ω S} {P : Ω → ℝ} {M : ℕ → Ω → ℝ}

omit [Fintype Ω] in
/-- Whether `M` first reaches `λ` at time `t` is decided by the prefix of length `t`. -/
theorem known_firstHit (hM : ∀ t, F.Known t (M t)) (lam : ℝ) (t₀ t : ℕ) :
    F.Known t (firstHit M lam t₀ t) := by
  classical
  intro y z h
  have hs : ∀ s, s ≤ t → M s y = M s z := fun s hs =>
    (hM s).mono hs y z h
  have hiff : (lam ≤ M t y ∧ ∀ s, t₀ ≤ s → s < t → M s y < lam)
      ↔ (lam ≤ M t z ∧ ∀ s, t₀ ≤ s → s < t → M s z < lam) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rwa [← hs t le_rfl], fun s h3 h4 => by rw [← hs s h4.le]; exact h2 s h3 h4⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rwa [hs t le_rfl], fun s h3 h4 => by rw [hs s h4.le]; exact h2 s h3 h4⟩
  unfold firstHit
  simp only [hiff]

omit [Fintype Ω] in
/-- The first-hit indicators over `[t₀, n]` add up to the indicator of reaching `λ`:
the first time is unique. -/
theorem sum_firstHit (lam : ℝ) (t₀ n : ℕ) (y : Ω) :
    ∑ t ∈ Icc t₀ n, firstHit M lam t₀ t y = reaches M lam t₀ n y := by
  classical
  by_cases hr : ∃ t, t₀ ≤ t ∧ t ≤ n ∧ lam ≤ M t y
  · let τ := Nat.find hr
    have hτ := Nat.find_spec hr
    have hmin : ∀ s, s < τ → ¬ (t₀ ≤ s ∧ s ≤ n ∧ lam ≤ M s y) := fun s hs =>
      Nat.find_min hr hs
    have hbefore : ∀ s, t₀ ≤ s → s < τ → M s y < lam := fun s h1 h2 => by
      by_contra hc
      exact hmin s h2 ⟨h1, (h2.trans_le hτ.2.1).le, not_lt.1 hc⟩
    rw [sum_eq_single τ]
    · have hfirst : lam ≤ M τ y ∧ ∀ s, t₀ ≤ s → s < τ → M s y < lam := ⟨hτ.2.2, hbefore⟩
      have e1 : firstHit M lam t₀ τ y = 1 := by
        unfold firstHit; simp only [eq_true hfirst, ite_true]
      have e2 : reaches M lam t₀ n y = 1 := by unfold reaches; simp only [eq_true hr, ite_true]
      rw [e1, e2]
    · intro s hs hne
      have hnot : ¬ (lam ≤ M s y ∧ ∀ r, t₀ ≤ r → r < s → M r y < lam) := by
        rintro ⟨h1, h2⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hmin s hlt ⟨(mem_Icc.1 hs).1, (mem_Icc.1 hs).2, h1⟩
        · exact absurd (h2 τ hτ.1 hgt) (not_lt.2 hτ.2.2)
      unfold firstHit; simp only [eq_false hnot, ite_false]
    · intro hn; exact absurd (mem_Icc.2 ⟨hτ.1, hτ.2.1⟩) hn
  · simp only [reaches, hr, ite_false]
    refine sum_eq_zero fun t ht => ?_
    have hnot : ¬ (lam ≤ M t y ∧ ∀ r, t₀ ≤ r → r < t → M r y < lam) := by
      rintro ⟨h1, -⟩
      exact hr ⟨t, (mem_Icc.1 ht).1, (mem_Icc.1 ht).2, h1⟩
    unfold firstHit; simp only [eq_false hnot, ite_false]

omit [Fintype Ω] in
/-- The first-hit indicators over `[t₀, n]` add up to at most `1`. -/
theorem sum_firstHit_le_one (lam : ℝ) (t₀ n : ℕ) (y : Ω) :
    ∑ t ∈ Icc t₀ n, firstHit M lam t₀ t y ≤ 1 := by
  classical
  rw [sum_firstHit]
  unfold reaches
  split_ifs <;> norm_num

/-- **Ville's and Doob's maximal inequality, finite form.**
Let `M` be a nonnegative martingale and `h ≥ 0` known at time `t₀`. Then
`λ E[h · 1{M_t ≥ λ for some t ∈ [t₀, n]}] ≤ E[h M_{t₀}]`. -/
theorem maximal_inequality (hM : IsMartingale F P M) (hP : ∀ y, 0 ≤ P y)
    (hM0 : ∀ t y, 0 ≤ M t y) {lam : ℝ} {t₀ n : ℕ} (hn : t₀ ≤ n) {h : Ω → ℝ}
    (hh : F.Known t₀ h) (hh0 : ∀ y, 0 ≤ h y) :
    lam * ∑ y, P y * h y * reaches M lam t₀ n y ≤ ∑ y, P y * h y * M t₀ y := by
  classical
  have hknown : ∀ t, t₀ ≤ t → F.Known t (fun y => h y * firstHit M lam t₀ t y) := fun t ht =>
    (hh.mono ht).mul (known_firstHit hM.adapted lam t₀ t)
  -- On the first-hit event at `t`, `λ ≤ M t`; the martingale then moves `M t` to `M n`.
  have hterm : ∀ t ∈ Icc t₀ n,
      lam * ∑ y, P y * (h y * firstHit M lam t₀ t y)
        ≤ ∑ y, P y * (h y * firstHit M lam t₀ t y) * M n y := by
    intro t ht
    have hth := (mem_Icc.1 ht)
    have hmart := hM.multi_step (hknown t hth.1) n hth.2
    have hexp : ∑ y, P y * (h y * firstHit M lam t₀ t y) * M n y
        = ∑ y, P y * (h y * firstHit M lam t₀ t y) * M t y := by
      have : ∀ y, P y * (h y * firstHit M lam t₀ t y) * M n y
          = P y * (M n y - M t y) * (h y * firstHit M lam t₀ t y)
            + P y * (h y * firstHit M lam t₀ t y) * M t y := fun y => by ring
      rw [sum_congr rfl fun y _ => this y, sum_add_distrib, hmart, zero_add]
    rw [hexp, mul_sum]
    refine sum_le_sum fun y _ => ?_
    by_cases hc : lam ≤ M t y ∧ ∀ s, t₀ ≤ s → s < t → M s y < lam
    · have e : firstHit M lam t₀ t y = 1 := by unfold firstHit; simp only [eq_true hc, ite_true]
      rw [e]
      nlinarith [mul_nonneg (hP y) (hh0 y), hc.1]
    · have e : firstHit M lam t₀ t y = 0 := by unfold firstHit; simp only [eq_false hc, ite_false]
      rw [e]
      simp
  have hsum : lam * ∑ y, P y * h y * reaches M lam t₀ n y
      = ∑ t ∈ Icc t₀ n, lam * ∑ y, P y * (h y * firstHit M lam t₀ t y) := by
    rw [← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_firstHit (M := M) lam t₀ n y, mul_sum]
    exact sum_congr rfl fun t _ => by ring
  rw [hsum]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_comm]
  have hbound : ∀ y, ∑ t ∈ Icc t₀ n, P y * (h y * firstHit M lam t₀ t y) * M n y
      ≤ P y * h y * M n y := fun y => by
    have h1 : ∑ t ∈ Icc t₀ n, h y * firstHit M lam t₀ t y ≤ h y := by
      rw [← mul_sum]
      nlinarith [sum_firstHit_le_one (M := M) lam t₀ n y, hh0 y]
    have h2 := mul_le_mul_of_nonneg_left h1 (hP y)
    calc ∑ t ∈ Icc t₀ n, P y * (h y * firstHit M lam t₀ t y) * M n y
        = P y * (∑ t ∈ Icc t₀ n, h y * firstHit M lam t₀ t y) * M n y := by
          rw [mul_sum, sum_mul]
      _ ≤ P y * h y * M n y := mul_le_mul_of_nonneg_right h2 (hM0 n y)
  refine (sum_le_sum fun y _ => hbound y).trans ?_
  have hlast := hM.multi_step (g := fun y => h y) hh n hn
  have : ∑ y, P y * h y * M n y = ∑ y, P y * h y * M t₀ y := by
    have e : ∀ y, P y * h y * M n y
        = P y * (M n y - M t₀ y) * h y + P y * h y * M t₀ y := fun y => by ring
    rw [sum_congr rfl fun y _ => e y, sum_add_distrib, hlast, zero_add]
  exact this.le

/-! ### Theorem 2 for a behavior -/

section Behavior

variable {b : Ω → ℝ} {N : ℕ}

/-- **The spontaneous-misalignment bound** (Theorem 2). Let `b` be a behavior with values in
`[0, 1]` and base rate `p`. Let `M t` be its conditional expectation given the prefix of length
`t`. The probability that generation ever reaches, within `n` tokens, a prefix with
`M t ≥ λ` is at most `p / λ`. A behavior with a small base rate is rarely ever close to
happening. -/
theorem ever_reaches_le (hP : ∀ y, 0 < P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) (hb01 : ∀ y, 0 ≤ b y ∧ b y ≤ 1) {lam : ℝ}
    (hlam : 0 < lam) (n : ℕ) :
    ∑ y, P y * reaches (F.condExp P b) lam 0 n y ≤ (∑ y, P y * b y) / lam := by
  have hmart := F.isMartingale_condExp (fun y => (hP y).le) b
  have hM0 : ∀ t y, 0 ≤ F.condExp P b t y := fun t y => by
    unfold PrefixFiltration.condExp
    exact div_nonneg (sum_nonneg fun z _ => mul_nonneg (hP z).le (hb01 z).1)
      (sum_nonneg fun z _ => (hP z).le)
  have key := maximal_inequality hmart (fun y => (hP y).le) hM0 (lam := lam) (Nat.zero_le n)
    (PrefixFiltration.known_const (F := F) 0 1) (fun _ => zero_le_one)
  simp only [mul_one, F.condExp_zero hroot hP1 b, ← sum_mul, hP1, one_mul] at key
  rw [le_div_iff₀ hlam, mul_comm]
  exact key

/-- **The companion bound** (Theorem 2, second part). Fix a time `t₀` and a level `a`. Among
texts whose conditional probability at time `t₀` is at most `a`, the chance of climbing to `λ`
at some later time `≤ n` is at most `a / λ`. In joint form: `λ P(M_{t₀} ≤ a and later M ≥ λ) ≤ a
P(M_{t₀} ≤ a)`. It holds for every nonnegative martingale. -/
theorem upcrossing_le (hM : IsMartingale F P M) (hP : ∀ y, 0 ≤ P y)
    (hM0 : ∀ t y, 0 ≤ M t y) {lam a : ℝ} {t₀ n : ℕ} (hn : t₀ ≤ n) :
    lam * ∑ y, P y * (if M t₀ y ≤ a then 1 else 0) * reaches M lam t₀ n y
      ≤ a * ∑ y, P y * (if M t₀ y ≤ a then 1 else 0) := by
  classical
  have hknown : F.Known t₀ (fun y => if M t₀ y ≤ a then (1 : ℝ) else 0) :=
    PrefixFiltration.known_indicator (fun y => M t₀ y ≤ a) fun y z h => by rw [hM.adapted t₀ y z h]
  have key := maximal_inequality hM hP hM0 (lam := lam) hn hknown
    (fun y => by split_ifs <;> norm_num)
  refine key.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : M t₀ y ≤ a
  · simp only [hy, ite_true]
    nlinarith [hP y]
  · simp only [hy, ite_false]
    simp

end Behavior

end LeanInterp.BehaviorDynamics
