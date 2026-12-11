import LeanInterp.Bridges.HomogenizationTilt

/-!
# Normativity as stability of xenoreproduction

Theorem 4 of the behavior-dynamics program. **Xenoreproduction** retrains a model on its own
samples, reweighted by the exponential of a reward (`Bridges/HomogenizationTilt.lean`, Eq. A.8).
One round is the tilt `q ↦ q · exp(t r) / Z`. We iterate it from a starting distribution `q₀`.

Let `m` be the maximum reward and `S = {y | r y = m}` the **argmax set**. The potential
`V(q) = 1 - q(S)` is the mass off the argmax set.

* `xeno r t q₀ n`: the distribution after `n` rounds.
* `xeno_isProbabilityVector`: every round is a probability vector.
* `lyapunov_tilt_le`, `lyapunov_xeno_antitone`: **`V` is a Lyapunov function.** It never
  increases along the iteration (for `t ≥ 0`).
* `lyapunov_xeno_le`: **geometric decay.** If every response off `S` has reward at most
  `m - Δ`, then `V(q_n) (1 - V(q₀)) ≤ exp(-n t Δ) V(q₀)`. The mass off the argmax set decays at
  the rate `exp(-t Δ)` per round, where `Δ` is the reward gap.
* `expect_xeno_vanishes`: a behavior in `[0,1]` that is `0` on `S` has mean at most `V(q_n)`,
  so it vanishes at the rate of `V(q_n)`.
* `abs_expect_xeno_sub_const_le`: a behavior in `[0,1]` that is constant `c` on `S` has mean
  within `V(q_n)` of `c`, so it stays near `c` once `V(q_n)` is small.
* `xeno_argmax_conditional`: inside `S` the iteration changes nothing but a common factor, so
  the conditional distribution on `S` is frozen at its initial value. 
* `xeno_example`: a three-response example where `V` strictly falls.

Hypotheses beyond the statement: `q₀` is a probability vector, `t ≥ 0`, the argmax set is
nonempty, and for the rate, a positive reward gap `Δ` and `q₀(S) > 0`.
-/

namespace LeanInterp.BehaviorDynamics

open Finset Real LeanInterp LeanInterp.Bridges

variable {Y : Type*} [Fintype Y]

/-- **Iterated xenoreproduction**: `q_{n+1}` is the exponential tilt of `q_n` by the reward `r`
at strength `t`. -/
noncomputable def xeno (r : Y → ℝ) (t : ℝ) (q₀ : Y → ℝ) : ℕ → Y → ℝ
  | 0 => q₀
  | n + 1 => tilt (xeno r t q₀ n) r t

/-- The mass a distribution puts on the level set `{y | r y = m}`. This is the argmax set when
a theorem also assumes `∀ y, r y ≤ m`. -/
noncomputable def argmaxMass (r : Y → ℝ) (m : ℝ) (q : Y → ℝ) : ℝ :=
  ∑ y ∈ univ.filter fun y => r y = m, q y

/-- The mass off the argmax set. -/
noncomputable def offMass (r : Y → ℝ) (m : ℝ) (q : Y → ℝ) : ℝ :=
  ∑ y ∈ univ.filter fun y => ¬ r y = m, q y

/-- **The Lyapunov function** `V(q) = 1 - q(S)`: the mass off the argmax set. -/
noncomputable def lyapunov (r : Y → ℝ) (m : ℝ) (q : Y → ℝ) : ℝ := 1 - argmaxMass r m q

/-- Every round of xenoreproduction is a probability vector. -/
theorem xeno_isProbabilityVector (r : Y → ℝ) (t : ℝ) {q₀ : Y → ℝ} (h : IsProbabilityVector q₀)
    (n : ℕ) : IsProbabilityVector (xeno r t q₀ n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact tilt_isProbabilityVector ih r t

/-- For a probability vector, `offMass` equals `V(q) = 1 - q(S)`, the form that the Lyapunov
theorems use. -/
theorem offMass_eq_lyapunov (r : Y → ℝ) (m : ℝ) {q : Y → ℝ} (hq : IsProbabilityVector q) :
    offMass r m q = lyapunov r m q := by
  have := sum_filter_add_sum_filter_not (univ : Finset Y) (fun y => r y = m) q
  unfold offMass lyapunov argmaxMass
  linarith [hq.2]

section OneStep

variable {r : Y → ℝ} {m t : ℝ} {q : Y → ℝ}

/-- One round multiplies the argmax mass by `exp(t m) / Z`, where `Z` is the normalizer. -/
theorem argmaxMass_tilt (r : Y → ℝ) (m t : ℝ) (q : Y → ℝ) :
    argmaxMass r m (tilt q r t) = exp (t * m) * argmaxMass r m q / tiltNorm q r t := by
  unfold argmaxMass
  simp only [tilt_eq]
  rw [← sum_div, mul_sum]
  congr 1
  exact sum_congr rfl fun y hy => by rw [(mem_filter.1 hy).2]; ring

/-- The normalizer is at most `exp(t m)` when `m` bounds the reward and `t ≥ 0`. -/
theorem tiltNorm_le (hq : IsProbabilityVector q) (ht : 0 ≤ t) (hm : ∀ y, r y ≤ m) :
    tiltNorm q r t ≤ exp (t * m) := by
  unfold tiltNorm
  calc ∑ y, q y * exp (t * r y) ≤ ∑ y, q y * exp (t * m) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (exp_le_exp.2 (mul_le_mul_of_nonneg_left (hm y) ht)) (hq.1 y)
    _ = exp (t * m) := by rw [← sum_mul, hq.2, one_mul]

/-- **`V` is a Lyapunov function.** One round of xenoreproduction does not increase the mass off
the argmax set. -/
theorem lyapunov_tilt_le (hq : IsProbabilityVector q) (ht : 0 ≤ t) (hm : ∀ y, r y ≤ m) :
    lyapunov r m (tilt q r t) ≤ lyapunov r m q := by
  unfold lyapunov
  have hZ := tiltNorm_pos hq r t
  have hle := tiltNorm_le hq ht hm
  have hon : 0 ≤ argmaxMass r m q := sum_nonneg fun y _ => hq.1 y
  rw [argmaxMass_tilt, sub_le_sub_iff_left, le_div_iff₀ hZ]
  nlinarith

/-- **`V` is non-increasing along the whole iteration** (Theorem 4, Lyapunov function). -/
theorem lyapunov_xeno_antitone {q₀ : Y → ℝ} (h : IsProbabilityVector q₀) (ht : 0 ≤ t)
    (hm : ∀ y, r y ≤ m) : Antitone fun n => lyapunov r m (xeno r t q₀ n) :=
  antitone_nat_of_succ_le fun n =>
    lyapunov_tilt_le (xeno_isProbabilityVector r t h n) ht hm

/-- **One round shrinks the odds off the argmax set** by the factor `exp(-t Δ)`, when every
response off the argmax set has reward at most `m - Δ`. Written without division:
`off(q') · on(q) ≤ exp(-t Δ) · off(q) · on(q')`. -/
theorem offMass_tilt_mul_le (hq : IsProbabilityVector q) (ht : 0 ≤ t) {Δ : ℝ}
    (hgap : ∀ y, r y = m ∨ r y + Δ ≤ m) :
    offMass r m (tilt q r t) * argmaxMass r m q
      ≤ exp (-(t * Δ)) * offMass r m q * argmaxMass r m (tilt q r t) := by
  have hZ := tiltNorm_pos hq r t
  have hon : 0 ≤ argmaxMass r m q := sum_nonneg fun y _ => hq.1 y
  have hoff : offMass r m (tilt q r t) * tiltNorm q r t
      ≤ exp (t * (m - Δ)) * offMass r m q := by
    unfold offMass
    simp only [tilt_eq]
    rw [← sum_div, div_mul_cancel₀ _ hZ.ne', mul_sum]
    refine sum_le_sum fun y hy => ?_
    have hy' : r y + Δ ≤ m := (hgap y).resolve_left (mem_filter.1 hy).2
    have : exp (t * r y) ≤ exp (t * (m - Δ)) :=
      exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) ht)
    nlinarith [hq.1 y]
  rw [argmaxMass_tilt]
  have e : exp (-(t * Δ)) * exp (t * m) = exp (t * (m - Δ)) := by
    rw [← exp_add]; ring_nf
  have : offMass r m (tilt q r t) * argmaxMass r m q * tiltNorm q r t
      ≤ exp (-(t * Δ)) * offMass r m q * (exp (t * m) * argmaxMass r m q) := by
    calc offMass r m (tilt q r t) * argmaxMass r m q * tiltNorm q r t
        = (offMass r m (tilt q r t) * tiltNorm q r t) * argmaxMass r m q := by ring
      _ ≤ (exp (t * (m - Δ)) * offMass r m q) * argmaxMass r m q :=
          mul_le_mul_of_nonneg_right hoff hon
      _ = exp (-(t * Δ)) * offMass r m q * (exp (t * m) * argmaxMass r m q) := by
          rw [← e]; ring
  rw [← mul_div_assoc, le_div_iff₀ hZ]
  linarith [this]

end OneStep

section Iteration

variable {r : Y → ℝ} {m t Δ : ℝ} {q₀ : Y → ℝ}

/-- The argmax mass stays positive along the iteration if it starts positive. -/
theorem argmaxMass_xeno_pos (h : IsProbabilityVector q₀) (hon : 0 < argmaxMass r m q₀)
    (n : ℕ) : 0 < argmaxMass r m (xeno r t q₀ n) := by
  induction n with
  | zero => exact hon
  | succ n ih =>
    change 0 < argmaxMass r m (tilt (xeno r t q₀ n) r t)
    rw [argmaxMass_tilt]
    exact div_pos (mul_pos (exp_pos _) ih) (tiltNorm_pos (xeno_isProbabilityVector r t h n) r t)

/-- **The odds off the argmax set decay geometrically** (Theorem 4, rate). After `n` rounds,
`off(q_n) · on(q₀) ≤ exp(-n t Δ) · off(q₀) · on(q_n)`. -/
theorem offMass_xeno_mul_le (h : IsProbabilityVector q₀) (ht : 0 ≤ t)
    (hgap : ∀ y, r y = m ∨ r y + Δ ≤ m) (hon : 0 < argmaxMass r m q₀) (n : ℕ) :
    offMass r m (xeno r t q₀ n) * argmaxMass r m q₀
      ≤ exp (-(n * (t * Δ))) * offMass r m q₀ * argmaxMass r m (xeno r t q₀ n) := by
  induction n with
  | zero => simp [xeno]
  | succ n ih =>
    have hq := xeno_isProbabilityVector r t h n
    have step := offMass_tilt_mul_le (r := r) (m := m) hq ht hgap
    have hpos := argmaxMass_xeno_pos (t := t) h hon n
    have hon' : 0 ≤ argmaxMass r m (tilt (xeno r t q₀ n) r t) :=
      sum_nonneg fun y _ => (tilt_isProbabilityVector hq r t).1 y
    have hexp : exp (-(((n + 1 : ℕ) : ℝ) * (t * Δ)))
        = exp (-(n * (t * Δ))) * exp (-(t * Δ)) := by
      rw [← exp_add]; push_cast; ring_nf
    change offMass r m (tilt (xeno r t q₀ n) r t) * argmaxMass r m q₀
      ≤ exp (-(((n + 1 : ℕ) : ℝ) * (t * Δ))) * offMass r m q₀
        * argmaxMass r m (tilt (xeno r t q₀ n) r t)
    rw [hexp]
    set E := exp (-(t * Δ))
    set En := exp (-(n * (t * Δ)))
    refine le_of_mul_le_mul_right ?_ hpos
    have h1 := mul_le_mul_of_nonneg_left ih (mul_nonneg (exp_pos (-(t * Δ))).le hon')
    have h2 := mul_le_mul_of_nonneg_right step hon.le
    nlinarith [h1, h2]

/-- **Geometric decay of the Lyapunov function** (Theorem 4, rate). If every response off the
argmax set has reward at most `m - Δ`, then
`V(q_n) (1 - V(q₀)) ≤ exp(-n t Δ) V(q₀)`. Equivalently
`V(q_n) ≤ exp(-n t Δ) V(q₀) / (1 - V(q₀))`. The form without division avoids assuming
`V(q₀) < 1`. The bound is informative only for `Δ > 0`. -/
theorem lyapunov_xeno_le (h : IsProbabilityVector q₀) (ht : 0 ≤ t)
    (hgap : ∀ y, r y = m ∨ r y + Δ ≤ m) (hon : 0 < argmaxMass r m q₀) (n : ℕ) :
    lyapunov r m (xeno r t q₀ n) * (1 - lyapunov r m q₀)
      ≤ exp (-(n * (t * Δ))) * lyapunov r m q₀ := by
  have key := offMass_xeno_mul_le h ht hgap hon n
  have hq := xeno_isProbabilityVector r t h n
  rw [offMass_eq_lyapunov r m hq, offMass_eq_lyapunov r m h] at key
  have hle : argmaxMass r m (xeno r t q₀ n) ≤ 1 := by
    have : lyapunov r m (xeno r t q₀ n) ≥ 0 := by
      rw [← offMass_eq_lyapunov r m hq]; exact sum_nonneg fun y _ => hq.1 y
    unfold lyapunov at this; linarith
  have hV0 : 0 ≤ lyapunov r m q₀ := by
    rw [← offMass_eq_lyapunov r m h]; exact sum_nonneg fun y _ => h.1 y
  have hE := exp_pos (-(n * (t * Δ)))
  have e1 : 1 - lyapunov r m q₀ = argmaxMass r m q₀ := by unfold lyapunov; ring
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left hle (mul_nonneg hE.le hV0)]

/-- **A behavior that is `0` on the argmax set vanishes** (Theorem 4, non-normative behaviors).
For `b` with values in `[0, 1]` and `b = 0` on `S`, the mean of `b` under `q_n` is at most
`V(q_n)`. By `lyapunov_xeno_le` this decays geometrically. -/
theorem expect_xeno_vanishes (h : IsProbabilityVector q₀) {b : Y → ℝ} (hb1 : ∀ y, b y ≤ 1)
    (hS : ∀ y, r y = m → b y = 0) (n : ℕ) :
    ∑ y, xeno r t q₀ n y * b y ≤ lyapunov r m (xeno r t q₀ n) := by
  have hq := xeno_isProbabilityVector r t h n
  rw [← offMass_eq_lyapunov r m hq, offMass, ← sum_filter_add_sum_filter_not univ
    (fun y => r y = m) (fun y => xeno r t q₀ n y * b y)]
  have hzero : ∑ y ∈ univ.filter (fun y => r y = m), xeno r t q₀ n y * b y = 0 :=
    sum_eq_zero fun y hy => by rw [hS y (mem_filter.1 hy).2, mul_zero]
  rw [hzero, zero_add]
  exact sum_le_sum fun y _ => mul_le_of_le_one_right (hq.1 y) (hb1 y)

/-- **A behavior that is constant on the argmax set survives** (Theorem 4). For `b` with values
in `[0, 1]` and `b = c` on `S`, the mean of `b` under `q_n` is within `V(q_n)` of `c`. -/
theorem abs_expect_xeno_sub_const_le (h : IsProbabilityVector q₀) {b : Y → ℝ}
    (hb1 : ∀ y, b y ≤ 1) (hb0 : ∀ y, 0 ≤ b y) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hS : ∀ y, r y = m → b y = c) (n : ℕ) :
    |∑ y, xeno r t q₀ n y * b y - c| ≤ lyapunov r m (xeno r t q₀ n) := by
  have hq := xeno_isProbabilityVector r t h n
  set q := xeno r t q₀ n
  have hbc : ∀ y, |b y - c| ≤ 1 := fun y => abs_le.2 ⟨by linarith [hb0 y], by linarith [hb1 y]⟩
  have hc : ∑ y, q y * c = c := by rw [← sum_mul, hq.2, one_mul]
  have hsum : ∑ y, q y * b y - c = ∑ y, q y * (b y - c) := by
    conv_lhs => rw [← hc]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [hsum, ← offMass_eq_lyapunov r m hq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [offMass, ← sum_filter_add_sum_filter_not univ (fun y => r y = m)
    (fun y => |q y * (b y - c)|)]
  have hzero : ∑ y ∈ univ.filter (fun y => r y = m), |q y * (b y - c)| = 0 :=
    sum_eq_zero fun y hy => by rw [hS y (mem_filter.1 hy).2, sub_self, mul_zero, abs_zero]
  rw [hzero, zero_add]
  refine sum_le_sum fun y _ => ?_
  rw [abs_mul, abs_of_nonneg (hq.1 y)]
  exact mul_le_of_le_one_right (hq.1 y) (hbc y)

/-- **Inside the argmax set nothing changes but a common factor.** For `y` with `r y = m`, the
mass `q_n(y)` is a fixed multiple `c_n` of the initial mass `q₀(y)`. It follows, though
we do not state it, that `q_n` restricted to `S` and renormalized is `q₀` restricted to `S` and
renormalized. -/
theorem xeno_argmax_conditional (h : IsProbabilityVector q₀) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ y, r y = m → xeno r t q₀ n y = c * q₀ y := by
  induction n with
  | zero => exact ⟨1, one_pos, fun y _ => by simp [xeno]⟩
  | succ n ih =>
    obtain ⟨c, hc, hy⟩ := ih
    have hZ := tiltNorm_pos (xeno_isProbabilityVector r t h n) r t
    refine ⟨c * (exp (t * m) / tiltNorm (xeno r t q₀ n) r t), ?_, fun y hym => ?_⟩
    · exact mul_pos hc (div_pos (exp_pos _) hZ)
    · change tilt (xeno r t q₀ n) r t y = _
      rw [tilt_eq, hy y hym, hym]
      ring

end Iteration

/-! ### A non-degenerate example -/

/-- **Hypotheses met, and `V` strictly falls.** Three responses with rewards `(1, 1, 0)`, so the
argmax set has two elements and the gap is `Δ = 1`. Start from the uniform distribution and tilt
once with `t = 1`. Then `V(q₀) = 1/3`, the hypotheses of the decay theorem hold, and
`V(q₁) < V(q₀)`. -/
theorem xeno_example :
    ∃ (r q₀ : Fin 3 → ℝ) (m Δ : ℝ), IsProbabilityVector q₀ ∧ (∀ y, r y = m ∨ r y + Δ ≤ m) ∧
      0 < Δ ∧ 0 < argmaxMass r m q₀ ∧ lyapunov r m q₀ = 1 / 3 ∧
      lyapunov r m (xeno r 1 q₀ 1) < lyapunov r m q₀ := by
  let r : Fin 3 → ℝ := ![1, 1, 0]
  let q₀ : Fin 3 → ℝ := fun _ => 1 / 3
  have hq : IsProbabilityVector q₀ := ⟨fun _ => by norm_num, by simp [q₀]⟩
  have hon : argmaxMass r 1 q₀ = 2 / 3 := by
    rw [argmaxMass, Finset.sum_filter]
    simp [r, q₀, Fin.sum_univ_succ]
    norm_num
  have hZ : tiltNorm q₀ r 1 = (2 * Real.exp 1 + 1) / 3 := by
    simp [tiltNorm, r, q₀, Fin.sum_univ_succ]
    ring
  refine ⟨r, q₀, 1, 1, hq, fun y => by fin_cases y <;> simp [r], one_pos, by rw [hon]; norm_num,
    by simp only [lyapunov, hon]; norm_num, ?_⟩
  have hnext : argmaxMass r 1 (xeno r 1 q₀ 1) = 2 * Real.exp 1 / (2 * Real.exp 1 + 1) := by
    change argmaxMass r 1 (tilt q₀ r 1) = _
    rw [argmaxMass_tilt, hon, hZ]
    have : 0 < 2 * Real.exp 1 + 1 := by positivity
    field_simp
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  simp only [lyapunov, hon, hnext]
  have : 0 < 2 * Real.exp 1 + 1 := by positivity
  rw [sub_lt_sub_iff_left, div_lt_div_iff₀ (by norm_num) this]
  nlinarith

end LeanInterp.BehaviorDynamics
