import LeanInterp.BehaviorDynamics.Xeno

/-!
# Xenoreproduction with tied maximizers

Xenoreproduction retrains a model on its own samples, reweighted by a reward `r`. One round is
the tilt `tilt q r t y = q y · exp(t r y) / Z`, where `Z` makes the masses sum to `1`. Round `n`
gives `q_n`, starting from `q₀`. Let `m` be the maximum reward, `S = {y | r y = m}` the argmax
set, and `V(q) = 1 - q(S)` the mass off `S`. Theorem 4 of the behavior-dynamics program
(`Xeno.lean`) says that `V` never grows along the rounds. `V` is a **Lyapunov function**: a
quantity that never increases along the iteration and is zero exactly at equilibrium.

When several responses tie for the maximum reward, the equilibria form a set `E_S`: the
distributions that put no mass outside `S`. This file proves the facts about `E_S` that need only
plain vectors `Y → ℝ`. The metric statements on the simplex are in
`Bridges/BehaviorDynamicsTies.lean`.

* `tilt_tilt`, `xeno_eq_tilt`: tilting twice at strengths `s` and `t` is one tilt at `s + t`, so
  `n` rounds at strength `t` are one tilt at strength `n t`.
* `SupportedOnArgmax`: the set `E_S`. `tilt_supportedOnArgmax` says the tilt maps it into itself,
  and `tilt_eq_self_of_supportedOnArgmax` says every point of it is a fixed point.
* `lyapunov_eq_zero_iff`: `V(q) = 1 - q(S)` vanishes exactly on `E_S`.
* `l1_tilt_le`, `l1_xeno_le`: the `ℓ¹` distance from `q_n` to every point of `E_S` never grows.
* `two_lyapunov_le_l1`, `l1_witness_eq`: every point of `E_S` is at `ℓ¹` distance at least
  `2 V(q)` from `q`, and one point attains it. The bridge file turns this into the distance to
  the set.
* `exists_reward_gap`, `tendsto_lyapunov_xeno_iff`: for `t > 0`, `V(q_n) → 0` exactly when
  `q₀(S) > 0`.
-/

namespace LeanInterp.BehaviorDynamics

open Finset Real Filter Topology LeanInterp LeanInterp.Bridges

variable {Y : Type*} [Fintype Y]

/-! ### Iterated tilting is one tilt -/

/-- **Two tilts make one.** Tilting `P` at strength `s` and then at strength `t` gives the tilt
of `P` at strength `s + t`: the weights `exp(s r)` and `exp(t r)` multiply. -/
theorem tilt_tilt {P : Y → ℝ} (hP : IsProbabilityVector P) (r : Y → ℝ) (s t : ℝ) :
    tilt (tilt P r s) r t = tilt P r (s + t) := by
  have hZ := (tiltNorm_pos hP r s).ne'
  have hexp : ∀ y, exp ((s + t) * r y) = exp (s * r y) * exp (t * r y) := fun y => by
    rw [add_mul, exp_add]
  have hnorm : tiltNorm (tilt P r s) r t = tiltNorm P r (s + t) / tiltNorm P r s :=
    calc tiltNorm (tilt P r s) r t = ∑ y, tilt P r s y * exp (t * r y) := rfl
      _ = ∑ y, P y * exp ((s + t) * r y) / tiltNorm P r s :=
          sum_congr rfl fun y _ => by rw [tilt_eq, hexp]; ring
      _ = tiltNorm P r (s + t) / tiltNorm P r s := by rw [← sum_div]; rfl
  funext y
  rw [tilt_eq, hnorm, tilt_eq, tilt_eq, hexp]
  field_simp

/-- **`n` rounds at strength `t` are one tilt at strength `n t`.** -/
theorem xeno_eq_tilt {r : Y → ℝ} {t : ℝ} {q₀ : Y → ℝ} (h : IsProbabilityVector q₀) (n : ℕ) :
    xeno r t q₀ n = tilt q₀ r (n * t) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, tilt_zero q₀ r h]; rfl
  | succ n ih =>
    change tilt (xeno r t q₀ n) r t = _
    rw [ih, tilt_tilt h]
    push_cast
    ring_nf

/-! ### The set of distributions on the argmax set -/

/-- **The set `E_S`.** A vector is supported on the level set `S = {y | r y = m}` when it gives
no mass outside `S`. The level set is the argmax set when the theorem also assumes
`∀ y, r y ≤ m`. A probability vector with this property is a point of `E_S`. -/
def SupportedOnArgmax (r : Y → ℝ) (m : ℝ) (q : Y → ℝ) : Prop := ∀ y, r y ≠ m → q y = 0

/-- **`E_S` is invariant.** The tilt of a vector supported on `S` is supported on `S`, for every
strength `t`. -/
theorem tilt_supportedOnArgmax {r : Y → ℝ} {m : ℝ} {q : Y → ℝ} (hq : SupportedOnArgmax r m q)
    (t : ℝ) : SupportedOnArgmax r m (tilt q r t) :=
  fun y hy => tilt_eq_zero_of_eq_zero (hq y hy)

/-- **Every point of `E_S` is a fixed point of the tilt.** On `S` every weight is `exp(t m)`, so
the tilt multiplies all the mass by one common factor and renormalizes it away. -/
theorem tilt_eq_self_of_supportedOnArgmax {r : Y → ℝ} {m : ℝ} {q : Y → ℝ}
    (hp : IsProbabilityVector q) (hq : SupportedOnArgmax r m q) (t : ℝ) : tilt q r t = q := by
  have hw : ∀ y, q y * exp (t * r y) = q y * exp (t * m) := fun y => by
    by_cases h : r y = m
    · rw [h]
    · rw [hq y h, zero_mul, zero_mul]
  have hZ : tiltNorm q r t = exp (t * m) := by
    rw [tiltNorm, sum_congr rfl fun y _ => hw y, ← sum_mul, hp.2, one_mul]
  funext y
  rw [tilt_eq, hw, hZ, mul_div_cancel_right₀ _ (exp_pos _).ne']

/-- **`V` vanishes exactly on `E_S`.** For a probability vector `q`, the mass off the argmax set
is `0` exactly when `q` is supported on `S`. -/
theorem lyapunov_eq_zero_iff {r : Y → ℝ} {m : ℝ} {q : Y → ℝ} (hq : IsProbabilityVector q) :
    lyapunov r m q = 0 ↔ SupportedOnArgmax r m q := by
  rw [← offMass_eq_lyapunov r m hq, offMass,
    sum_eq_zero_iff_of_nonneg fun y _ => hq.1 y]
  simp only [mem_filter, mem_univ, true_and]
  rfl

/-- `V` is nonnegative on probability vectors. -/
theorem lyapunov_nonneg (r : Y → ℝ) (m : ℝ) {q : Y → ℝ} (hq : IsProbabilityVector q) :
    0 ≤ lyapunov r m q := by
  rw [← offMass_eq_lyapunov r m hq]
  exact sum_nonneg fun y _ => hq.1 y

/-! ### The distance to `E_S` -/

/-- The `ℓ¹` distance `∑ |q y - p y|` between two vectors. -/
noncomputable def l1 (q p : Y → ℝ) : ℝ := ∑ y, |q y - p y|

/-- **The `ℓ¹` distance splits at `S`.** For `p` supported on `S`, the distance from a
probability vector `q` is the distance on `S` plus `V(q)`, the mass of `q` off `S`. -/
theorem l1_eq_on_add_lyapunov (r : Y → ℝ) (m : ℝ) {q p : Y → ℝ} (hq : IsProbabilityVector q)
    (hp : SupportedOnArgmax r m p) :
    l1 q p = ∑ y ∈ univ.filter (fun y => r y = m), |q y - p y| + lyapunov r m q := by
  rw [l1, ← sum_filter_add_sum_filter_not univ (fun y => r y = m), ← offMass_eq_lyapunov r m hq,
    offMass]
  congr 1
  refine sum_congr rfl fun y hy => ?_
  rw [hp y (mem_filter.1 hy).2, sub_zero, abs_of_nonneg (hq.1 y)]

/-- **The distance to each point of `E_S` never grows in one round** (`t ≥ 0`, `m` the maximum
reward). On `S` the tilt multiplies `q` by the factor `k = exp(t m) / Z ≥ 1`. The extra mass
`(k - 1) q(S)` it moves onto `S` equals the mass `V(q) - V(q')` it takes off `S`. By the triangle
inequality the distance on `S` grows by at most the first, and the distance off `S` falls by
exactly the second. -/
theorem l1_tilt_le {r : Y → ℝ} {m t : ℝ} {q p : Y → ℝ} (hq : IsProbabilityVector q)
    (ht : 0 ≤ t) (hm : ∀ y, r y ≤ m) (hp : SupportedOnArgmax r m p) :
    l1 (tilt q r t) p ≤ l1 q p := by
  set S := univ.filter (fun y => r y = m)
  set k := exp (t * m) / tiltNorm q r t
  have hq' := tilt_isProbabilityVector hq r t
  have hk : 1 ≤ k := by
    rw [le_div_iff₀ (tiltNorm_pos hq r t), one_mul]
    exact tiltNorm_le hq ht hm
  have hon : ∀ y ∈ S, tilt q r t y = k * q y := fun y hy => by
    rw [tilt_eq, (mem_filter.1 hy).2]; ring
  have hmass : argmaxMass r m (tilt q r t) = k * argmaxMass r m q := by
    rw [argmaxMass_tilt]; ring
  have abs_tilt_sub_le_on_S :
      ∀ y ∈ S, |tilt q r t y - p y| ≤ (k - 1) * q y + |q y - p y| := fun y hy => by
    have e : tilt q r t y - p y = (k - 1) * q y + (q y - p y) := by rw [hon y hy]; ring
    rw [e]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_of_nonneg (mul_nonneg (by linarith) (hq.1 y))]
  have gain_on_S_eq_lyapunov_drop :
      ∑ y ∈ S, (k - 1) * q y = lyapunov r m q - lyapunov r m (tilt q r t) := by
    rw [← mul_sum]
    simp only [lyapunov]
    rw [hmass]
    unfold argmaxMass
    ring
  rw [l1_eq_on_add_lyapunov r m hq' hp, l1_eq_on_add_lyapunov r m hq hp]
  have := sum_le_sum abs_tilt_sub_le_on_S
  rw [sum_add_distrib, gain_on_S_eq_lyapunov_drop] at this
  linarith

/-- **The distance to each point of `E_S` never grows along the iteration.** For `t ≥ 0`,
`l1 q_n p ≤ l1 q₀ p` for every `p` supported on the argmax set. -/
theorem l1_xeno_le {r : Y → ℝ} {m t : ℝ} {q₀ p : Y → ℝ} (h : IsProbabilityVector q₀)
    (ht : 0 ≤ t) (hm : ∀ y, r y ≤ m) (hp : SupportedOnArgmax r m p) (n : ℕ) :
    l1 (xeno r t q₀ n) p ≤ l1 q₀ p := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (l1_tilt_le (xeno_isProbabilityVector r t h n) ht hm hp).trans ih

/-- **Every point of `E_S` is at distance at least `2 V(q)` from `q`.** The mass `V(q)` off `S`
must be removed, and the same mass must be added on `S`. -/
theorem two_lyapunov_le_l1 (r : Y → ℝ) (m : ℝ) {q p : Y → ℝ} (hq : IsProbabilityVector q)
    (hp : IsProbabilityVector p) (hpS : SupportedOnArgmax r m p) :
    2 * lyapunov r m q ≤ l1 q p := by
  set S := univ.filter (fun y => r y = m)
  have hpmass : ∑ y ∈ S, p y = 1 := by
    rw [← hp.2, ← sum_filter_add_sum_filter_not univ (fun y => r y = m) p]
    have : ∑ y ∈ univ.filter (fun y => ¬ r y = m), p y = 0 :=
      sum_eq_zero fun y hy => hpS y (mem_filter.1 hy).2
    rw [this, add_zero]
  have hon : lyapunov r m q = ∑ y ∈ S, (p y - q y) := by
    rw [sum_sub_distrib, hpmass]; rfl
  have habs : lyapunov r m q ≤ ∑ y ∈ S, |q y - p y| := by
    rw [hon]
    exact (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans
      (le_of_eq (sum_congr rfl fun y _ => abs_sub_comm _ _)))
  rw [l1_eq_on_add_lyapunov r m hq hpS]
  linarith

/-- **A nearest point of `E_S`.** Keep `q` on `S` and move the mass `V(q)` off `S` to the
response `a`. The result lies on `E_S` when `r a = m`. Other choices of `a` give other nearest
points. -/
noncomputable def argmaxProjection [DecidableEq Y] (r : Y → ℝ) (m : ℝ) (a : Y) (q : Y → ℝ) :
    Y → ℝ :=
  fun y => (if r y = m then q y else 0) + if y = a then lyapunov r m q else 0

section Projection

variable [DecidableEq Y] {r : Y → ℝ} {m : ℝ} {a : Y} {q : Y → ℝ}

/-- The point `argmaxProjection r m a q` lies on `E_S` when `a ∈ S`. -/
theorem argmaxProjection_supported (ha : r a = m) (q : Y → ℝ) :
    SupportedOnArgmax r m (argmaxProjection r m a q) := fun y hy => by
  have hya : y ≠ a := fun e => hy (e ▸ ha)
  simp only [argmaxProjection, hy, hya, ite_false, add_zero]

/-- The point `argmaxProjection r m a q` is a probability vector. -/
theorem argmaxProjection_isProbabilityVector (hq : IsProbabilityVector q) :
    IsProbabilityVector (argmaxProjection r m a q) := by
  have hV := lyapunov_nonneg r m hq
  refine ⟨fun y => add_nonneg (by split_ifs <;> simp [hq.1 y]) (by split_ifs <;> simp [hV]), ?_⟩
  simp only [argmaxProjection, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [← sum_filter]
  simp only [lyapunov, argmaxMass]
  ring

/-- **The point `argmaxProjection r m a q` is at distance exactly `2 V(q)` from `q`.** -/
theorem l1_witness_eq (ha : r a = m) (hq : IsProbabilityVector q) :
    l1 q (argmaxProjection r m a q) = 2 * lyapunov r m q := by
  rw [l1_eq_on_add_lyapunov r m hq (argmaxProjection_supported ha q)]
  have hS : ∀ y ∈ univ.filter (fun y => r y = m),
      |q y - argmaxProjection r m a q y| = if y = a then lyapunov r m q else 0 := fun y hy => by
    simp only [argmaxProjection, (mem_filter.1 hy).2, ite_true, sub_add_cancel_left, abs_neg]
    split_ifs
    · exact abs_of_nonneg (lyapunov_nonneg r m hq)
    · exact abs_zero
  rw [sum_congr rfl hS, sum_ite_eq']
  simp only [mem_filter, mem_univ, true_and, ha, ite_true]
  ring

end Projection

/-! ### Attraction to `E_S` -/

omit [Fintype Y] in
/-- **A positive reward gap.** On a finite set, every reward below the maximum `m` lies below it
by at least some fixed `Δ > 0`. -/
theorem exists_reward_gap [Finite Y] {r : Y → ℝ} {m : ℝ} (hm : ∀ y, r y ≤ m) :
    ∃ Δ > 0, ∀ y, r y = m ∨ r y + Δ ≤ m := by
  have := Fintype.ofFinite Y
  set s := univ.filter (fun y => r y ≠ m)
  rcases s.eq_empty_or_nonempty with hs | hs
  · refine ⟨1, one_pos, fun y => Or.inl ?_⟩
    by_contra hy
    have : y ∈ s := mem_filter.2 ⟨mem_univ y, hy⟩
    rw [hs] at this
    exact absurd this (Finset.notMem_empty y)
  · obtain ⟨y₀, hy₀, hmin⟩ := s.exists_min_image (fun y => m - r y) hs
    have hlt : r y₀ < m := lt_of_le_of_ne (hm y₀) (mem_filter.1 hy₀).2
    refine ⟨m - r y₀, by linarith, fun y => ?_⟩
    by_cases hy : r y = m
    · exact Or.inl hy
    · have := hmin y (mem_filter.2 ⟨mem_univ y, hy⟩)
      exact Or.inr (by linarith)

section Attraction

variable {r : Y → ℝ} {m t : ℝ} {q₀ : Y → ℝ}

/-- **A start with no mass on `S` never reaches `S`.** The tilt only rescales mass, so mass `0`
stays `0`. -/
theorem argmaxMass_xeno_eq_zero (h0 : argmaxMass r m q₀ = 0) (n : ℕ) :
    argmaxMass r m (xeno r t q₀ n) = 0 := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    change argmaxMass r m (tilt (xeno r t q₀ n) r t) = 0
    rw [argmaxMass_tilt, ih, mul_zero, zero_div]

/-- `exp(-n c) → 0` for `c > 0`. -/
theorem tendsto_exp_neg_nat_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => exp (-(n * c))) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hc))

/-- **`E_S` attracts exactly the starts that put mass on `S`** (`t > 0`, `m` the maximum reward).
The mass off the argmax set tends to `0` if and only if `q₀(S) > 0`. With mass on `S`, the
geometric decay of `lyapunov_xeno_le` drives `V` to `0`, at the rate set by the reward gap of
`exists_reward_gap`. Without it, `V` stays `1`. -/
theorem tendsto_lyapunov_xeno_iff (h : IsProbabilityVector q₀) (ht : 0 < t)
    (hm : ∀ y, r y ≤ m) :
    Tendsto (fun n => lyapunov r m (xeno r t q₀ n)) atTop (𝓝 0) ↔ 0 < argmaxMass r m q₀ := by
  constructor
  · intro hlim
    by_contra hpos
    have h0 : argmaxMass r m q₀ = 0 :=
      le_antisymm (not_lt.1 hpos) (sum_nonneg fun y _ => h.1 y)
    have hone : (fun n => lyapunov r m (xeno r t q₀ n)) = fun _ => 1 := funext fun n => by
      rw [lyapunov, argmaxMass_xeno_eq_zero h0, sub_zero]
    rw [hone] at hlim
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
  · intro hon
    obtain ⟨Δ, hΔ, hgap⟩ := exists_reward_gap hm
    have hon' : argmaxMass r m q₀ = 1 - lyapunov r m q₀ := by rw [lyapunov]; ring
    have hupper : ∀ n : ℕ, lyapunov r m (xeno r t q₀ n)
        ≤ exp (-(n * (t * Δ))) * lyapunov r m q₀ / argmaxMass r m q₀ := fun n => by
      rw [le_div_iff₀ hon, hon']
      exact lyapunov_xeno_le h ht.le hgap hon n
    have hlim : Tendsto (fun n : ℕ => exp (-(n * (t * Δ))) * lyapunov r m q₀ / argmaxMass r m q₀)
        atTop (𝓝 0) := by
      simpa using ((tendsto_exp_neg_nat_mul (mul_pos ht hΔ)).mul_const
        (lyapunov r m q₀)).div_const (argmaxMass r m q₀)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => lyapunov_nonneg r m (xeno_isProbabilityVector r t h n)) hupper

end Attraction

end LeanInterp.BehaviorDynamics
