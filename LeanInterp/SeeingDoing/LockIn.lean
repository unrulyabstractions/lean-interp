import LeanInterp.SeeingDoing.ModeChain

/-!
# Lock-in: each mode wins with probability equal to its prior weight

A model that sees its own tokens updates its belief over modes after every token. If the modes
write distinguishable token laws, the belief concentrates on one mode. This file proves the
lottery: the probability that the belief has locked onto mode `θ` by step `t` tends to the prior
weight `p(θ)`. The proof is finite and exact, with a geometric rate.

**How distinguishable two modes are.** The **Bhattacharyya coefficient** of two token laws is
`BC(a, b) = ∑_y √(q(a, y) q(b, y))`. It is `1` for equal laws and below `1` for different ones.

**How undecided a belief is.** The **affinity** of a belief `w` is
`A(w) = ∑_{a ≠ b} √(w(a) w(b))`. It is zero exactly on point masses.

**The key identity.** One token of the seeing loop multiplies `√(w(a) w(b))` by exactly
`BC(a, b)` in expectation (`modeChain_step_sqrt`). So if every pair of modes has
`BC(a, b) ≤ ρ`, the expected affinity after `t` tokens is at most `ρ^t A(p)`
(`modeChain_expect_affinity_le`).

**From affinity to lock-in.** Call the belief **locked on `θ`** when `w(θ) ≥ 1 - ε`. A belief
that is far from every point mass has large affinity, so the weight `w(θ)` is within
`A(w) / (ε (1 - ε))` of the indicator of being locked on `θ` (`abs_share_sub_lockedAt_le`). The
weight is a martingale with mean `p(θ)` (`modeChain_expect_share`). Hence

  `|P(locked on θ at step t) - p(θ)| ≤ ρ^t A(p) / (ε (1 - ε))`   (`abs_lockedAt_sub_le`),

and the lock-in probability tends to `p(θ)` when `ρ < 1` (`tendsto_lockedAt`).

This is the content of the working answer's claim C6 at the level of modes. It is a known fact of
Bayesian statistics (posterior consistency for a finite mixture, read as a martingale). The
supermartingale argument through the Bhattacharyya coefficient is a standard device; the exact
one-step identity and the finite bound are ours. At the level of tokens a linear Pólya urn does not
lock in (`PolyaUrn.lean`).

## Main declarations

* `bhattacharyya`, `affinity`, `lockedAt`.
* `modeChain_step_sqrt`, `modeChain_step_affinity_le`, `modeChain_expect_affinity_le`.
* `abs_share_sub_lockedAt_le`, `abs_lockedAt_sub_le`, `tendsto_lockedAt`.
* `bhattacharyya_twoModes`, `twoModes_lockIn`: the sanity case of the research check.
-/

namespace LeanInterp.SeeingDoing

open Finset Filter Topology

variable {Θ Tok : Type*} [Fintype Θ] [Fintype Tok]

/-- The **Bhattacharyya coefficient** `BC(a, b) = ∑_y √(q(a, y) q(b, y))` of the token laws of two
modes. It measures their overlap: `1` for equal laws, less for distinguishable ones. -/
noncomputable def bhattacharyya (q : Θ → Tok → ℝ) (a b : Θ) : ℝ := ∑ y, √(q a y * q b y)

omit [Fintype Θ] in
/-- The Bhattacharyya coefficient is symmetric. -/
theorem bhattacharyya_comm (q : Θ → Tok → ℝ) (a b : Θ) :
    bhattacharyya q a b = bhattacharyya q b a := by
  simp only [bhattacharyya, mul_comm (q a _)]

/-- The **affinity** `A(w) = ∑_{a ≠ b} √(w(a) w(b))` of a belief: how far it is from deciding on
one mode. It is zero on a point mass. -/
noncomputable def affinity [DecidableEq Θ] (w : Θ → ℝ) : ℝ :=
  ∑ a, ∑ b, if a = b then 0 else √(w a * w b)

open scoped Classical in
/-- **The indicator of being locked on `θ`**: `1` when the belief gives `θ` at least `1 - ε`,
and `0` otherwise. Its expected value after `t` tokens is the probability of being locked on `θ`
at step `t`. -/
noncomputable def lockedAt (ε : ℝ) (θ : Θ) (w : Θ → ℝ) : ℝ := if 1 - ε ≤ w θ then 1 else 0

omit [Fintype Tok] in
/-- The affinity is nonnegative. -/
theorem affinity_nonneg [DecidableEq Θ] (w : Θ → ℝ) : 0 ≤ affinity w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> simp [Real.sqrt_nonneg]

omit [Fintype Tok] in
/-- One pair of distinct modes contributes at most the whole affinity. -/
theorem sqrt_le_affinity [DecidableEq Θ] (w : Θ → ℝ) {a b : Θ} (hab : a ≠ b) :
    √(w a * w b) ≤ affinity w := by
  have hrow : ∀ a', 0 ≤ ∑ b, (if a' = b then 0 else √(w a' * w b)) :=
    fun a' => sum_nonneg fun _ _ => by split_ifs <;> simp [Real.sqrt_nonneg]
  calc √(w a * w b) = if a = b then 0 else √(w a * w b) := (ite_eq_right hab).symm
    _ ≤ ∑ b, (if a = b then 0 else √(w a * w b)) :=
        single_le_sum (f := fun b => if a = b then 0 else √(w a * w b))
          (fun _ _ => by split_ifs <;> simp [Real.sqrt_nonneg]) (mem_univ b)
    _ ≤ affinity w := single_le_sum (fun a' _ => hrow a') (mem_univ a)

/-! ### One token multiplies each pair by its Bhattacharyya coefficient -/

omit [Fintype Tok] in
/-- One term of the key identity: `pred(y) √(w'(a) w'(b)) = √(w(a) w(b)) √(q(a, y) q(b, y))`,
where `w'` is the Bayes update after token `y`. -/
theorem mixturePred_mul_sqrt_bayes {q : Θ → Tok → ℝ} (hq : ∀ θ y, 0 ≤ q θ y) {w : Θ → ℝ}
    (hw : ∀ θ, 0 ≤ w θ) (y : Tok) (a b : Θ) :
    mixturePred q w y * √(bayes w (fun θ => q θ y) a * bayes w (fun θ => q θ y) b) =
      √(w a * w b) * √(q a y * q b y) := by
  set pr := mixturePred q w y
  set w' := bayes w fun θ => q θ y
  have hpr : 0 ≤ pr := sum_nonneg fun θ _ => mul_nonneg (hw θ) (hq θ y)
  have hjoint : pr ^ 2 * (w' a * w' b) = (w a * w b) * (q a y * q b y) := by
    have ha := mixturePred_mul_bayes hq hw y a
    have hb := mixturePred_mul_bayes hq hw y b
    calc pr ^ 2 * (w' a * w' b) = (pr * w' a) * (pr * w' b) := by ring
      _ = (w a * q a y) * (w b * q b y) := by rw [ha, hb]
      _ = (w a * w b) * (q a y * q b y) := by ring
  calc pr * √(w' a * w' b) = √(pr ^ 2) * √(w' a * w' b) := by rw [Real.sqrt_sq hpr]
    _ = √(pr ^ 2 * (w' a * w' b)) := (Real.sqrt_mul (sq_nonneg _) _).symm
    _ = √(w a * w b) * √(q a y * q b y) := by
        rw [hjoint, Real.sqrt_mul (mul_nonneg (hw a) (hw b))]

/-- **The key identity.** Under the seeing loop,
`E[√(w₁(a) w₁(b)) | w₀ = w] = BC(a, b) √(w(a) w(b))` exactly. -/
theorem modeChain_step_sqrt {q : Θ → Tok → ℝ} (hq : ∀ θ y, 0 ≤ q θ y) {w : Θ → ℝ}
    (hw : ∀ θ, 0 ≤ w θ) (a b : Θ) :
    (modeChain q).step (fun w => √(w a * w b)) w = bhattacharyya q a b * √(w a * w b) := by
  simp only [SelfChain.step, modeChain, mixturePred_mul_sqrt_bayes hq hw, bhattacharyya, sum_mul]
  exact sum_congr rfl fun y _ => mul_comm _ _

/-- **One token shrinks the affinity by `ρ`** when every pair of distinct modes has Bhattacharyya
coefficient at most `ρ`. -/
theorem modeChain_step_affinity_le [DecidableEq Θ] {q : Θ → Tok → ℝ} (hq : ∀ θ y, 0 ≤ q θ y)
    {ρ : ℝ} (hbc : ∀ a b, a ≠ b → bhattacharyya q a b ≤ ρ) {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ) :
    (modeChain q).step affinity w ≤ ρ * affinity w := by
  have hstep : ∀ a b, (modeChain q).step (fun w => if a = b then 0 else √(w a * w b)) w =
      if a = b then 0 else bhattacharyya q a b * √(w a * w b) := fun a b => by
    split_ifs
    · simp [SelfChain.step]
    · exact modeChain_step_sqrt hq hw a b
  have hA : (affinity : (Θ → ℝ) → ℝ) =
      fun w => ∑ a, ∑ b, if a = b then 0 else √(w a * w b) := rfl
  rw [hA, SelfChain.step_sum]
  simp only [SelfChain.step_sum, hstep, mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  split_ifs with hab
  · simp
  · exact mul_le_mul_of_nonneg_right (hbc a b hab) (Real.sqrt_nonneg _)

/-- **The affinity decays geometrically**: `E[A(w_t)] ≤ ρ^t A(p)` under the seeing loop. -/
theorem modeChain_expect_affinity_le [DecidableEq Θ] {q : Θ → Tok → ℝ}
    (hq : ∀ θ, IsProbabilityVector (q θ)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hbc : ∀ a b, a ≠ b → bhattacharyya q a b ≤ ρ) {p : Θ → ℝ}
    (hp : IsProbabilityVector p) (t : ℕ) :
    (modeChain q).expect t affinity p ≤ ρ ^ t * affinity p :=
  (modeChain_isValid hq).expect_le_of_contract hρ
    (fun _ hw => modeChain_step_affinity_le (fun θ y => (hq θ).1 y) hbc hw.1) t hp

/-! ### A belief far from every point mass has large affinity -/

/-- The product of two entries of a law is at most `1`. -/
theorem law_mul_le_one {w : Θ → ℝ} (hw : IsProbabilityVector w) (a b : Θ) :
    w a * w b ≤ 1 :=
  (mul_le_mul (hw.le_one a) (hw.le_one b) (hw.1 b) zero_le_one).trans_eq (one_mul 1)

/-- A number in `[0, 1]` is at most its square root. -/
theorem le_sqrt_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ √x :=
  (Real.le_sqrt h0 h0).2 (by nlinarith)

omit [Fintype Tok] in
/-- If mode `b` is locked, any other weight is small against the pair term:
`(1 - ε) w(a) ≤ √(w(a) w(b))`. -/
theorem mul_share_le_sqrt {w : Θ → ℝ} (hw : IsProbabilityVector w) {ε : ℝ} {a b : Θ}
    (hb : 1 - ε ≤ w b) : (1 - ε) * w a ≤ √(w a * w b) := by
  have ha0 := hw.1 a
  have hprod1 : w a * w b ≤ 1 := law_mul_le_one hw a b
  calc (1 - ε) * w a ≤ w b * w a := mul_le_mul_of_nonneg_right hb ha0
    _ = w a * w b := mul_comm _ _
    _ ≤ √(w a * w b) := le_sqrt_self (mul_nonneg ha0 (hw.1 b)) hprod1

omit [Fintype Tok] in
/-- **An undecided belief has affinity at least `ε`.** If no mode has weight `1 - ε`, then
`A(w) ≥ ∑_a w(a) (1 - w(a)) ≥ ε`. -/
theorem le_affinity_of_unlocked [DecidableEq Θ] {w : Θ → ℝ} (hw : IsProbabilityVector w) {ε : ℝ}
    (h : ∀ a, w a < 1 - ε) : ε ≤ affinity w := by
  have hrow : ∀ a, ∑ b, (if a = b then 0 else w a * w b) = w a * (1 - w a) := fun a => by
    have : ∀ b, (if a = b then 0 else w a * w b) =
        w a * w b - if a = b then w a * w b else 0 := fun b => by split_ifs <;> simp
    simp only [this, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum, hw.2]
    ring
  calc ε = ∑ a, w a * ε := by rw [← sum_mul, hw.2, one_mul]
    _ ≤ ∑ a, w a * (1 - w a) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (by linarith [h a]) (hw.1 a)
    _ = ∑ a, ∑ b, (if a = b then 0 else w a * w b) := by simp only [hrow]
    _ ≤ affinity w := sum_le_sum fun a _ => sum_le_sum fun b _ => by
        split_ifs
        · rfl
        · exact le_sqrt_self (mul_nonneg (hw.1 a) (hw.1 b)) (law_mul_le_one hw a b)

/-- Dividing by a smaller positive constant: if `k x ≤ A` with `0 < c ≤ k` and `x ≥ 0`, then
`x ≤ A / c`. -/
theorem le_div_of_mul_le_of_le {x k c A : ℝ} (hx : 0 ≤ x) (hc : 0 < c) (hck : c ≤ k)
    (h : k * x ≤ A) : x ≤ A / c := by
  rw [le_div_iff₀ hc]
  nlinarith

omit [Fintype Tok] in
/-- **The weight of a mode is close to the indicator of being locked on it**:
`|w(θ) - 1[w(θ) ≥ 1 - ε]| ≤ A(w) / (ε (1 - ε))` for every law `w` and `0 < ε < 1`. -/
theorem abs_share_sub_lockedAt_le [DecidableEq Θ] {w : Θ → ℝ} (hw : IsProbabilityVector w) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (θ : Θ) :
    |w θ - lockedAt ε θ w| ≤ affinity w / (ε * (1 - ε)) := by
  have hc : 0 < ε * (1 - ε) := mul_pos hε0 (by linarith)
  have hc1 : ε * (1 - ε) ≤ 1 - ε := mul_le_of_le_one_left (by linarith) hε1.le
  have hcε : ε * (1 - ε) ≤ ε := mul_le_of_le_one_right hε0.le (by linarith)
  by_cases hθ : 1 - ε ≤ w θ
  · -- Locked on `θ`: the missing mass `1 - w(θ)` sits on the other modes.
    rw [lockedAt, ite_eq_left hθ, abs_sub_comm, abs_of_nonneg (by linarith [hw.le_one θ])]
    have hrest : 1 - w θ = ∑ b, (if θ = b then 0 else w b) := by
      have : ∀ b, (if θ = b then 0 else w b) = w b - if θ = b then w b else 0 :=
        fun b => by split_ifs <;> simp
      simp only [this, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, hw.2]
    refine le_div_of_mul_le_of_le (by linarith [hw.le_one θ]) hc hc1 ?_
    calc (1 - ε) * (1 - w θ) = ∑ b, (if θ = b then 0 else (1 - ε) * w b) := by
          rw [hrest, mul_sum]; exact sum_congr rfl fun b _ => by split_ifs <;> simp
      _ ≤ ∑ b, (if θ = b then 0 else √(w θ * w b)) := sum_le_sum fun b _ => by
          split_ifs
          · rfl
          · rw [mul_comm (w θ)]; exact mul_share_le_sqrt hw hθ
      _ ≤ affinity w := single_le_sum (f := fun a => ∑ b, (if a = b then 0 else √(w a * w b)))
          (fun a _ => sum_nonneg fun _ _ => by split_ifs <;> simp [Real.sqrt_nonneg])
          (mem_univ θ)
  · rw [lockedAt, ite_eq_right hθ, sub_zero, abs_of_nonneg (hw.1 θ)]
    by_cases hb : ∃ b, 1 - ε ≤ w b
    · -- Locked on another mode `b`: then `w(θ)` is small.
      obtain ⟨b, hb⟩ := hb
      have hθb : θ ≠ b := fun h => hθ (h ▸ hb)
      exact le_div_of_mul_le_of_le (hw.1 θ) hc hc1
        ((mul_share_le_sqrt hw hb).trans (sqrt_le_affinity w hθb))
    · -- Locked nowhere: the affinity is at least `ε`.
      push Not at hb
      refine le_div_of_mul_le_of_le (hw.1 θ) hc hcε ?_
      calc ε * w θ ≤ ε * 1 := mul_le_mul_of_nonneg_left (hw.le_one θ) hε0.le
        _ = ε := mul_one ε
        _ ≤ affinity w := le_affinity_of_unlocked hw hb

/-! ### The lottery -/

/-- **Each mode wins with probability close to its prior weight.** Under the seeing loop, if every
pair of distinct modes has Bhattacharyya coefficient at most `ρ`, then for `0 < ε < 1`

  `|P(w_t(θ) ≥ 1 - ε) - p(θ)| ≤ ρ^t A(p) / (ε (1 - ε))`. -/
theorem abs_lockedAt_sub_le [DecidableEq Θ] {q : Θ → Tok → ℝ}
    (hq : ∀ θ, IsProbabilityVector (q θ)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hbc : ∀ a b, a ≠ b → bhattacharyya q a b ≤ ρ) {p : Θ → ℝ}
    (hp : IsProbabilityVector p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (t : ℕ) (θ : Θ) :
    |(modeChain q).expect t (lockedAt ε θ) p - p θ| ≤ ρ ^ t * affinity p / (ε * (1 - ε)) := by
  set C := (modeChain q)
  have hV := modeChain_isValid hq
  have hc : 0 < ε * (1 - ε) := mul_pos hε0 (by linarith)
  -- The weight of `θ` is a martingale with mean `p(θ)`.
  rw [← modeChain_expect_share hq hp t θ, ← C.expect_sub]
  -- Pointwise, `lockedAt - w(θ)` is within `A(w) / c` of zero.
  have hbound : ∀ w, IsProbabilityVector w →
      |lockedAt ε θ w - w θ| ≤ (ε * (1 - ε))⁻¹ * affinity w := fun w hw => by
    rw [abs_sub_comm, inv_mul_eq_div]; exact abs_share_sub_lockedAt_le hw hε0 hε1 θ
  have hup := hV.expect_mono t (f := fun w => lockedAt ε θ w - w θ)
    (g := fun w => (ε * (1 - ε))⁻¹ * affinity w) (fun w hw => (abs_le.1 (hbound w hw)).2) hp
  have hlow := hV.expect_mono t (f := fun w => -((ε * (1 - ε))⁻¹ * affinity w))
    (g := fun w => lockedAt ε θ w - w θ) (fun w hw => (abs_le.1 (hbound w hw)).1) hp
  have hneg : C.expect t (fun w => -((ε * (1 - ε))⁻¹ * affinity w)) p =
      -(C.expect t (fun w => (ε * (1 - ε))⁻¹ * affinity w) p) := by
    have := C.expect_const_mul t (-1) (fun w => (ε * (1 - ε))⁻¹ * affinity w) p
    simp only [neg_one_mul] at this
    exact this
  rw [hneg] at hlow
  have hdecay : C.expect t (fun w => (ε * (1 - ε))⁻¹ * affinity w) p ≤
      ρ ^ t * affinity p / (ε * (1 - ε)) := by
    rw [C.expect_const_mul, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (modeChain_expect_affinity_le hq hρ hbc hp t) hc.le
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The lottery, in the limit.** If every pair of distinct modes is distinguishable with a
uniform margin, `BC(a, b) ≤ ρ < 1`, the probability that the seeing loop is locked on `θ` at
step `t` tends to the prior weight `p(θ)`, for every threshold `0 < ε < 1`. -/
theorem tendsto_lockedAt {q : Θ → Tok → ℝ} (hq : ∀ θ, IsProbabilityVector (q θ)) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hbc : ∀ a b, a ≠ b → bhattacharyya q a b ≤ ρ) {p : Θ → ℝ}
    (hp : IsProbabilityVector p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (θ : Θ) :
    Tendsto (fun t => (modeChain q).expect t (lockedAt ε θ) p) atTop (𝓝 (p θ)) := by
  classical
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t : ℕ => ρ ^ t * affinity p / (ε * (1 - ε))) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (affinity p)).div_const
      (ε * (1 - ε))
    simpa using this
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun t => abs_lockedAt_sub_le hq hρ0 hbc hp hε0 hε1 t θ) hlim

/-! ### Sanity: the two modes of the research check -/

/-- The two modes of `twoModes` overlap with Bhattacharyya coefficient `4/5`:
`√(1/5 · 4/5) + √(4/5 · 1/5) = 2/5 + 2/5`. -/
theorem bhattacharyya_twoModes : bhattacharyya twoModes 0 1 = 4 / 5 := by
  have h : √((1 / 5 : ℝ) * (4 / 5)) = 2 / 5 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  have h' : √((4 / 5 : ℝ) * (1 / 5)) = 2 / 5 := by rw [mul_comm]; exact h
  simp only [bhattacharyya, twoModes, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, h, h']
  norm_num

/-- **The faint mode wins one run in ten.** In the research check's setting (prior `9/10` and
`1/10`, token laws `4/5` against `1/5`), the probability that self-conditioning locks onto the
faint mode, at any threshold `0 < ε < 1`, tends to its prior weight `1/10`. The hypotheses of
`tendsto_lockedAt` hold here with `ρ = 4/5`. -/
theorem twoModes_lockIn {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun t => (modeChain twoModes).expect t (lockedAt ε 1) faintPrior) atTop
      (𝓝 (1 / 10)) := by
  have hbc : ∀ a b : Fin 2, a ≠ b → bhattacharyya twoModes a b ≤ 4 / 5 := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact bhattacharyya_twoModes.le
    · rw [bhattacharyya_comm]; exact bhattacharyya_twoModes.le
    · exact absurd rfl hab
  have h := tendsto_lockedAt twoModes_isLaw (by norm_num) (by norm_num) hbc faintPrior_isLaw
    hε0 hε1 1
  simpa [faintPrior] using h

end LeanInterp.SeeingDoing
