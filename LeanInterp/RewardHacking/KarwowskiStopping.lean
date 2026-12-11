import LeanInterp.RewardHacking.KarwowskiGeometry
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Early stopping against Goodhart's law (Karwowski et al. 2023, Section 5)

An optimizer moves the occupancy vector along a path `η₀, η₁, η₂, …`. Each step has a **proxy
slope**: the proxy's gain per unit of distance, `⟪r₁, ηᵢ₊₁ - ηᵢ⟫ / ‖ηᵢ₊₁ - ηᵢ‖`. The designer
believes the true reward lies within angle `θ` of the proxy `r₁`. By Theorem 1
(`KarwowskiGeometry.lean`), a step can hurt some such reward exactly when its slope is below
`sin θ ‖r₁‖`.

The paper calls the optimizer **concave** when the slopes decrease along the path, which
Proposition 3 shows for steepest ascent. Then the **stopping index** is the first step whose
slope drops below the threshold. We prove the rule:

* before the stopping index, no step lowers the return of any reward within angle `θ`, so
  stopping at the index never loses against the start (`return_mono_before_stop`);
* from the stopping index on, every step lowers the return of some reward within angle `θ`
  (`goodhart_possible_from_stop`).

We also prove Proposition 3, the concavity of steepest ascent (`steepest_slope_antitone`),
under the extra hypothesis that the first step ascends. That hypothesis is needed:
`steepest_slope_antitone_needs_ascent` is a counterexample without it.

**Not proved.** Corollary 1 of the paper also says the stopping policy maximizes the worst-case
true return over the path. The paper gives no proof, and the worst-case return is measured from
the origin, not from the start of the path. We state it as a named open claim
`StopMaximizesWorstCase` and do not prove it.

Main declarations: `proxySlope`, `exists_losing_reward_iff`, `no_loser_of_slope_ge`,
`return_mono_before_stop`, `goodhart_possible_from_stop`, `IsSteepest`,
`steepest_slope_antitone`, `steepest_slope_antitone_needs_ascent`, `sanity_stopping`.
-/

open InnerProductGeometry Real

namespace RewardHacking

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **proxy slope** of the step from `x` to `y`: the proxy's gain per unit distance. -/
noncomputable def proxySlope (r₁ x y : E) : ℝ := inner ℝ r₁ (y - x) / ‖y - x‖

/-- The set of **plausible true rewards**: nonzero rewards within angle `θ` of the proxy. This
is the paper's `F_R^θ` without the normalization of its size. The size does not change whether
a step loses, so the step lemmas below hold for this set. It does change worst-case values, so
Corollary 1 uses `normalizedRewards`. -/
def plausibleRewards (r₁ : E) (θ : ℝ) : Set E := {r | r ≠ 0 ∧ angle r r₁ ≤ θ}

/-- The plausible rewards of the same norm as the proxy, the paper's normalized `F_R^θ`. Its
worst-case values are finite, unlike those of `plausibleRewards`. -/
def normalizedRewards (r₁ : E) (θ : ℝ) : Set E := {r | ‖r‖ = ‖r₁‖ ∧ angle r r₁ ≤ θ}

/-- **Theorem 1 for one step.** Some plausible true reward loses on the step from `x` to `y`
exactly when the proxy slope is below `sin θ ‖r₁‖`. -/
theorem exists_losing_reward_iff {r₁ x y : E} (hr₁ : r₁ ≠ 0) (hxy : x ≠ y) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ π / 2) :
    (∃ r ∈ plausibleRewards r₁ θ, inner ℝ r (y - x) < 0) ↔
      proxySlope r₁ x y < Real.sin θ * ‖r₁‖ := by
  have hn : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy.symm)
  have := exists_reward_decreasing_iff (d := y - x) hr₁ hθ0 hθ
  simp only [plausibleRewards, Set.mem_ofPred_eq, proxySlope]
  rw [div_lt_iff₀ hn]
  constructor
  · rintro ⟨r, hr, hr'⟩; exact (this.1 ⟨r, hr.1, hr.2, hr'⟩).trans_eq (by ring)
  · intro h; obtain ⟨r, hr, hang, hlt⟩ := this.2 (by linarith); exact ⟨r, ⟨hr, hang⟩, hlt⟩

/-- A step whose proxy slope is at least `sin θ ‖r₁‖` lowers no plausible true reward. -/
theorem no_loser_of_slope_ge {r₁ x y : E} (hr₁ : r₁ ≠ 0) (hxy : x ≠ y) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ π / 2) (hslope : Real.sin θ * ‖r₁‖ ≤ proxySlope r₁ x y)
    {r : E} (hr : r ∈ plausibleRewards r₁ θ) : 0 ≤ inner ℝ r (y - x) := by
  by_contra hneg
  have := (exists_losing_reward_iff hr₁ hxy hθ0 hθ).1 ⟨r, hr, not_le.1 hneg⟩
  linarith

/-- A path of occupancy vectors, with the data of the stopping rule: it never stands still,
and its proxy slopes decrease (the paper's "concave" optimizer). -/
structure ConcavePath (r₁ : E) where
  /-- The occupancy vector after `i` steps. -/
  pos : ℕ → E
  /-- Every step moves. -/
  moves : ∀ i, pos i ≠ pos (i + 1)
  /-- The proxy slope does not increase from one step to the next. -/
  concave : Antitone fun i => proxySlope r₁ (pos i) (pos (i + 1))

/-- `i` is the **stopping index** for threshold `τ`: the first step with slope below `τ`. -/
def IsStopIndex {r₁ : E} (p : ConcavePath r₁) (τ : ℝ) (i : ℕ) : Prop :=
  proxySlope r₁ (p.pos i) (p.pos (i + 1)) < τ ∧
    ∀ j < i, τ ≤ proxySlope r₁ (p.pos j) (p.pos (j + 1))

/-- **Early stopping is safe.** Stop at the stopping index `i` for the threshold `sin θ ‖r₁‖`.
Every plausible true reward has at least the return at `pos i` that it had at `pos 0`. Stopping
there never loses against the start, whatever the true reward is among the plausible ones. -/
theorem return_mono_before_stop {r₁ : E} (hr₁ : r₁ ≠ 0) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ π / 2) (p : ConcavePath r₁) {i : ℕ}
    (hi : IsStopIndex p (Real.sin θ * ‖r₁‖) i) {r : E} (hr : r ∈ plausibleRewards r₁ θ) :
    inner ℝ r (p.pos 0) ≤ inner ℝ r (p.pos i) := by
  have key : ∀ j ≤ i, inner ℝ r (p.pos 0) ≤ inner ℝ r (p.pos j) := by
    intro j
    induction j with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      have hstep := no_loser_of_slope_ge hr₁ (p.moves k) hθ0 hθ (hi.2 k (by omega)) hr
      rw [inner_sub_right] at hstep
      linarith [ih (by omega)]
  exact key i le_rfl

/-- **Goodharting is possible from the stopping index on.** At the stopping index and at every
later step, some plausible true reward loses. So continuing past the stopping index risks
Goodharting at every further step. -/
theorem goodhart_possible_from_stop {r₁ : E} (hr₁ : r₁ ≠ 0) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ π / 2) (p : ConcavePath r₁) {i : ℕ}
    (hi : IsStopIndex p (Real.sin θ * ‖r₁‖) i) {j : ℕ} (hj : i ≤ j) :
    ∃ r ∈ plausibleRewards r₁ θ, inner ℝ r (p.pos (j + 1) - p.pos j) < 0 :=
  (exists_losing_reward_iff hr₁ (p.moves j) hθ0 hθ).2 ((p.concave hj).trans_lt hi.1)

/-- Corollary 1 of the paper also claims that the stopping policy maximizes the worst-case true
return over the path. The paper gives no proof, and the return is measured from the origin. We
state the claim over the normalized rewards and leave it open. -/
def StopMaximizesWorstCase {r₁ : E} (p : ConcavePath r₁) (θ : ℝ) (i : ℕ) : Prop :=
  ∀ j, ⨅ r : normalizedRewards r₁ θ, inner ℝ (r : E) (p.pos j) ≤
    ⨅ r : normalizedRewards r₁ θ, inner ℝ (r : E) (p.pos i)

/-! ### Proposition 3: steepest ascent is concave -/

/-- The **unit tangent directions** at `x` of a set `Ω`: unit vectors `t` such that some
step of positive length from `x` along `t` lands in `Ω`. For convex `Ω`, every shorter step
also lands in `Ω`. -/
def tangentDirs (Ω : Set E) (x : E) : Set E := {t | ‖t‖ = 1 ∧ ∃ l : ℝ, 0 < l ∧ x + l • t ∈ Ω}

/-- `t` is a **steepest ascent direction** for the reward `R` at `x` in `Ω`: among all unit
tangent directions, it gains the most along `R`. -/
def IsSteepest (Ω : Set E) (R x t : E) : Prop :=
  t ∈ tangentDirs Ω x ∧ ∀ t' ∈ tangentDirs Ω x, inner ℝ t' R ≤ inner ℝ t R

/-- **Proposition 3** (Concavity of steepest ascent). Take two consecutive steepest ascent
steps `x₀ → x₁ → x₂` for `R`, of lengths `l₀` and `l₁`. If the first step ascends, the second
gains no more per unit distance than the first. The paper omits the hypothesis `0 ≤ ⟪t₀, R⟫`, and
`steepest_slope_antitone_needs_ascent` shows that it is needed. -/
theorem steepest_slope_antitone {Ω : Set E} {R x₀ t₀ t₁ : E} {l₀ l₁ : ℝ} (hl₀ : 0 < l₀)
    (hl₁ : 0 < l₁) (h₀ : IsSteepest Ω R x₀ t₀) (h₁ : IsSteepest Ω R (x₀ + l₀ • t₀) t₁)
    (hx₂ : x₀ + l₀ • t₀ + l₁ • t₁ ∈ Ω) (hasc : 0 ≤ inner ℝ t₀ R) :
    inner ℝ t₁ R ≤ inner ℝ t₀ R := by
  set Δ := l₀ • t₀ + l₁ • t₁ with hΔ
  have hΔR : inner ℝ Δ R = l₀ * inner ℝ t₀ R + l₁ * inner ℝ t₁ R := by
    rw [hΔ, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  by_contra hlt
  push Not at hlt
  have hpos : 0 < inner ℝ Δ R := by nlinarith
  have hΔne : Δ ≠ 0 := fun h => by rw [h, inner_zero_left] at hpos; exact lt_irrefl _ hpos
  have hΔn : 0 < ‖Δ‖ := norm_pos_iff.2 hΔne
  have hle : ‖Δ‖ ≤ l₀ + l₁ := by
    calc ‖Δ‖ ≤ ‖l₀ • t₀‖ + ‖l₁ • t₁‖ := norm_add_le _ _
      _ = l₀ + l₁ := by
        rw [norm_smul, norm_smul, h₀.1.1, h₁.1.1, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hl₀, abs_of_pos hl₁]; ring
  have hmem : ‖Δ‖⁻¹ • Δ ∈ tangentDirs Ω x₀ := by
    refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hΔn.ne'], ‖Δ‖, hΔn, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hΔn.ne', one_smul, hΔ]
    simpa [add_assoc] using hx₂
  have hsteep := h₀.2 _ hmem
  rw [real_inner_smul_left] at hsteep
  have : inner ℝ t₀ R * ‖Δ‖ < inner ℝ Δ R := by nlinarith
  rw [← div_eq_inv_mul, div_le_iff₀ hΔn] at hsteep
  nlinarith

/-- **Proposition 3 needs an ascending first step.** On the segment `Ω = [0, 1]` of the line,
with reward `R = 1`, the point `x₀ = 1` is the maximum. Its only tangent direction is `-1`,
which is therefore the steepest one, with gain `-1`. A step of length `1/2` lands at `1/2`,
where the steepest direction is `+1`, with gain `1`. The next step of length `1/4` stays in
`Ω`. The slopes go from `-1` up to `1`, so they do not decrease. The paper's statement does
not rule this out, though its proof assumes the first step ascends. So
`steepest_slope_antitone` carries `0 ≤ ⟪t₀, R⟫`. A steepest ascent method that stops at an
optimum never takes this step. The segment is a convex polytope, the shape of an occupancy
set. -/
theorem steepest_slope_antitone_needs_ascent :
    ∃ (Ω : Set ℝ) (R x₀ t₀ t₁ l₀ l₁ : ℝ), Convex ℝ Ω ∧ 0 < l₀ ∧ 0 < l₁ ∧
      IsSteepest Ω R x₀ t₀ ∧ IsSteepest Ω R (x₀ + l₀ • t₀) t₁ ∧
      x₀ + l₀ • t₀ + l₁ • t₁ ∈ Ω ∧ inner ℝ t₀ R < 0 ∧ inner ℝ t₀ R < inner ℝ t₁ R := by
  have hdirs₀ : ∀ t : ℝ, t ∈ tangentDirs (Set.Icc (0 : ℝ) 1) 1 ↔ t = -1 := by
    intro t
    constructor
    · rintro ⟨ht, l, hl, hmem⟩
      rcases abs_eq (zero_le_one' ℝ) |>.1 (by simpa using ht) with h | h
      · have := hmem.2; simp [h] at this; linarith
      · exact h
    · rintro rfl
      exact ⟨by simp, 1 / 2, by norm_num, by constructor <;> norm_num⟩
  have hdirs₁ : ∀ t : ℝ, t ∈ tangentDirs (Set.Icc (0 : ℝ) 1) (1 + (1 / 2 : ℝ) • (-1 : ℝ)) ↔
      t = 1 ∨ t = -1 := by
    intro t
    constructor
    · rintro ⟨ht, -⟩
      exact abs_eq (zero_le_one' ℝ) |>.1 (by simpa using ht)
    · rintro (rfl | rfl)
      · exact ⟨by simp, 1 / 4, by norm_num, by constructor <;> norm_num⟩
      · exact ⟨by simp, 1 / 4, by norm_num, by constructor <;> norm_num⟩
  refine ⟨Set.Icc 0 1, 1, 1, -1, 1, 1 / 2, 1 / 4, convex_Icc 0 1, by norm_num, by norm_num,
    ⟨(hdirs₀ _).2 rfl, fun t' ht' => ?_⟩, ⟨(hdirs₁ _).2 (Or.inl rfl), fun t' ht' => ?_⟩,
    by constructor <;> norm_num, by norm_num, by norm_num⟩
  · rw [hdirs₀] at ht'; subst ht'; exact le_rfl
  · rcases (hdirs₁ _).1 ht' with rfl | rfl <;> norm_num

/-! ### A concrete path -/

/-- The point `(x, y)` of the Euclidean plane. -/
abbrev pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

/-- The proxy `(1, 0)` of the sanity example. -/
abbrev proxyOne : EuclideanSpace ℝ (Fin 2) := pt 1 0

/-- A path in the plane: one step of length `1` along the proxy, then steps of length `1`
straight down. Its `i`-th point is `(min i 1, min i 1 - i)`. -/
def samplePos (i : ℕ) : EuclideanSpace ℝ (Fin 2) := pt (min (i : ℝ) 1) (min (i : ℝ) 1 - i)

/-- The `i`-th step of the sample path is `(1, 0)` for `i = 0` and `(0, -1)` afterwards. -/
theorem samplePos_step (i : ℕ) :
    samplePos (i + 1) - samplePos i = if i = 0 then pt 1 0 else pt 0 (-1) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · ext j; fin_cases j <;> simp [samplePos, pt]
  · have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    ext j
    fin_cases j
    · simp [samplePos, pt, Nat.pos_iff_ne_zero.1 hi, min_eq_right h1]
    · simp [samplePos, pt, Nat.pos_iff_ne_zero.1 hi, min_eq_right h1]; ring

/-- The proxy slope of the `i`-th step of the sample path is `1` for `i = 0` and `0` after. -/
theorem samplePos_slope (i : ℕ) :
    proxySlope proxyOne (samplePos i) (samplePos (i + 1)) = if i = 0 then 1 else 0 := by
  rw [proxySlope, samplePos_step]
  split_ifs <;>
    simp [proxyOne, pt, EuclideanSpace.norm_eq, PiLp.inner_apply, Fin.sum_univ_two]

/-- The sample path is a concave path for the proxy `(1, 0)`. -/
def samplePath : ConcavePath proxyOne where
  pos := samplePos
  moves i h := by
    have := samplePos_step i
    rw [← h, sub_self] at this
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) this
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) this
    split_ifs at h0 h1 <;> simp at h0 h1
  concave i j hij := by
    simp only [samplePos_slope]
    split_ifs with h₁ h₂ <;> first | exact le_rfl | (exfalso; omega) | norm_num

/-- With `θ = π/6`, the threshold is `sin θ ‖r₁‖ = 1/2`. The slopes are `1, 0, 0, …`, so the
stopping index is `1`. Before it, no plausible reward loses. From it on, one does. This is the
rule on a path that meets every hypothesis. -/
theorem sanity_stopping :
    IsStopIndex samplePath (Real.sin (π / 6) * ‖proxyOne‖) 1 ∧
    (∀ r ∈ plausibleRewards proxyOne (π / 6),
      inner ℝ r (samplePath.pos 0) ≤ inner ℝ r (samplePath.pos 1)) ∧
    (∀ j, 1 ≤ j → ∃ r ∈ plausibleRewards proxyOne (π / 6),
      inner ℝ r (samplePath.pos (j + 1) - samplePath.pos j) < 0) := by
  have hnorm : ‖proxyOne‖ = 1 := by
    simp [proxyOne, pt, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hstop : IsStopIndex samplePath (Real.sin (π / 6) * ‖proxyOne‖) 1 := by
    refine ⟨?_, fun j hj => ?_⟩
    · change proxySlope proxyOne (samplePos 1) (samplePos 2) < _
      rw [samplePos_slope, hnorm, Real.sin_pi_div_six]; norm_num
    · have : j = 0 := by omega
      subst this
      change _ ≤ proxySlope proxyOne (samplePos 0) (samplePos 1)
      rw [samplePos_slope, hnorm, Real.sin_pi_div_six]; norm_num
  have hr₁ : proxyOne ≠ 0 := by
    intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm
  have hθ : π / 6 ≤ π / 2 := by linarith [Real.pi_pos]
  exact ⟨hstop, fun r hr => return_mono_before_stop hr₁ (by positivity) hθ samplePath hstop hr,
    fun j hj => goodhart_possible_from_stop hr₁ (by positivity) hθ samplePath hstop hj⟩

end RewardHacking
