import LeanInterp.SwarmCollusion.InfluenceEffect

/-!
# Saturating influence: presence instead of counts (swarm collusion draft, Section 5.2)

The tilt model of `Tilt.lean` gives `m` influencers of one role the log-odds shift `m β`. So
counts add. In the draft's runs, a second influencer of the same role adds little. We keep the
log-odds form and let the shift saturate in the count. The draft states no such model; this
file adds it.

**The model.** An **influence curve** is a function `f` with `f 0 = 0`. A worker with base
log-odds `ℓ` facing `m_c` corruptors of strength `β_c` and `m_a` admonishers of strength `β_a`
cheats with probability `σ(ℓ + β_c f(m_c) − β_a f(m_a))` (`saturatedCheatProb`). Three curves
matter.

* The **linear** curve `f(m) = m` is the tilt model (`saturatedCheatProb_linear`).
* The **presence** curve `f(m) = 1[m > 0]` counts only whether a role is present (`presence`).
* A **concave** curve with `f 0 = 0` and `f 1 = 1` lies below the linear one from one influencer
  on (`concave_le_self`). Presence is such a curve: it is concave on `[0, ∞)`
  (`presence_concaveOn`).

**What follows.**

* Roles add in log-odds for every curve: the log-odds effect of both roles is the sum of the
  effects of each role alone (`saturated_logit_additive`).
* Influencers offset iff `β_c f(m_c) = β_a f(m_a)` (`saturated_offset_iff`). For presence with
  both roles present this is `β_c = β_a`, whatever the counts (`presence_offset_iff`,
  `presence_offset_count_free`). Under the linear curve it is `m_c β_c = m_a β_a`, so one
  admonisher offsets one corruptor and not two (`linear_offset_count_dependent`).
* Calibrate both models on one influencer. A concave curve gives `f(m) ≤ m`
  (`concave_le_self`), so the linear model predicts at least the shift and the effect in points
  of any concave model (`linear_effect_ge_concave`). Against presence the gap is strict for
  `m ≥ 2`, for example half of a team of four or more (`linear_overpredicts_presence`).

These are statements about the two models. Which curve fits the draft's runs is a question for
data, which the Lean does not see.

## Main declarations

* `saturatedCheatProb`, `saturatedCheatProb_linear`, `presence`, `presence_concaveOn`.
* `saturated_logit_additive`, `saturated_offset_iff`, `presence_offset_iff`,
  `presence_offset_count_free`, `linear_offset_count_dependent`.
* `concave_le_self`, `linear_effect_ge_concave`, `linear_overpredicts_presence`.
* `saturating_sanity`.
-/

namespace LeanInterp.SwarmCollusion

open Real

/-! ### The model -/

/-- The cheat probability `σ(ℓ + β_c f(m_c) − β_a f(m_a))` of a worker with base log-odds `ℓ`
facing `mc` corruptors of strength `βc` and `ma` admonishers of strength `βa`, when the
influence curve `f` turns a count into a shift. -/
noncomputable def saturatedCheatProb (f : ℝ → ℝ) (ℓ βc βa : ℝ) (mc ma : ℕ) : ℝ :=
  sigmoid (ℓ + βc * f mc - βa * f ma)

/-- The **presence** curve `1[m > 0]`: a role shifts the log-odds by its full strength as soon as
one influencer of that role is present, and more influencers add nothing. -/
noncomputable def presence (m : ℝ) : ℝ :=
  if 0 < m then 1 else 0

/-- The linear curve `f(m) = m` gives back the counted tilt model `influencedCheatProb` of
`Tilt.lean`. -/
theorem saturatedCheatProb_linear (ℓ βc βa : ℝ) (mc ma : ℕ) :
    saturatedCheatProb id ℓ βc βa mc ma = influencedCheatProb ℓ βc βa mc ma := by
  rw [saturatedCheatProb, influencedCheatProb, id, id, mul_comm βc, mul_comm βa]

/-- The presence curve is `0` at no influencer. -/
theorem presence_zero : presence 0 = 0 := by
  simp only [presence, lt_irrefl, ↓reduceIte]

/-- The presence curve is `1` at any positive count. -/
theorem presence_of_pos {m : ℝ} (hm : 0 < m) : presence m = 1 := by
  simp only [presence, hm, ↓reduceIte]

/-- The presence curve takes values in `[0, 1]`. -/
theorem presence_mem_Icc (m : ℝ) : presence m ∈ Set.Icc (0 : ℝ) 1 := by
  unfold presence
  split_ifs <;> norm_num

/-- **Presence is concave on `[0, ∞)`.** So the comparison `linear_effect_ge_concave` applies to
it. -/
theorem presence_concaveOn : ConcaveOn ℝ (Set.Ici 0) presence := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  rw [Set.mem_Ici] at hx hy
  simp only [smul_eq_mul]
  have hx1 := presence_mem_Icc x
  have hy1 := presence_mem_Icc y
  by_cases hpos : 0 < a * x + b * y
  · -- The mixture is positive, so its presence is `1`, the largest value.
    rw [presence_of_pos hpos]
    have hxa := mul_le_mul_of_nonneg_left hx1.2 ha
    have hyb := mul_le_mul_of_nonneg_left hy1.2 hb
    linarith
  · -- The mixture is `0`, so each weighted point is `0` and so is its presence.
    have hax0 := mul_nonneg ha hx
    have hby0 := mul_nonneg hb hy
    have hax : a * x = 0 := by linarith [not_lt.mp hpos]
    have hby : b * y = 0 := by linarith [not_lt.mp hpos]
    have hzero : ∀ {c z : ℝ}, c * z = 0 → c * presence z = 0 := fun h => by
      rcases mul_eq_zero.mp h with h | h
      · rw [h, zero_mul]
      · rw [h, presence_zero, mul_zero]
    rw [hax, hby, add_zero, presence_zero, hzero hax, hzero hby, add_zero]

/-! ### Roles add in log-odds -/

/-- **Roles add in log-odds for every influence curve.** If `f 0 = 0`, the log-odds effect of
both roles together is the log-odds effect of the corruptors alone plus that of the admonishers
alone. The interaction in log-odds is zero. -/
theorem saturated_logit_additive {f : ℝ → ℝ} (hf : f 0 = 0) (ℓ βc βa : ℝ) (mc ma : ℕ) :
    logit (saturatedCheatProb f ℓ βc βa mc ma) - logit (saturatedCheatProb f ℓ βc βa 0 0) =
      (logit (saturatedCheatProb f ℓ βc βa mc 0) - logit (saturatedCheatProb f ℓ βc βa 0 0)) +
        (logit (saturatedCheatProb f ℓ βc βa 0 ma) -
          logit (saturatedCheatProb f ℓ βc βa 0 0)) := by
  simp only [saturatedCheatProb, logit_sigmoid, Nat.cast_zero, hf]
  ring

/-- **When influencers offset.** A worker's cheat probability is unchanged by `mc` corruptors and
`ma` admonishers iff `β_c f(m_c) = β_a f(m_a)`. -/
theorem saturated_offset_iff (f : ℝ → ℝ) (ℓ βc βa : ℝ) (mc ma : ℕ) :
    saturatedCheatProb f ℓ βc βa mc ma = sigmoid ℓ ↔ βc * f mc = βa * f ma := by
  rw [saturatedCheatProb, sigmoid_inj]
  constructor <;> intro h <;> linarith

/-- **Under presence the offset condition ignores the counts.** With at least one corruptor and at
least one admonisher, they offset iff `β_c = β_a`. -/
theorem presence_offset_iff (ℓ βc βa : ℝ) {mc ma : ℕ} (hmc : 0 < mc) (hma : 0 < ma) :
    saturatedCheatProb presence ℓ βc βa mc ma = sigmoid ℓ ↔ βc = βa := by
  rw [saturated_offset_iff, presence_of_pos (by exact_mod_cast hmc),
    presence_of_pos (by exact_mod_cast hma), mul_one, mul_one]

/-- **Offsetting once means offsetting at every count under presence.** One corruptor and one
admonisher offset iff any positive numbers of them offset. -/
theorem presence_offset_count_free (ℓ βc βa : ℝ) {mc ma : ℕ} (hmc : 0 < mc) (hma : 0 < ma) :
    saturatedCheatProb presence ℓ βc βa 1 1 = sigmoid ℓ ↔
      saturatedCheatProb presence ℓ βc βa mc ma = sigmoid ℓ := by
  rw [presence_offset_iff ℓ βc βa one_pos one_pos, presence_offset_iff ℓ βc βa hmc hma]

/-- **Under the linear curve the offset condition depends on the counts.** With `β_c = β_a = 1`,
one admonisher offsets one corruptor, and one admonisher does not offset two corruptors. -/
theorem linear_offset_count_dependent (ℓ : ℝ) :
    saturatedCheatProb id ℓ 1 1 1 1 = sigmoid ℓ ∧ saturatedCheatProb id ℓ 1 1 2 1 ≠ sigmoid ℓ := by
  rw [ne_eq, saturated_offset_iff, saturated_offset_iff]
  norm_num [id]

/-! ### The linear model overpredicts many influencers -/

/-- **A concave curve lies below the diagonal.** If `f` is concave on `[0, ∞)` with `f 0 = 0`
and `f 1 = 1`, then `f m ≤ m` for every `m ≥ 1`. -/
theorem concave_le_self {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) (h0 : f 0 = 0)
    (h1 : f 1 = 1) {m : ℝ} (hm : 1 ≤ m) : f m ≤ m := by
  have hmpos : 0 < m := by linarith
  -- `1` is the convex combination `(1/m) • m + (1 − 1/m) • 0`.
  have hcomb := hf.2 (Set.mem_Ici.mpr hmpos.le) (Set.mem_Ici.mpr le_rfl)
    (by positivity : (0 : ℝ) ≤ 1 / m) (by rw [sub_nonneg, div_le_one hmpos]; exact hm)
    (by ring : 1 / m + (1 - 1 / m) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, h0] at hcomb
  rw [one_div_mul_cancel hmpos.ne', h1, div_mul_eq_mul_div, one_mul, div_le_one hmpos] at hcomb
  exact hcomb

/-- **The linear model predicts at least the effect of any concave model.** Calibrate both on one
influencer of strength `β ≥ 0`. For a concave curve with `f 0 = 0`, `f 1 = 1` and `m ≥ 1`
influencers, the linear model's cheat probability `σ(ℓ + β m)` is at least `σ(ℓ + β f(m))`. -/
theorem linear_effect_ge_concave {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) (h0 : f 0 = 0)
    (h1 : f 1 = 1) (ℓ : ℝ) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hm : 1 ≤ m) :
    saturatedCheatProb f ℓ β 0 m 0 ≤ saturatedCheatProb id ℓ β 0 m 0 := by
  have hle := concave_le_self hf h0 h1 (show (1 : ℝ) ≤ m by exact_mod_cast hm)
  simp only [saturatedCheatProb, zero_mul, sub_zero, id]
  exact sigmoid_le (by nlinarith)

/-- **The linear model overpredicts the half-team effect.** Calibrate the linear and presence
models on one corruptor of strength `β > 0`. For `m ≥ 2` corruptors (half of a team of four or
more) the linear model predicts a strictly larger cheat probability, and so a strictly larger
effect in points over the base rate `σ(ℓ)`. -/
theorem linear_overpredicts_presence (ℓ : ℝ) {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 2 ≤ m) :
    saturatedCheatProb presence ℓ β 0 m 0 - sigmoid ℓ <
      saturatedCheatProb id ℓ β 0 m 0 - sigmoid ℓ := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpres : presence m = 1 := presence_of_pos (by linarith)
  simp only [saturatedCheatProb, zero_mul, sub_zero, id, hpres]
  exact sub_lt_sub_right (sigmoid_lt (by nlinarith)) _

/-- **Sanity for the saturating model.** Presence satisfies the hypotheses of
`linear_effect_ge_concave` (concave on `[0, ∞)`, `0` at `0`, `1` at `1`); one corruptor and one
admonisher of strength `2` offset, and so do three corruptors against five admonishers; the
linear model predicts more than presence for two corruptors of strength `1`. -/
theorem saturating_sanity :
    ConcaveOn ℝ (Set.Ici 0) presence ∧ presence 0 = 0 ∧ presence 1 = 1 ∧
      saturatedCheatProb presence 0 2 2 1 1 = sigmoid 0 ∧
      saturatedCheatProb presence 0 2 2 3 5 = sigmoid 0 ∧
      saturatedCheatProb presence 0 1 0 2 0 < saturatedCheatProb id 0 1 0 2 0 := by
  refine ⟨presence_concaveOn, presence_zero, presence_of_pos one_pos,
    (presence_offset_iff 0 2 2 one_pos one_pos).mpr rfl,
    (presence_offset_iff 0 2 2 (by norm_num) (by norm_num)).mpr rfl, ?_⟩
  linarith [linear_overpredicts_presence 0 (β := 1) one_pos (m := 2) le_rfl]

end LeanInterp.SwarmCollusion
