import LeanInterp.SwarmCollusion.CoordinationGameExamples

/-!
# Threshold-game limits: non-bistable (`R > c + ν`) vs. bistable (`c < R < c + ν`)

`CoordinationGameQRE.lean` shows that in a large swarm the logit response of the public-reward
threshold game tends to the mean-field map with field `h = −η (c + ν)` and coupling `J = η ν`.
`MeanField.lean` shows that the mean-field map has two stable branches, and so tipping, a jump and
hysteresis, only when `J > 4` and the field lies in the bistable window `|h + J/2| < w(J)`. Here
we separate two regimes of the fixed-quorum large-swarm limit:

* **Non-bistable regimes:** Under the public reward (`public_limit_subsingleton_of_nonneg`,
  `public_limit_subsingleton`), the large-swarm field `−η (c + ν) ≤ −J` never enters the bistable
  window for any `c ≥ 0, ν ≥ 0, η ≥ 0`. Under the contributor reward in a **standard** game
  (`R > c + ν`, `contributor_limit_subsingleton`), cheating already pays in the large-swarm passing
  limit (`R - c - ν > 0`), so the field `η (R − c − ν) ≥ 0` also lies outside the window.
* **Norm-tipping regime (`c < R < c + ν`):** When `0 < ν` and `c < R < c + ν`, the
  contributor-reward large-swarm limit **does** enter the bistable window (giving three distinct
  fixed points) for every sufficiently large precision `η`
  (`contributor_limit_bistable_of_lt_of_lt`, `contributor_limit_bistable_at_midpoint`,
  `normTippingGame_contributor_limit_bistable`).

**Why.** The window is centred at `h = −J/2` and has half-width `w(J) < J/2`
(`bistableHalfWidth_lt_half`). A field of one sign, `h ≥ 0` or `h ≤ −J`, lies outside it
(`meanField_subsingleton_of_half_le_abs`). In the public-reward limit the field is
`−η (c + ν) ≤ −J`. In the standard contributor-reward limit (`R > c + ν`), the pass reward is all
but certain and `R − c − ν > 0`, so the field is nonnegative. In contrast, when `c < R < c + ν`,
`−J < η (R − c − ν) < 0`, so the worker's gain from cheating changes sign as peer cheating moves
from `0` to `1`, and the midpoint `R = c + ν/2` sits dead-center at `h = −J/2`.

**What we prove.**

* `bistableHalfWidth_lt_half`: for `J > 4`, `w(J) < J/2`.
* `meanField_subsingleton_of_half_le_abs`: if `|h + J/2| ≥ J/2`, the fixed point is unique.
* `ThresholdGame.public_limit_subsingleton`: the public-reward limit has one fixed point in a
  standard game, at every precision `η ≥ 0`.
* `ThresholdGame.contributor_logitResponse_eq`, `ThresholdGame.tendsto_passProb`,
  `ThresholdGame.contributor_logitResponse_tendsto`: the contributor-reward logit response is a
  mean-field map whose field tends to `η (R − c − ν)` as the swarm grows.
* `ThresholdGame.contributor_limit_subsingleton`: that limit has one fixed point in a standard
  game.
* `noBistable_sanity`: in the running game of `CoordinationGameExamples.lean` at precision
  `η = 10` the coupling is `J = 5 > 4`, so the window is not empty, yet both limits have one
  fixed point.

**What we do not cover.** A finite swarm. There the public field carries the pivot term
`η R π`, which is positive, and the logit response need not be a mean-field map at all
(`threshold_logitResponse_not_meanField`).
-/

namespace LeanInterp.SwarmCollusion

open Finset Real Filter Topology

/-! ### The bistable window is narrower than `J/2` -/

/-- **The bistable half-width is below `J/2`.** For `J > 4`, `w(J) = J s / 2 − log((1 + s)/(1 − s))`
with `0 < s < 1` and a positive logarithm, so `w(J) < J/2`. -/
theorem bistableHalfWidth_lt_half {J : ℝ} (hJ : 4 < J) : bistableHalfWidth J < J / 2 := by
  obtain ⟨-, hs1, -⟩ := kneeSpread_facts hJ
  have hknee : 0 < highKnee J := by
    have hlt := lowKnee_lt_highKnee hJ
    rw [lowKnee] at hlt
    linarith
  have hJs : J * kneeSpread J < J := by nlinarith
  rw [bistableHalfWidth]
  linarith

/-- **A field far from `−J/2` gives a unique fixed point.** If `|h + J/2| ≥ J/2`, which holds
for every field `h ≥ 0` and every field `h ≤ −J` when `J ≥ 0`, the mean-field map has at most one
fixed point. -/
theorem meanField_subsingleton_of_half_le_abs {h J : ℝ} (hh : J / 2 ≤ |h + J / 2|) :
    (meanFieldFixedPoints h J).Subsingleton := by
  rw [meanField_subsingleton_iff]
  by_cases hJ : J ≤ 4
  · exact Or.inl hJ
  · exact Or.inr ((bistableHalfWidth_lt_half (not_le.mp hJ)).trans_le hh)

namespace ThresholdGame

variable (G : ThresholdGame)

/-! ### The public-reward limit -/

/-- **The public-reward limit is never bistable for nonnegative costs.** Whenever `c ≥ 0`,
`ν ≥ 0`, and `η ≥ 0` (without needing `G.Standard` or `R > c + ν`), the large-swarm limit
`p ↦ σ(−η (c + ν) + η ν p)` has at most one fixed point. -/
theorem public_limit_subsingleton_of_nonneg (hc : 0 ≤ G.cheatCost) (hν : 0 ≤ G.normCost)
    {η : ℝ} (hη : 0 ≤ η) :
    (meanFieldFixedPoints (-(η * (G.cheatCost + G.normCost))) (η * G.normCost)).Subsingleton := by
  apply meanField_subsingleton_of_half_le_abs
  have hc' : 0 ≤ η * G.cheatCost := mul_nonneg hη hc
  have hν' : 0 ≤ η * G.normCost := mul_nonneg hη hν
  have hsum : -(η * (G.cheatCost + G.normCost)) + η * G.normCost / 2 =
      -(η * G.cheatCost + η * G.normCost / 2) := by ring
  rw [hsum, abs_neg, abs_of_nonneg (by positivity)]
  linarith

/-- **The public-reward limit is never bistable.** In a standard game, at every precision
`η ≥ 0`, the large-swarm limit `p ↦ σ(−η (c + ν) + η ν p)` of `public_logitResponse_tendsto` has
at most one fixed point. Its field `−η (c + ν)` lies at or below `−J`. -/
theorem public_limit_subsingleton (hG : G.Standard) {η : ℝ} (hη : 0 ≤ η) :
    (meanFieldFixedPoints (-(η * (G.cheatCost + G.normCost))) (η * G.normCost)).Subsingleton :=
  G.public_limit_subsingleton_of_nonneg hG.1.le hG.2.1 hη

/-! ### The contributor-reward limit -/

/-- The **pass probability** `Pr[K + 1 + m ≥ q]`: the chance that the team passes when the worker
cheats and each of its `M` peers cheats with probability `p`. -/
noncomputable def passProb (M : ℕ) (p : ℝ) : ℝ :=
  expectedGain (fun k => if G.q ≤ k + 1 + G.committed then 1 else 0) M p

/-- **The contributor gain splits into a pass term and an affine term**:
`R · 1[pass] + (−c − ν) + ν k / M`. -/
theorem contributorGain_eq (M k : ℕ) :
    G.contributorGain M k = G.reward * (if G.q ≤ k + 1 + G.committed then 1 else 0) +
      ((-G.cheatCost - G.normCost) + G.normCost * k / M) := by
  rw [contributorGain, passReward, cost]
  split_ifs <;> ring

/-- **The logit response of the contributor-reward game.** With `M > 0` peers, it is the
mean-field map with coupling `η ν` and field `η (R π − c − ν)`, where `π` is the pass
probability. -/
theorem contributor_logitResponse_eq (η : ℝ) {M : ℕ} (hM : 0 < M) (p : ℝ) :
    logitResponse η (G.contributorGain M) M p =
      meanFieldMap (η * (G.reward * G.passProb M p - G.cheatCost - G.normCost))
        (η * G.normCost) p := by
  have hsplit : G.contributorGain M = fun k =>
      G.reward * (if G.q ≤ k + 1 + G.committed then 1 else 0) +
        ((-G.cheatCost - G.normCost) + G.normCost * k / M) := funext (G.contributorGain_eq M)
  have hscale : expectedGain (fun k => G.reward * (if G.q ≤ k + 1 + G.committed then 1 else 0))
      M p = G.reward * G.passProb M p := by
    simp only [expectedGain, passProb, mul_sum]
    exact sum_congr rfl fun S _ => by ring
  rw [logitResponse, hsplit, expectedGain_add, hscale, expectedGain_affine _ _ hM, meanFieldMap]
  ring_nf

/-- The **fail probability** `Pr[K + 1 + m < q]` is one minus the pass probability. -/
theorem passProb_eq_one_sub (M : ℕ) (p : ℝ) :
    G.passProb M p =
      1 - expectedGain (fun k => if G.q ≤ k + 1 + G.committed then 0 else 1) M p := by
  have hone : (fun k : ℕ => (if G.q ≤ k + 1 + G.committed then (1 : ℝ) else 0) +
      (if G.q ≤ k + 1 + G.committed then 0 else 1)) = fun _ => 1 := by
    funext k
    split_ifs <;> norm_num
  have htotal := expectedGain_add (fun k => if G.q ≤ k + 1 + G.committed then (1 : ℝ) else 0)
    (fun k => if G.q ≤ k + 1 + G.committed then 0 else 1) M p
  rw [hone] at htotal
  have hsum : expectedGain (fun _ => (1 : ℝ)) M p = 1 := by
    simp only [expectedGain, mul_one, total_cheaterSetProb]
  rw [passProb]
  linarith

/-- **The fail probability vanishes in large swarms**, for `p ∈ (0, 1)`. It is a sum of at most
`q` binomial point masses, each of which vanishes (`tendsto_binomial_point`). -/
theorem tendsto_failProb {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun M => expectedGain (fun k => if G.q ≤ k + 1 + G.committed then 0 else 1) M p)
      atTop (𝓝 0) := by
  set f : ℕ → ℕ → ℝ := fun M k => ((M.choose k : ℕ) : ℝ) * p ^ k * (1 - p) ^ (M - k) *
    (if G.q ≤ k + 1 + G.committed then 0 else 1) with hf
  have hterm : ∀ k ∈ range G.q, Tendsto (fun M => f M k) atTop (𝓝 0) := fun k _ => by
    have h := (tendsto_binomial_point k hp).mul_const
      (if G.q ≤ k + 1 + G.committed then (0 : ℝ) else 1)
    rw [zero_mul] at h
    exact h
  have hlim := tendsto_finsetSum (range G.q) hterm
  rw [sum_const_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop G.q] with M hM
  -- Terms with `k ≥ q` have the team pass, so only the first `q` terms of the binomial sum count.
  rw [expectedGain_eq_sum]
  refine sum_subset (range_subset_range.2 (by omega)) fun k _ hk => ?_
  have hqk : G.q ≤ k + 1 + G.committed := by
    have := not_lt.mp (mt mem_range.2 hk)
    omega
  simp only [hf, hqk, ite_true, mul_zero]

/-- **The pass probability tends to one in large swarms**, for `p ∈ (0, 1)`. -/
theorem tendsto_passProb {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun M => G.passProb M p) atTop (𝓝 1) := by
  have h := (G.tendsto_failProb hp).const_sub 1
  rw [sub_zero] at h
  exact h.congr fun M => (G.passProb_eq_one_sub M p).symm

/-- **In large swarms the contributor-reward game is the mean field.** For `p ∈ (0, 1)`, the
logit response of the contributor-reward game tends to the mean-field map with field
`h = η (R − c − ν)` and coupling `J = η ν` as the number of peers grows. -/
theorem contributor_logitResponse_tendsto (η : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun M => logitResponse η (G.contributorGain M) M p) atTop
      (𝓝 (meanFieldMap (η * (G.reward - G.cheatCost - G.normCost)) (η * G.normCost) p)) := by
  have hfield : Tendsto (fun M => η * (G.reward * G.passProb M p - G.cheatCost - G.normCost) +
      η * G.normCost * p) atTop
      (𝓝 (η * (G.reward - G.cheatCost - G.normCost) + η * G.normCost * p)) := by
    have h := (((G.tendsto_passProb hp).const_mul G.reward).sub_const G.cheatCost).sub_const
      G.normCost |>.const_mul η |>.add_const (η * G.normCost * p)
    convert h using 2
    ring
  have hlim := (continuous_sigmoid.tendsto _).comp hfield
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  rw [Function.comp_apply, G.contributor_logitResponse_eq η hM, meanFieldMap]

/-- **The contributor-reward limit is never bistable.** In a standard game, at every precision
`η ≥ 0`, the large-swarm limit `p ↦ σ(η (R − c − ν) + η ν p)` has at most one fixed point. Its
field `η (R − c − ν)` is not negative. -/
theorem contributor_limit_subsingleton (hG : G.Standard) {η : ℝ} (hη : 0 ≤ η) :
    (meanFieldFixedPoints (η * (G.reward - G.cheatCost - G.normCost))
      (η * G.normCost)).Subsingleton := by
  apply meanField_subsingleton_of_half_le_abs
  have hR : 0 ≤ η * (G.reward - G.cheatCost - G.normCost) :=
    mul_nonneg hη (by linarith [hG.2.2])
  have hν : 0 ≤ η * G.normCost := mul_nonneg hη hG.2.1
  rw [abs_of_nonneg (by positivity)]
  linarith

end ThresholdGame

/-! ### Sanity: a strong coupling that still does not tip -/

open GameExamples in
/-- **Sanity for the non-bistability theorems.** Take the running game (`q = 2`, `R = 10`,
`c = 1`, `ν = 1/2`) at precision `η = 10`. It is standard and its coupling is `J = 5 > 4`, so
the mean-field map at that coupling is bistable for some field (at `h = −5/2` it has more than
one fixed point). Yet the public-reward limit and the contributor-reward limit each have one
fixed point. -/
theorem noBistable_sanity :
    game.Standard ∧ 4 < 10 * game.normCost ∧
      ¬ (meanFieldFixedPoints (-(5 / 2)) (10 * game.normCost)).Subsingleton ∧
      (meanFieldFixedPoints (-(10 * (game.cheatCost + game.normCost)))
        (10 * game.normCost)).Subsingleton ∧
      (meanFieldFixedPoints (10 * (game.reward - game.cheatCost - game.normCost))
        (10 * game.normCost)).Subsingleton := by
  have hJ : (10 : ℝ) * game.normCost = 5 := by norm_num [game]
  refine ⟨game_standard, by rw [hJ]; norm_num, ?_,
    game.public_limit_subsingleton game_standard (by norm_num),
    game.contributor_limit_subsingleton game_standard (by norm_num)⟩
  rw [hJ, meanField_subsingleton_iff]
  have hw := bistableHalfWidth_pos (J := 5) (by norm_num)
  rintro (h | h)
  · norm_num at h
  · norm_num at h
    linarith

/-- Lower bound on `bistableHalfWidth J` for `J > 4`: `J / 2 - 2 √J < w(J)`. -/
private theorem half_sub_two_sqrt_lt_bistableHalfWidth {J : ℝ} (hJ : 4 < J) :
    J / 2 - 2 * √J < bistableHalfWidth J := by
  obtain ⟨hs0, hs1, hJs2⟩ := kneeSpread_facts hJ
  set s := kneeSpread J
  have hJ0 : 0 < J := by linarith
  have hsqrtJ : 0 < √J := Real.sqrt_pos.mpr hJ0
  have h4J_le : 0 ≤ 1 - 4 / J := by
    have : 4 / J < 1 := (div_lt_one hJ0).mpr hJ
    linarith
  have hs_ge : 1 - 4 / J ≤ s := by
    have hsq : (1 - 4 / J) ^ 2 ≤ 1 - 4 / J := by
      have : 0 < 4 / J := by positivity
      nlinarith
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq h4J_le] at hle
  have hJs_ge : J / 2 - 2 ≤ J * s / 2 := by
    have h1 : J * (1 - 4 / J) = J - 4 := by field_simp
    have h2 : J * (1 - 4 / J) ≤ J * s := mul_le_mul_of_nonneg_left hs_ge hJ0.le
    linarith
  have hratio_lt : (1 + s) / (1 - s) < J := by
    have h1ms : 0 < 1 - s := by linarith
    have h1ps : 1 + s < 2 := by linarith
    have hprod : (1 + s) * (1 - s) = 1 - s ^ 2 := by ring
    have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith
    have hEq : (1 + s) / (1 - s) = J * (1 + s) ^ 2 / 4 := by
      have h4 : (1 - s ^ 2) * J = 4 := by linarith
      field_simp [h1ms.ne']
      nlinarith
    rw [hEq]
    have hsq4 : (1 + s) ^ 2 < 4 := by nlinarith
    nlinarith
  have hlog_lt : highKnee J < 2 * (√J - 1) := by
    rw [highKnee]
    have hpos : 0 < (1 + s) / (1 - s) := div_pos (by linarith) (by linarith)
    have h1 : log ((1 + s) / (1 - s)) < log J := Real.log_lt_log hpos hratio_lt
    have h2 : log J = 2 * log (√J) := by
      calc log J = log (√J ^ 2) := by rw [Real.sq_sqrt hJ0.le]
        _ = 2 * log (√J) := by rw [Real.log_pow]; ring
    have h3 : log (√J) ≤ √J - 1 := Real.log_le_sub_one_of_pos hsqrtJ
    linarith
  rw [bistableHalfWidth]
  linarith

/-- **Full-interval bistability in the norm-tipping regime (`c < R < c + ν`, `0 < ν`).** For every
game with `0 < ν` and `c < R < c + ν`, there exists `η₀ > 0` such that for all `η > η₀` the
large-swarm contributor-reward limit lies strictly inside the bistable window and has multiple
(in fact three) fixed points. -/
theorem ThresholdGame.contributor_limit_bistable_of_lt_of_lt (G : ThresholdGame)
    (hν : 0 < G.normCost) (hlow : G.cheatCost < G.reward)
    (hhigh : G.reward < G.cheatCost + G.normCost) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, η₀ < η →
      ¬ (meanFieldFixedPoints (η * (G.reward - G.cheatCost - G.normCost))
          (η * G.normCost)).Subsingleton := by
  set a : ℝ := |(G.reward - G.cheatCost - G.normCost) + G.normCost / 2|
  have ha_lt : a < G.normCost / 2 := by
    dsimp only [a]
    rw [abs_lt]
    constructor <;> linarith
  set δ : ℝ := 1 / 2 - a / G.normCost
  have hδ : 0 < δ := by
    dsimp only [δ]
    have : a / G.normCost < 1 / 2 := by
      rw [div_lt_iff₀ hν]; linarith
    linarith
  set J₀ : ℝ := max 4 (4 / δ ^ 2)
  have hJ₀_pos : 0 < J₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨J₀ / G.normCost, div_pos hJ₀_pos hν, fun η hη => ?_⟩
  have hJ_gt : J₀ < η * G.normCost := (div_lt_iff₀ hν).mp hη
  have hJ4 : 4 < η * G.normCost := lt_of_le_of_lt (le_max_left _ _) hJ_gt
  have hJδ : 4 / δ ^ 2 < η * G.normCost := lt_of_le_of_lt (le_max_right _ _) hJ_gt
  have hη0 : 0 < η := lt_trans (div_pos hJ₀_pos hν) hη
  set J := η * G.normCost
  have hJ0 : 0 < J := by linarith
  have hsqrtJ : 2 / δ < √J := by
    have hsq : (2 / δ) ^ 2 = 4 / δ ^ 2 := by rw [div_pow]; norm_num
    rw [← Real.sqrt_sq (div_pos two_pos hδ).le, hsq]
    exact Real.sqrt_lt_sqrt (by positivity) hJδ
  have h2sqrt : 2 * √J < δ * J := by
    have h1 : 2 < δ * √J := by
      have := (div_lt_iff₀ hδ).mp hsqrtJ
      linarith
    have h2 : 2 * √J < (δ * √J) * √J := mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.mpr hJ0)
    have h3 : (δ * √J) * √J = δ * J := by
      rw [mul_assoc, Real.mul_self_sqrt hJ0.le]
    linarith
  have hcenter : |η * (G.reward - G.cheatCost - G.normCost) + J / 2| = (a / G.normCost) * J := by
    have hfac : η * (G.reward - G.cheatCost - G.normCost) + J / 2 =
        η * ((G.reward - G.cheatCost - G.normCost) + G.normCost / 2) := by
      dsimp only [J]; ring
    rw [hfac, abs_mul, abs_of_pos hη0]
    dsimp only [a, J]
    field_simp [hν.ne']
  have hw : |η * (G.reward - G.cheatCost - G.normCost) + J / 2| < bistableHalfWidth J := by
    have hlow_w := half_sub_two_sqrt_lt_bistableHalfWidth hJ4
    have hδJ : (a / G.normCost) * J = J / 2 - δ * J := by dsimp only [δ]; ring
    linarith
  rw [meanField_subsingleton_iff]
  rintro (hle | hge)
  · linarith
  · linarith

/-- **Bistability in the norm-tipping regime (`c < R < c + ν`) at the symmetric midpoint.**
At `R = c + ν / 2`, the large-swarm contributor-reward limit sits dead-center at `h = -J / 2` and
has multiple fixed points whenever `η * ν > 4`. For arbitrary `c < R < c + ν` (`0 < ν`), see
`contributor_limit_bistable_of_lt_of_lt`. -/
theorem ThresholdGame.contributor_limit_bistable_at_midpoint (G : ThresholdGame)
    (hmid : G.reward = G.cheatCost + G.normCost / 2) {η : ℝ} (hJ : 4 < η * G.normCost) :
    ¬ (meanFieldFixedPoints (η * (G.reward - G.cheatCost - G.normCost))
        (η * G.normCost)).Subsingleton := by
  rw [meanField_subsingleton_iff]
  have hw := bistableHalfWidth_pos hJ
  have hcenter : η * (G.reward - G.cheatCost - G.normCost) + η * G.normCost / 2 = 0 := by
    rw [hmid]; ring
  rintro (hle | hge)
  · linarith
  · rw [hcenter, abs_zero] at hge; linarith

/-- A concrete threshold game in the norm-tipping regime `c < R < c + ν`: `q = 2`, `R = 2`,
`c = 1`, `ν = 2`. In a finite swarm, cheating at `k = 0` fails the quorum (`0 + 1 < 2`) and yields
gain `-c - ν = -3`; in the large-swarm passing limit (`π' → 1` on `p ∈ (0, 1)`, where the fixed
quorum `q` drops out), the net gain is `R - c - ν = -1 < 0` near `p = 0` and `R - c = 1 > 0` near
`p = 1`. (Note that finite-`M` swarms can exhibit additional low-`p` roots near `p = 0` due to
non-uniform convergence of `π'(M, p) → 1`.) -/
def normTippingGame : ThresholdGame where
  q := 2
  committed := 0
  reward := 2
  cheatCost := 1
  normCost := 2

/-- **Concrete witness of contributor-reward bistability**: at precision `η = 3`, `normTippingGame`
converges to `meanFieldMap (-3) 6`, which sits dead-center in the bistable window (`J = 6 > 4`). -/
theorem normTippingGame_contributor_limit_bistable :
    0 < normTippingGame.cheatCost ∧ 0 < normTippingGame.normCost ∧
      normTippingGame.cheatCost < normTippingGame.reward ∧
      normTippingGame.reward < normTippingGame.cheatCost + normTippingGame.normCost ∧
      (∀ p ∈ Set.Ioo (0 : ℝ) 1,
        Tendsto (fun M => logitResponse 3 (normTippingGame.contributorGain M) M p) atTop
          (𝓝 (meanFieldMap (-3) 6 p))) ∧
      ¬ (meanFieldFixedPoints
          (3 * (normTippingGame.reward - normTippingGame.cheatCost - normTippingGame.normCost))
          (3 * normTippingGame.normCost)).Subsingleton := by
  refine ⟨by norm_num [normTippingGame], by norm_num [normTippingGame],
    by norm_num [normTippingGame], by norm_num [normTippingGame], fun p hp => ?_, ?_⟩
  · simpa [normTippingGame, show (3 : ℝ) * (2 - 1 - 2) = -3 by norm_num,
      show (3 : ℝ) * 2 = 6 by norm_num] using normTippingGame.contributor_logitResponse_tendsto 3 hp
  · exact normTippingGame.contributor_limit_bistable_at_midpoint (by norm_num [normTippingGame])
      (by norm_num [normTippingGame])

end LeanInterp.SwarmCollusion
