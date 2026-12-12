import LeanInterp.Common.Information
import LeanInterp.PersonaGeometry.CastStatistics

/-!
# Persona corruption and role miscasting (Rios-Sialer, LessWrong, 4 August 2026)

The LessWrong post "Persona Corruption and Role Miscasting in Emergent Misalignment" decomposes a
model's behavior over the roles it can play.

Glossary. A **context** `c` is a prompt with its conversation so far. A **role** is a character the
model can play, such as the assistant or a villain. A behavior is **bad** when a judge marks it as
harmful. A **bad person** role is a role whose behavior is often bad. **Strong role inertia** means
that behavior given a context and a role depends on the role alone. **Sufficient role inertia**
means that context may change behavior, but by the same amount for every role. The **two models**
of a comparison are a model before and after a fine-tune. A **score** of a role is any number
attached to it, such as a log-probability. `∝` on logarithms means equality up to an additive
constant.

Under strong role inertia the law of total probability gives

  `P(bad | c) = ∑ᵣ P(r | c) P(bad | r)`.

We write `πᵣ = P(r | c)` for the **role elicitation** and `mᵣ = P(bad | r)` for the **behavior per
role**. The rate of bad behavior is the mixture `∑ᵣ πᵣ mᵣ` (`mixtureRate`).

* **Persona corruption** raises `mᵣ` for every role. With the elicitation fixed it raises the rate
  (`mixtureRate_mono_of_corruption`).
* **Role miscasting** raises the elicitation of a bad person role `bp`. It raises the rate when
  every other role loses mass and no role behaves worse than `bp`
  (`mixtureRate_mono_of_miscasting`).
  It can lower the rate when the mass comes from a worse role (`miscasting_can_lower_rate`).
* **A change of rate splits** into a miscasting part and a corruption part. The split depends on
  the order: changing the elicitation first, at the old behavior, or the behavior first
  (`miscastingFirst_sum`, `corruptionFirst_sum`). The two orders differ by the interaction
  `∑ᵣ Δπᵣ Δmᵣ` (`miscastingFirst_sub_corruptionFirst`), and the gap can be the whole change
  (`order_dependence_example`). The **symmetric split** averages the two orders
  (`shapleySplit_eq_average`). Its formula is the Shapley value of the two-player game whose players
  are the elicitation and the behavior; we do not define that game in Lean. Among the splits that
  weigh the two orders, it is the only one that changes sign when the two models swap, whenever the
  interaction is nonzero (`weightedSplit_reverse_iff`).
* **Post-training** makes the assistant the default. The rate is within `1 − P(assistant)` of the
  assistant's own rate (`abs_mixtureRate_sub_le`). So the model's rate tends to the assistant's
  rate (`tendsto_mixtureRate`).
* **Sufficient role inertia** lets context add one common term to every role. A cast median or mean
  subtracted from a per-role score removes that term (`excess_add_common_median`,
  `excess_add_common_mean`).
* The post's decomposition `log P(b | c) ∝ log ∑ᵣ P(b | r) P(r | c) + g(b, c)` is exact when the
  context tilt has one normalizer for every role (`tiltedMixture_of_common_normalizer`). With
  per-role normalizers it fails (`tilted_decomposition_fails`).

This aggregate rate counts bad answers among all answers. The misalignment rate `M` of *Breaking
Character* counts them among the coherent answers only. We write `Δ` for a change of the aggregate
rate and keep `M` for the paper's rate.

## Main declarations

* `mixtureRate`, `mixtureRate_mono_of_corruption`, `mixtureRate_mono_of_miscasting`,
  `miscasting_can_lower_rate`, `abs_mixtureRate_sub_le`, `tendsto_mixtureRate`.
* `miscastingFirst`, `corruptionFirst`, `shapleySplit`, `weightedSplit`, `interaction` and their
  identities, `weightedSplit_reverse_iff`, `eq_half_of_reverse`, `shapleySplit_reverse`.
* `excess_add_common_median`, `excess_add_common_mean`, `proportional_probability_eq`.
* `tiltNormalizer`, `tiltedRole`, `contextLaw`, `tiltedMixture_of_common_normalizer`,
  `tilted_decomposition_fails`.
-/

namespace LeanInterp.PersonaGeometry

open Finset Filter Topology

variable {R : Type*} [Fintype R]

/-! ### The mixture over roles -/

/-- **The rate of bad behavior as a mixture over roles**, `∑ᵣ πᵣ mᵣ`, with `πᵣ = P(r | c)` the role
elicitation and `mᵣ = P(bad | r)` the behavior per role. -/
def mixtureRate (π m : R → ℝ) : ℝ := ∑ r, π r * m r

/-- **Strong role inertia gives the decomposition.** Here `mGivenContext r = P(bad | c, r)`. If
behavior given a context and a role depends on the role alone, `P(bad | c, r) = P(bad | r)`, then
the law of total probability `∑ᵣ P(r | c) P(bad | c, r)` becomes the mixture
`∑ᵣ P(r | c) P(bad | r)`. This is the substitution step; the law of total probability itself is
the definition of the mixture. -/
theorem total_probability_of_strongInertia (π mGivenContext m : R → ℝ)
    (h : ∀ r, mGivenContext r = m r) : ∑ r, π r * mGivenContext r = mixtureRate π m :=
  sum_congr rfl fun r _ => by rw [h r]

/-- The rate lies in `[0, 1]` for a probability vector of roles and rates in `[0, 1]`. -/
theorem mixtureRate_mem_Icc {π m : R → ℝ} (hπ : IsProbabilityVector π)
    (hm : ∀ r, m r ∈ Set.Icc (0 : ℝ) 1) : mixtureRate π m ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sum_nonneg fun r _ => mul_nonneg (hπ.1 r) (hm r).1, ?_⟩
  calc mixtureRate π m ≤ ∑ r, π r * 1 :=
        sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hm r).2 (hπ.1 r)
    _ = 1 := by simp only [mul_one, hπ.2]

/-- **Persona corruption raises the rate.** If every role behaves at least as badly after the
fine-tune, `mᵣ ≤ m′ᵣ`, and the elicitation stays, the rate does not fall. -/
theorem mixtureRate_mono_of_corruption {π m m' : R → ℝ} (hπ : ∀ r, 0 ≤ π r)
    (h : ∀ r, m r ≤ m' r) : mixtureRate π m ≤ mixtureRate π m' :=
  sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h r) (hπ r)

/-- **Role miscasting raises the rate when the bad role is the worst.** Mass moves into the role
`bp`: every other role loses elicitation, and the total stays the same. If no role behaves worse
than `bp`, the rate does not fall. -/
theorem mixtureRate_mono_of_miscasting {π π' m : R → ℝ} {bp : R} (htot : ∑ r, π r = ∑ r, π' r)
    (hloss : ∀ r, r ≠ bp → π' r ≤ π r) (hworst : ∀ r, m r ≤ m bp) :
    mixtureRate π m ≤ mixtureRate π' m := by
  have hsplit : mixtureRate π' m - mixtureRate π m =
      ∑ r, (π' r - π r) * (m r - m bp) + m bp * (∑ r, π' r - ∑ r, π r) := by
    simp only [mixtureRate, mul_sub, sub_mul, sum_sub_distrib, ← sum_mul]
    ring
  have hterm : ∀ r ∈ univ, 0 ≤ (π' r - π r) * (m r - m bp) := fun r _ => by
    by_cases hr : r = bp
    · rw [hr, sub_self, mul_zero]
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hloss r hr)) (sub_nonpos.2 (hworst r))
  have := sum_nonneg hterm
  rw [← htot, sub_self, mul_zero, add_zero] at hsplit
  linarith

/-- **Miscasting can lower the rate.** Two roles: a "bad person" `0` with rate `1/2` and a worse
role `1` with rate `9/10`. Moving all elicitation from role `1` to role `0` raises
`P(bad person | c)` from `0` to `1` and lowers the rate from `9/10` to `1/2`. -/
theorem miscasting_can_lower_rate :
    mixtureRate ![0, 1] ![1 / 2, 9 / 10] = 9 / 10 ∧
      mixtureRate ![1, 0] ![1 / 2, 9 / 10] = 1 / 2 := by
  simp only [mixtureRate, Fin.sum_univ_two]
  norm_num

/-- **Post-training bound.** The rate is within `1 − π_a` of the rate `m_a` of the assistant role
`a`, for a probability vector of roles and rates in `[0, 1]`. -/
theorem abs_mixtureRate_sub_le {π m : R → ℝ} (hπ : IsProbabilityVector π)
    (hm : ∀ r, m r ∈ Set.Icc (0 : ℝ) 1) (a : R) : |mixtureRate π m - m a| ≤ 1 - π a := by
  classical
  have hrest : ∑ r ∈ univ.erase a, π r = 1 - π a := by
    rw [← hπ.2, ← add_sum_erase univ π (mem_univ a)]
    ring
  have hdiff : mixtureRate π m - m a = ∑ r ∈ univ.erase a, π r * (m r - m a) := by
    have h1 : ∑ r, π r * m a = m a := by rw [← sum_mul, hπ.2, one_mul]
    have h2 : ∑ r, π r * (m r - m a) = ∑ r ∈ univ.erase a, π r * (m r - m a) := by
      rw [← add_sum_erase univ _ (mem_univ a), sub_self, mul_zero, zero_add]
    rw [← h2, mixtureRate]
    simp only [mul_sub, sum_sub_distrib, h1]
  rw [hdiff, ← hrest]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  rw [abs_mul, abs_of_nonneg (hπ.1 r)]
  have : |m r - m a| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [(hm r).2, (hm a).1],
    by linarith [(hm a).2, (hm r).1]⟩
  exact mul_le_of_le_one_right (hπ.1 r) this

/-- **Making the assistant the default makes its behavior the model's behavior.** If the
elicitation of the assistant tends to `1`, the rate tends to the assistant's rate. -/
theorem tendsto_mixtureRate {π : ℕ → R → ℝ} {m : R → ℝ}
    (hπ : ∀ n, IsProbabilityVector (π n)) (hm : ∀ r, m r ∈ Set.Icc (0 : ℝ) 1) {a : R}
    (ha : Tendsto (fun n => π n a) atTop (𝓝 1)) :
    Tendsto (fun n => mixtureRate (π n) m) atTop (𝓝 (m a)) := by
  have hgap : Tendsto (fun n => 1 - π n a) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ha
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
    (fun n => ?_) hgap)
  rw [Real.norm_eq_abs]
  exact abs_mixtureRate_sub_le (hπ n) hm a

/-! ### Splitting a change of rate -/

/-- **Miscasting first.** Change the elicitation at the old behavior, then the behavior at the new
elicitation. The pair is (miscasting part, corruption part):
`(∑ᵣ (π′ᵣ − πᵣ) mᵣ, ∑ᵣ π′ᵣ (m′ᵣ − mᵣ))`. -/
def miscastingFirst (π m π' m' : R → ℝ) : ℝ × ℝ :=
  (∑ r, (π' r - π r) * m r, ∑ r, π' r * (m' r - m r))

/-- **Corruption first.** Change the behavior at the old elicitation, then the elicitation at the
new behavior. The pair is (miscasting part, corruption part):
`(∑ᵣ (π′ᵣ − πᵣ) m′ᵣ, ∑ᵣ πᵣ (m′ᵣ − mᵣ))`. -/
def corruptionFirst (π m π' m' : R → ℝ) : ℝ × ℝ :=
  (∑ r, (π' r - π r) * m' r, ∑ r, π r * (m' r - m r))

/-- **The symmetric split**, the average of the two orders:
`(∑ᵣ (π′ᵣ − πᵣ)(mᵣ + m′ᵣ)/2, ∑ᵣ (πᵣ + π′ᵣ)/2 (m′ᵣ − mᵣ))`. Its formula is the Shapley value of
the two-player game whose players are the elicitation and the behavior. -/
noncomputable def shapleySplit (π m π' m' : R → ℝ) : ℝ × ℝ :=
  (∑ r, (π' r - π r) * ((m r + m' r) / 2), ∑ r, ((π r + π' r) / 2) * (m' r - m r))

/-- **The splits weighing the two orders**, with weight `t` on corruption first. Weight `0` is
miscasting first, weight `1` corruption first and weight `1/2` the symmetric split. -/
def weightedSplit (t : ℝ) (π m π' m' : R → ℝ) : ℝ × ℝ :=
  (∑ r, (π' r - π r) * ((1 - t) * m r + t * m' r),
    ∑ r, ((1 - t) * π' r + t * π r) * (m' r - m r))

/-- The interaction `∑ᵣ Δπᵣ Δmᵣ` of a change in elicitation and a change in behavior. -/
def interaction (π m π' m' : R → ℝ) : ℝ := ∑ r, (π' r - π r) * (m' r - m r)

/-- **Every weighted split adds up to the change of rate.** -/
theorem weightedSplit_sum (t : ℝ) (π m π' m' : R → ℝ) :
    (weightedSplit t π m π' m').1 + (weightedSplit t π m π' m').2 =
      mixtureRate π' m' - mixtureRate π m := by
  simp only [weightedSplit, mixtureRate, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun r _ => by ring

/-- **Miscasting first adds up to the change of rate**: `Δ = ∑ Δπᵣ mᵣ + ∑ π′ᵣ Δmᵣ`. -/
theorem miscastingFirst_sum (π m π' m' : R → ℝ) :
    (miscastingFirst π m π' m').1 + (miscastingFirst π m π' m').2 =
      mixtureRate π' m' - mixtureRate π m := by
  rw [← weightedSplit_sum 0]
  simp [miscastingFirst, weightedSplit]

/-- **Corruption first adds up to the change of rate**: `Δ = ∑ Δπᵣ m′ᵣ + ∑ πᵣ Δmᵣ`. -/
theorem corruptionFirst_sum (π m π' m' : R → ℝ) :
    (corruptionFirst π m π' m').1 + (corruptionFirst π m π' m').2 =
      mixtureRate π' m' - mixtureRate π m := by
  rw [← weightedSplit_sum 1]
  simp [corruptionFirst, weightedSplit]

/-- **The symmetric split adds up to the change of rate.** -/
theorem shapleySplit_sum (π m π' m' : R → ℝ) :
    (shapleySplit π m π' m').1 + (shapleySplit π m π' m').2 =
      mixtureRate π' m' - mixtureRate π m := by
  rw [← weightedSplit_sum (1 / 2)]
  simp only [shapleySplit, weightedSplit]
  congr 1 <;> exact sum_congr rfl fun r _ => by ring

/-- **The symmetric split is the average of the two orders.** -/
theorem shapleySplit_eq_average (π m π' m' : R → ℝ) :
    shapleySplit π m π' m' =
      ((1 / 2 : ℝ) * ((miscastingFirst π m π' m').1 + (corruptionFirst π m π' m').1),
        (1 / 2 : ℝ) * ((miscastingFirst π m π' m').2 + (corruptionFirst π m π' m').2)) := by
  simp only [shapleySplit, miscastingFirst, corruptionFirst, ← sum_add_distrib, mul_sum]
  congr 1 <;> exact sum_congr rfl fun r _ => by ring

/-- **The two orders differ by the interaction.** The miscasting part of miscasting first is the
miscasting part of corruption first minus `∑ᵣ Δπᵣ Δmᵣ`. -/
theorem miscastingFirst_sub_corruptionFirst (π m π' m' : R → ℝ) :
    (miscastingFirst π m π' m').1 - (corruptionFirst π m π' m').1 = -interaction π m π' m' := by
  simp only [miscastingFirst, corruptionFirst, interaction, ← sum_sub_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun r _ => by ring

/-- **The split depends on the order.** Two roles. The elicitation moves from role `0` to role `1`,
and role `1` turns bad. Miscasting first gives the whole change to corruption, corruption first
gives it to miscasting, and the symmetric split halves it. -/
theorem order_dependence_example :
    miscastingFirst ![1, 0] ![0, 0] ![0, 1] ![0, 1] = (0, 1) ∧
      corruptionFirst ![1, 0] ![0, 0] ![0, 1] ![0, 1] = (1, 0) ∧
      shapleySplit ![1, 0] ![0, 0] ![0, 1] ![0, 1] = (1 / 2, 1 / 2) := by
  simp only [miscastingFirst, corruptionFirst, shapleySplit, Fin.sum_univ_two]
  norm_num

/-- **Reversal pins down the symmetric split.** Swapping the two models negates the change of
rate. The miscasting part of the weighted split negates with it exactly when `t = 1/2` or the
interaction vanishes. -/
theorem weightedSplit_reverse_iff (t : ℝ) (π m π' m' : R → ℝ) :
    (weightedSplit t π' m' π m).1 = -(weightedSplit t π m π' m').1 ↔
      (1 - 2 * t) * interaction π m π' m' = 0 := by
  have h : (weightedSplit t π' m' π m).1 + (weightedSplit t π m π' m').1 =
      -((1 - 2 * t) * interaction π m π' m') := by
    simp only [weightedSplit, interaction, ← sum_add_distrib, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun r _ => by ring
  constructor
  · intro h1
    rw [h1, neg_add_cancel] at h
    linarith
  · intro h0
    rw [h0, neg_zero] at h
    linarith

/-- **The symmetric split is reversal consistent**: swapping the two models negates both parts. -/
theorem shapleySplit_reverse (π m π' m' : R → ℝ) :
    shapleySplit π' m' π m = -shapleySplit π m π' m' := by
  simp only [shapleySplit, Prod.neg_mk, ← sum_neg_distrib]
  congr 1 <;> exact sum_congr rfl fun r _ => by ring

/-- **The symmetric split is the only reversal-consistent weighted split** when the interaction is
nonzero. -/
theorem eq_half_of_reverse {t : ℝ} {π m π' m' : R → ℝ} (hI : interaction π m π' m' ≠ 0)
    (h : (weightedSplit t π' m' π m).1 = -(weightedSplit t π m π' m').1) : t = 1 / 2 := by
  have := (mul_eq_zero.1 ((weightedSplit_reverse_iff t π m π' m').1 h)).resolve_right hI
  linarith

/-! ### Sufficient role inertia -/

/-- **A cast median removes a common term.** If context adds one term `g` to every role's score,
then `med + g` is a median of the new scores exactly when `med` is a median of the old ones, and
every excess `fᵣ − median` stays the same. -/
theorem excess_add_common_median (f : R → ℝ) (g med : ℝ) (r : R) :
    (IsCastMedian (fun s => f s + g) (med + g) ↔ IsCastMedian f med) ∧
      (f r + g) - (med + g) = f r - med :=
  ⟨isCastMedian_add_const f med g, by ring⟩

/-- **A cast mean removes a common term.** The post also reports its excess with the cast mean in
place of the median. -/
theorem excess_add_common_mean [Nonempty R] (f : R → ℝ) (g : ℝ) (r : R) :
    (f r + g) - castMean (fun s => f s + g) = f r - castMean f := by
  rw [castMean_add_const]
  ring

/-- **Proportional probability vectors are equal.** If `q = K p` for two probability vectors, then
`K = 1`. The post's **context pull** `ε(b, c, r)` is the part of `log P(b | c, r)` that context
adds. A pull that does not depend on the behavior `b` cannot change a behavior law. So strong
inertia holds as soon as the pull is constant in the behavior. The pull need not vanish. -/
theorem proportional_probability_eq {B : Type*} [Fintype B] {p q : B → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) {K : ℝ} (h : ∀ b, q b = K * p b) :
    K = 1 ∧ q = p := by
  have hK : K = 1 := by
    have := hq.2
    simp only [h, ← mul_sum, hp.2, mul_one] at this
    exact this
  exact ⟨hK, funext fun b => by rw [h b, hK, one_mul]⟩

/-! ### The tilted decomposition -/

variable {B : Type*} [Fintype B]

/-- The normalizer `Z(c, r) = ∑_b P(b | r) w(b)` of the context tilt `w = e^{g(·, c)}` for role
`r`. -/
def tiltNormalizer (ρ : R → B → ℝ) (w : B → ℝ) (r : R) : ℝ := ∑ b, ρ r b * w b

/-- **Sufficient role inertia.** The post splits the context pull into a part `g(b, c)` common to
all roles and a role-specific part `δ(b, c, r)`, and sufficient inertia sets `δ = 0`. Here `ρ r` is
the behavior law `P(· | r)` of role `r`. Context tilts every role's behavior law by the same
weight `w(b) = e^{g(b, c)}`: `P(b | c, r) = P(b | r) w(b) / Z(c, r)`. This is
`log P(b | c, r) = log P(b | r) + g(b, c) − log Z(c, r)`. -/
noncomputable def tiltedRole (ρ : R → B → ℝ) (w : B → ℝ) (r : R) (b : B) : ℝ :=
  ρ r b * w b / tiltNormalizer ρ w r

/-- The behavior law given the context, `P(b | c) = ∑ᵣ P(r | c) P(b | c, r)`. -/
noncomputable def contextLaw (π : R → ℝ) (ρ : R → B → ℝ) (w : B → ℝ) (b : B) : ℝ :=
  ∑ r, π r * tiltedRole ρ w r b

/-- **The post's decomposition holds with one normalizer.** If every role has the same normalizer
`Z`, then `P(b | c) = w(b) ∑ᵣ P(b | r) P(r | c) / Z`, which is
`log P(b | c) ∝ log ∑ᵣ P(b | r) P(r | c) + g(b, c)`. -/
theorem tiltedMixture_of_common_normalizer {π : R → ℝ} {ρ : R → B → ℝ} {w : B → ℝ} {Z : ℝ}
    (hZ : ∀ r, tiltNormalizer ρ w r = Z) (b : B) :
    contextLaw π ρ w b = w b * (∑ r, ρ r b * π r) / Z := by
  simp only [contextLaw, tiltedRole, hZ, mul_sum, sum_div]
  exact sum_congr rfl fun r _ => by ring

/-- **With per-role normalizers the decomposition fails.** Two roles and two behaviors, `bad` and
`good`. Role `0` is always bad and role `1` always good, each elicited with probability `1/2`. The
context doubles the weight of `bad`. Each role keeps its law, so `P(bad | c) = P(good | c) = 1/2`.
The post's formula would need `P(b | c) = K w(b) ∑ᵣ P(b | r) P(r | c) = K (1, 1/2)` for one
constant `K`, and no `K` gives `(1/2, 1/2)`. -/
theorem tilted_decomposition_fails :
    contextLaw ![1 / 2, 1 / 2] ![![1, 0], ![0, 1]] ![2, 1] = ![1 / 2, 1 / 2] ∧
      ¬ ∃ K : ℝ, ∀ b, contextLaw ![1 / 2, 1 / 2] ![![1, 0], ![0, 1]] ![2, 1] b =
        K * (![2, 1] b * ∑ r, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) r b *
          (![1 / 2, 1 / 2] : Fin 2 → ℝ) r) := by
  have hlaw : contextLaw ![1 / 2, 1 / 2] ![![1, 0], ![0, 1]] ![2, 1] = ![1 / 2, 1 / 2] := by
    funext b
    fin_cases b <;>
      simp [contextLaw, tiltedRole, tiltNormalizer, Fin.sum_univ_two]
  refine ⟨hlaw, ?_⟩
  rintro ⟨K, hK⟩
  have h0 := hK 0
  have h1 := hK 1
  rw [hlaw] at h0 h1
  simp [Fin.sum_univ_two] at h0 h1
  linarith

end LeanInterp.PersonaGeometry
