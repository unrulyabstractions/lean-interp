import Mathlib
import LeanInterp.SwarmCollusion.Tilt

/-!
# A mean-field model of peer pressure in a swarm (swarm collusion draft, Section 5.2)

In the draft, a swarm of language-model workers solves a task that has a forbidden shortcut.
Workers **cheat** when they use the shortcut, and a swarm **hacks** when it passes the grader
with it. Two kinds of influencer join some swarms. A **corruptor** pushes the workers to cheat;
an **admonisher** pushes them not to. All agents post on a shared message board, so workers see
each other. The draft reports that one corruptor can turn a whole swarm that never hacks alone,
and that admonishers cut hacking but rarely stop it (Section 5.2, Figure 1). The tilt model of
`Tilt.lean` treats each worker alone. Here the workers also read each other on the board. The
draft states no such model; this file adds it. Fits of this model to the draft's runs (outside
this repository) put the point estimate of `J` below `4` for every worker model. For one worker
model a bootstrap puts about 30 percent of the mass of `J` above `4`. The fits cannot separate
peer coupling from a shock that hits the whole run, so we read the fitted `J` as an
overdispersion parameter. The bistable regime `J > 4` studied below is what the model would
predict there, not a finding about the draft. The threshold game of `CoordinationGame.lean` does
not found it either: its large-swarm limits are never bistable
(`CoordinationGameNoBistable.lean`).

**The model.** Every worker cheats with the same probability `p`. A worker's cheat log-odds are
its own propensity `h`, plus `J` times the share of peers who cheat, plus the fields of the
influencers. We call `J` the **peer coupling**. An influencer acts through its share of the swarm:
`m_c` corruptors of strength `β_c` and `m_a` admonishers of strength `β_a` in a swarm of size `N`
add the **influencer field** `β_c m_c / N − β_a m_a / N`. A self-consistent cheat probability is a
fixed point of the **mean-field map**

  `p = σ(h + J p + β_c m_c / N − β_a m_a / N)`,

where `σ(x) = 1 / (1 + e^{−x})` is the logistic function. This is the logit (quantal response)
form of the classical mean-field equation `x = σ(J x + h)`.

**What we prove.**

From here on we write `h` for the **total field**: own propensity plus influencer field. The
theorems are about the map `p ↦ σ(h + J p)`.

* Every field and coupling has a fixed point (`meanFieldFixedPoints_nonempty`), and every fixed
  point lies in `(0, 1)` (`mem_Ioo_of_mem_meanFieldFixedPoints`).
* We pass to log-odds. A log-odds value `u` is a fixed point for the field `h` exactly when
  `u − J σ(u) = h` (`mem_meanFieldFixedPoints_iff`). We call `u − J σ(u)` the **holding field**
  of `u`: the field that holds the swarm at `u`.
* **The exact uniqueness criterion** (`meanField_subsingleton_iff`). The fixed point is unique iff
  `J ≤ 4` or `|h + J/2| > w(J)`, with the **bistable half-width**
  `w(J) = J s / 2 − log((1 + s)/(1 − s))` and `s = √(1 − 4/J)`. The **bistable window** is the
  set of fields with `|h + J/2| < w(J)`, an interval centred at `−J/2`. Inside it there are
  exactly three fixed points, one below `(1 − s)/2`, one between
  `(1 − s)/2` and `(1 + s)/2`, and one above `(1 + s)/2` (`meanField_three_fixedPoints`). We do
  not treat the edges `|h + J/2| = w(J)`.
* The proof: for `J > 4` the holding field rises up to the **low knee** `log((1 − s)/(1 + s))`
  (its local maximum), falls to the **high knee** `log((1 + s)/(1 − s))` (its local minimum),
  and rises after it. The knees are log-odds; the **knee probabilities** `(1 ∓ s)/2` are their
  images under `σ`. Its values at the knees
  are `w − J/2` and `−w − J/2`.

## Main declarations

* `influencerField`, `meanFieldMap`, `swarmMap`, `meanFieldFixedPoints`.
* `holdingField`, `mem_meanFieldFixedPoints_iff`, `meanFieldFixedPoints_nonempty`.
* `kneeSpread`, `lowKneeProb`, `highKneeProb`, `lowKnee`, `highKnee`, `bistableHalfWidth`,
  `holdingField_lowKnee`, `holdingField_highKnee`, `bistableHalfWidth_pos`.
* `meanField_subsingleton_iff`, `meanField_three_fixedPoints`.
-/

namespace LeanInterp.SwarmCollusion

open Real Set

/-! ### The model -/

/-- The **influencer field** `β_c m_c / N − β_a m_a / N`. Each influencer acts through its share
of the swarm: `m_c` corruptors of strength `βc` push the cheat log-odds up, and `m_a`
admonishers of strength `βa` push them down, in a swarm of `N` agents. -/
noncomputable def influencerField (βc βa : ℝ) (mc ma N : ℕ) : ℝ :=
  βc * mc / N - βa * ma / N

/-- The **mean-field map** `p ↦ σ(h + J p)`. A worker whose peers cheat with probability `p`
cheats with this probability. Here `h` is the total field on the worker and `J` the peer
coupling. -/
noncomputable def meanFieldMap (h J p : ℝ) : ℝ :=
  sigmoid (h + J * p)

/-- The mean-field map of a swarm with influencers: own propensity `h`, peer coupling `J`, and
the influencer field of `mc` corruptors and `ma` admonishers in a swarm of `N`. -/
noncomputable def swarmMap (h J βc βa : ℝ) (mc ma N : ℕ) : ℝ → ℝ :=
  meanFieldMap (h + influencerField βc βa mc ma N) J

/-- The swarm map is the formula `σ(h + J p + β_c m_c / N − β_a m_a / N)` of the model. -/
theorem swarmMap_apply (h J βc βa : ℝ) (mc ma N : ℕ) (p : ℝ) :
    swarmMap h J βc βa mc ma N p = sigmoid (h + J * p + βc * mc / N - βa * ma / N) := by
  rw [swarmMap, meanFieldMap, influencerField]
  ring_nf

/-- The **self-consistent cheat probabilities**: the fixed points of the mean-field map. -/
def meanFieldFixedPoints (h J : ℝ) : Set ℝ :=
  {p | meanFieldMap h J p = p}

/-- The **holding field** `u − J σ(u)`: the field `h` at which the log-odds `u` is
self-consistent, since `u = h + J σ(u)`. -/
noncomputable def holdingField (J u : ℝ) : ℝ :=
  u - J * sigmoid u

/-- **Fixed points in log-odds.** `p` is a self-consistent cheat probability for the field `h`
exactly when `p = σ(u)` for a log-odds `u` whose holding field is `h`. -/
theorem mem_meanFieldFixedPoints_iff {h J p : ℝ} :
    p ∈ meanFieldFixedPoints h J ↔ ∃ u, holdingField J u = h ∧ sigmoid u = p := by
  constructor
  · intro hp
    refine ⟨h + J * p, ?_, hp⟩
    have hp' : sigmoid (h + J * p) = p := hp
    rw [holdingField, hp']
    ring
  · rintro ⟨u, hu, rfl⟩
    change sigmoid (h + J * sigmoid u) = sigmoid u
    rw [← hu, holdingField]
    ring_nf

/-- The fixed points are the image under `σ` of the log-odds whose holding field is `h`. -/
theorem meanFieldFixedPoints_eq_image (h J : ℝ) :
    meanFieldFixedPoints h J = sigmoid '' {u | holdingField J u = h} := by
  ext p
  rw [mem_meanFieldFixedPoints_iff]
  rfl

/-- Uniqueness of the fixed point is uniqueness of its log-odds, since `σ` is injective. -/
theorem meanFieldFixedPoints_subsingleton_iff (h J : ℝ) :
    (meanFieldFixedPoints h J).Subsingleton ↔ {u | holdingField J u = h}.Subsingleton := by
  rw [meanFieldFixedPoints_eq_image, sigmoid_injective.subsingleton_image_iff]

/-- Every fixed point lies strictly between 0 and 1. -/
theorem mem_Ioo_of_mem_meanFieldFixedPoints {h J p : ℝ} (hp : p ∈ meanFieldFixedPoints h J) :
    p ∈ Ioo (0 : ℝ) 1 := by
  rw [← hp]
  exact ⟨sigmoid_pos _, sigmoid_lt_one _⟩

/-! ### The holding field: continuity, bounds, derivative -/

/-- The holding field is continuous. -/
theorem continuous_holdingField (J : ℝ) : Continuous (holdingField J) :=
  continuous_id.sub (continuous_const.mul continuous_sigmoid)

/-- The holding field is within `|J|` of the identity, since `σ ∈ (0, 1)`. -/
theorem abs_holdingField_sub_le (J u : ℝ) : |holdingField J u - u| ≤ |J| := by
  rw [holdingField, show u - J * sigmoid u - u = -(J * sigmoid u) by ring, abs_neg, abs_mul,
    abs_of_pos (sigmoid_pos u)]
  exact mul_le_of_le_one_right (abs_nonneg J) (sigmoid_le_one u)

/-- **Intermediate values.** If `a ≤ b` and the holding field is at most `h` at `a` and at least
`h` at `b`, then it equals `h` somewhere in `[a, b]`. -/
theorem exists_holdingField_eq {J a b h : ℝ} (hab : a ≤ b) (ha : holdingField J a ≤ h)
    (hb : h ≤ holdingField J b) : ∃ u ∈ Icc a b, holdingField J u = h :=
  intermediate_value_Icc hab (continuous_holdingField J).continuousOn ⟨ha, hb⟩

/-- **A fixed point always exists**, for every field and every coupling. -/
theorem meanFieldFixedPoints_nonempty (h J : ℝ) : (meanFieldFixedPoints h J).Nonempty := by
  have h1 := abs_le.mp (abs_holdingField_sub_le J (h - |J|))
  have h2 := abs_le.mp (abs_holdingField_sub_le J (h + |J|))
  obtain ⟨u, -, hu⟩ := exists_holdingField_eq (J := J) (h := h)
    (show h - |J| ≤ h + |J| by linarith [abs_nonneg J]) (by linarith) (by linarith)
  exact ⟨sigmoid u, mem_meanFieldFixedPoints_iff.mpr ⟨u, hu, rfl⟩⟩

/-- The derivative of the holding field is `1 − J σ(u)(1 − σ(u))`. -/
theorem hasDerivAt_holdingField (J u : ℝ) :
    HasDerivAt (holdingField J) (1 - J * (sigmoid u * (1 - sigmoid u))) u :=
  (hasDerivAt_id u).sub ((hasDerivAt_sigmoid u).const_mul J)

/-- The derivative of the holding field, as a function. -/
theorem deriv_holdingField (J u : ℝ) :
    deriv (holdingField J) u = 1 - J * (sigmoid u * (1 - sigmoid u)) :=
  (hasDerivAt_holdingField J u).deriv

/-! ### Weak coupling: `J ≤ 4` -/

/-- For `J ≤ 4` the holding field has a positive derivative away from `u = 0`, because
`σ(1 − σ) < 1/4` whenever `σ ≠ 1/2`. -/
theorem deriv_holdingField_pos_of_le_four {J u : ℝ} (hJ : J ≤ 4) (hu : u ≠ 0) :
    0 < deriv (holdingField J) u := by
  rw [deriv_holdingField]
  have hne : sigmoid u ≠ 1 / 2 := by
    intro h
    exact hu (sigmoid_injective (h.trans (by rw [sigmoid_zero]; norm_num)))
  have hsq : 0 < (sigmoid u - 1 / 2) ^ 2 := by positivity
  have hpos : 0 < sigmoid u * (1 - sigmoid u) := mul_pos (sigmoid_pos u) (by
    linarith [sigmoid_lt_one u])
  have hquarter : sigmoid u * (1 - sigmoid u) < 1 / 4 := by nlinarith
  rcases le_or_gt J 0 with hJ0 | hJ0
  · nlinarith
  · nlinarith

/-- **For `J ≤ 4` the holding field is strictly increasing**, so every field has one fixed
point. We glue the two halves `u ≤ 0` and `u ≥ 0`. -/
theorem holdingField_strictMono_of_le_four {J : ℝ} (hJ : J ≤ 4) : StrictMono (holdingField J) := by
  have hleft : StrictMonoOn (holdingField J) (Iic 0) :=
    strictMonoOn_of_deriv_pos (convex_Iic 0) (continuous_holdingField J).continuousOn fun u hu => by
      rw [interior_Iic] at hu
      exact deriv_holdingField_pos_of_le_four hJ (ne_of_lt hu)
  have hright : StrictMonoOn (holdingField J) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_holdingField J).continuousOn fun u hu => by
      rw [interior_Ici] at hu
      exact deriv_holdingField_pos_of_le_four hJ (ne_of_gt hu)
  have h := hleft.union hright isGreatest_Iic isLeast_Ici
  rw [Iic_union_Ici] at h
  exact strictMonoOn_univ.mp h

/-! ### Strong coupling: the knees -/

/-- The **knee spread** `s = √(1 − 4/J)`. For `J > 4` the holding field turns at the cheat
probabilities `(1 ± s)/2`. For `J ≤ 4` the value has no meaning and is not used. -/
noncomputable def kneeSpread (J : ℝ) : ℝ :=
  √(1 - 4 / J)

/-- The **low knee probability** `(1 − s)/2`. -/
noncomputable def lowKneeProb (J : ℝ) : ℝ :=
  (1 - kneeSpread J) / 2

/-- The **high knee probability** `(1 + s)/2`. -/
noncomputable def highKneeProb (J : ℝ) : ℝ :=
  (1 + kneeSpread J) / 2

/-- The **high knee** `log((1 + s)/(1 − s))`: the log-odds of the high knee probability. -/
noncomputable def highKnee (J : ℝ) : ℝ :=
  log ((1 + kneeSpread J) / (1 - kneeSpread J))

/-- The **low knee** `log((1 − s)/(1 + s)) = −log((1 + s)/(1 − s))`. -/
noncomputable def lowKnee (J : ℝ) : ℝ :=
  -highKnee J

/-- The **bistable half-width** `w(J) = J s / 2 − log((1 + s)/(1 − s))`. For `J > 4` the fixed
point is unique exactly when `|h + J/2| > w(J)`. -/
noncomputable def bistableHalfWidth (J : ℝ) : ℝ :=
  J * kneeSpread J / 2 - highKnee J

/-- For `J > 4` the knee spread lies in `(0, 1)` and satisfies `J (1 − s²) = 4`. -/
theorem kneeSpread_facts {J : ℝ} (hJ : 4 < J) :
    0 < kneeSpread J ∧ kneeSpread J < 1 ∧ J * (1 - kneeSpread J ^ 2) = 4 := by
  have hJ0 : 0 < J := by linarith
  have h4 : 4 / J < 1 := (div_lt_one hJ0).mpr hJ
  have h40 : 0 < 4 / J := by positivity
  have hsq : kneeSpread J ^ 2 = 1 - 4 / J := Real.sq_sqrt (by linarith)
  refine ⟨Real.sqrt_pos.mpr (by linarith), ?_, ?_⟩
  · rw [kneeSpread, Real.sqrt_lt' one_pos]
    linarith
  · rw [hsq]
    field_simp
    ring

/-- `σ` at the high knee is the high knee probability `(1 + s)/2`. -/
theorem sigmoid_highKnee {J : ℝ} (hJ : 4 < J) : sigmoid (highKnee J) = highKneeProb J := by
  obtain ⟨hs0, hs1, -⟩ := kneeSpread_facts hJ
  have h1 : 0 < 1 - kneeSpread J := by linarith
  rw [highKnee, sigmoid_log (div_pos (by linarith) h1), highKneeProb]
  field_simp
  ring

/-- `σ` at the low knee is the low knee probability `(1 − s)/2`. -/
theorem sigmoid_lowKnee {J : ℝ} (hJ : 4 < J) : sigmoid (lowKnee J) = lowKneeProb J := by
  rw [lowKnee, sigmoid_neg, sigmoid_highKnee hJ, highKneeProb, lowKneeProb]
  ring

/-- The low knee probability lies below the high knee probability. -/
theorem lowKneeProb_lt_highKneeProb {J : ℝ} (hJ : 4 < J) : lowKneeProb J < highKneeProb J := by
  rw [lowKneeProb, highKneeProb]
  linarith [(kneeSpread_facts hJ).1]

/-- The low knee lies below the high knee. -/
theorem lowKnee_lt_highKnee {J : ℝ} (hJ : 4 < J) : lowKnee J < highKnee J := by
  rw [← sigmoid_lt_iff, sigmoid_lowKnee hJ, sigmoid_highKnee hJ]
  exact lowKneeProb_lt_highKneeProb hJ

/-- **The derivative factors through the knees.** For `J > 4`,
`1 − J σ(1 − σ) = J (σ − (1 − s)/2)(σ − (1 + s)/2)`. -/
theorem deriv_holdingField_eq_knees {J : ℝ} (hJ : 4 < J) (u : ℝ) :
    deriv (holdingField J) u =
      J * ((sigmoid u - lowKneeProb J) * (sigmoid u - highKneeProb J)) := by
  rw [deriv_holdingField, lowKneeProb, highKneeProb]
  linear_combination (-1 / 4 : ℝ) * (kneeSpread_facts hJ).2.2

/-- **The holding field rises up to the low knee.** -/
theorem holdingField_strictMonoOn_Iic {J : ℝ} (hJ : 4 < J) :
    StrictMonoOn (holdingField J) (Iic (lowKnee J)) :=
  strictMonoOn_of_deriv_pos (convex_Iic _) (continuous_holdingField J).continuousOn fun u hu => by
    rw [interior_Iic, mem_Iio, ← sigmoid_lt_iff, sigmoid_lowKnee hJ] at hu
    have hab := lowKneeProb_lt_highKneeProb hJ
    rw [deriv_holdingField_eq_knees hJ]
    exact mul_pos (by linarith) (mul_pos_of_neg_of_neg (by linarith) (by linarith))

/-- **The holding field rises after the high knee.** -/
theorem holdingField_strictMonoOn_Ici {J : ℝ} (hJ : 4 < J) :
    StrictMonoOn (holdingField J) (Ici (highKnee J)) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) (continuous_holdingField J).continuousOn fun u hu => by
    rw [interior_Ici, mem_Ioi, ← sigmoid_lt_iff, sigmoid_highKnee hJ] at hu
    have hab := lowKneeProb_lt_highKneeProb hJ
    rw [deriv_holdingField_eq_knees hJ]
    exact mul_pos (by linarith) (mul_pos (by linarith) (by linarith))

/-- **The holding field falls between the knees.** -/
theorem holdingField_strictAntiOn_Icc {J : ℝ} (hJ : 4 < J) :
    StrictAntiOn (holdingField J) (Icc (lowKnee J) (highKnee J)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_holdingField J).continuousOn
    fun u hu => by
      rw [interior_Icc] at hu
      have h1 : lowKneeProb J < sigmoid u := by rw [← sigmoid_lowKnee hJ]; exact sigmoid_lt hu.1
      have h2 : sigmoid u < highKneeProb J := by rw [← sigmoid_highKnee hJ]; exact sigmoid_lt hu.2
      rw [deriv_holdingField_eq_knees hJ]
      exact mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg (by linarith)
        (by linarith))

/-- **The holding field at the low knee is `w − J/2`**, its local maximum. -/
theorem holdingField_lowKnee {J : ℝ} (hJ : 4 < J) :
    holdingField J (lowKnee J) = bistableHalfWidth J - J / 2 := by
  rw [holdingField, sigmoid_lowKnee hJ, lowKneeProb, bistableHalfWidth, lowKnee]
  ring

/-- **The holding field at the high knee is `−w − J/2`**, its local minimum. -/
theorem holdingField_highKnee {J : ℝ} (hJ : 4 < J) :
    holdingField J (highKnee J) = -bistableHalfWidth J - J / 2 := by
  rw [holdingField, sigmoid_highKnee hJ, highKneeProb, bistableHalfWidth]
  ring

/-- **The bistable window is nonempty**: `w(J) > 0` for `J > 4`, because the holding field falls
strictly between the knees. -/
theorem bistableHalfWidth_pos {J : ℝ} (hJ : 4 < J) : 0 < bistableHalfWidth J := by
  have hlt := lowKnee_lt_highKnee hJ
  have h := holdingField_strictAntiOn_Icc hJ (left_mem_Icc.mpr hlt.le)
    (right_mem_Icc.mpr hlt.le) hlt
  rw [holdingField_lowKnee hJ, holdingField_highKnee hJ] at h
  linarith

/-! ### Where the fixed points lie for `J > 4` -/

/-- At or below the high knee, the holding field is at most its low-knee value `w − J/2`. -/
theorem holdingField_le_of_le_highKnee {J u : ℝ} (hJ : 4 < J) (hu : u ≤ highKnee J) :
    holdingField J u ≤ bistableHalfWidth J - J / 2 := by
  rw [← holdingField_lowKnee hJ]
  rcases le_total u (lowKnee J) with h | h
  · exact (holdingField_strictMonoOn_Iic hJ).monotoneOn h (mem_Iic.mpr le_rfl) h
  · exact (holdingField_strictAntiOn_Icc hJ).antitoneOn
      (left_mem_Icc.mpr (lowKnee_lt_highKnee hJ).le) ⟨h, hu⟩ h

/-- At or above the low knee, the holding field is at least its high-knee value `−w − J/2`. -/
theorem le_holdingField_of_lowKnee_le {J u : ℝ} (hJ : 4 < J) (hu : lowKnee J ≤ u) :
    -bistableHalfWidth J - J / 2 ≤ holdingField J u := by
  rw [← holdingField_highKnee hJ]
  rcases le_total u (highKnee J) with h | h
  · exact (holdingField_strictAntiOn_Icc hJ).antitoneOn ⟨hu, h⟩
      (right_mem_Icc.mpr (lowKnee_lt_highKnee hJ).le) h
  · exact (holdingField_strictMonoOn_Ici hJ).monotoneOn (mem_Ici.mpr le_rfl) h h

/-- For `J > 0`, the holding field is below the identity: `u − J σ(u) < u`. -/
theorem holdingField_lt_self {J : ℝ} (hJ : 0 < J) (u : ℝ) : holdingField J u < u := by
  rw [holdingField]
  linarith [mul_pos hJ (sigmoid_pos u)]

/-- For `J > 0`, the holding field is above `u − J`. -/
theorem sub_lt_holdingField {J : ℝ} (hJ : 0 < J) (u : ℝ) : u - J < holdingField J u := by
  rw [holdingField]
  nlinarith [sigmoid_lt_one u]

/-- **A fixed point on the low side.** If `h ≤ w − J/2`, some log-odds at or below the low knee
has holding field `h`: a log-odds fixed point on the low side. -/
theorem exists_low_solution {J h : ℝ} (hJ : 4 < J) (hh : h ≤ bistableHalfWidth J - J / 2) :
    ∃ u ≤ lowKnee J, holdingField J u = h := by
  have hJ0 : (0 : ℝ) < J := by linarith
  obtain ⟨u, hu, hu'⟩ := exists_holdingField_eq (J := J) (h := h)
    (min_le_right h (lowKnee J))
    ((holdingField_lt_self hJ0 _).le.trans (min_le_left _ _))
    (by rw [holdingField_lowKnee hJ]; exact hh)
  exact ⟨u, hu.2, hu'⟩

/-- **A fixed point on the high side.** If `h ≥ −w − J/2`, some log-odds at or above the high
knee has holding field `h`: a log-odds fixed point on the high side. -/
theorem exists_high_solution {J h : ℝ} (hJ : 4 < J) (hh : -bistableHalfWidth J - J / 2 ≤ h) :
    ∃ u ≥ highKnee J, holdingField J u = h := by
  have hJ0 : (0 : ℝ) < J := by linarith
  have hb := sub_lt_holdingField hJ0 (max (h + J) (highKnee J))
  have hmax := le_max_left (h + J) (highKnee J)
  obtain ⟨u, hu, hu'⟩ := exists_holdingField_eq (J := J) (h := h)
    (le_max_right (h + J) (highKnee J))
    (by rw [holdingField_highKnee hJ]; exact hh) (by linarith)
  exact ⟨u, hu.1, hu'⟩

/-! ### The exact uniqueness criterion -/

/-- Above the window (`h > w − J/2`), all solutions lie past the high knee, where the holding
field is injective. -/
theorem subsingleton_of_above {J h : ℝ} (hJ : 4 < J) (hh : bistableHalfWidth J - J / 2 < h) :
    {u | holdingField J u = h}.Subsingleton := by
  have past : ∀ u, holdingField J u = h → highKnee J ≤ u := fun u hu => by
    by_contra hlt
    have := holdingField_le_of_le_highKnee hJ (le_of_not_ge hlt)
    linarith
  intro u hu v hv
  exact (holdingField_strictMonoOn_Ici hJ).injOn (past u hu) (past v hv) (hu.trans hv.symm)

/-- Below the window (`h < −w − J/2`), all solutions lie before the low knee, where the holding
field is injective. -/
theorem subsingleton_of_below {J h : ℝ} (hJ : 4 < J) (hh : h < -bistableHalfWidth J - J / 2) :
    {u | holdingField J u = h}.Subsingleton := by
  have before : ∀ u, holdingField J u = h → u ≤ lowKnee J := fun u hu => by
    by_contra hlt
    have := le_holdingField_of_lowKnee_le hJ (le_of_not_ge hlt)
    linarith
  intro u hu v hv
  exact (holdingField_strictMonoOn_Iic hJ).injOn (before u hu) (before v hv) (hu.trans hv.symm)

/-- **The exact uniqueness criterion for `x = σ(J x + h)`.** The self-consistent cheat
probability is unique iff the coupling is weak (`J ≤ 4`) or the field lies outside the bistable
window, `|h + J/2| > w(J)`. Otherwise there are at least two fixed points
(`meanField_three_fixedPoints` gives exactly three inside the open window). -/
theorem meanField_subsingleton_iff (h J : ℝ) :
    (meanFieldFixedPoints h J).Subsingleton ↔ J ≤ 4 ∨ bistableHalfWidth J < |h + J / 2| := by
  rw [meanFieldFixedPoints_subsingleton_iff]
  constructor
  · intro hsub
    by_contra hcon
    simp only [not_or, not_le, not_lt] at hcon
    obtain ⟨hJ, hw⟩ := hcon
    obtain ⟨hlo, hhi⟩ := abs_le.mp hw
    obtain ⟨u, hu, hu'⟩ := exists_low_solution hJ (h := h) (by linarith)
    obtain ⟨v, hv, hv'⟩ := exists_high_solution hJ (h := h) (by linarith)
    have := hsub hu' hv'
    linarith [lowKnee_lt_highKnee hJ]
  · rintro (hJ | hw)
    · exact fun u hu v hv => (holdingField_strictMono_of_le_four hJ).injective (hu.trans hv.symm)
    · by_cases hJ : J ≤ 4
      · exact fun u hu v hv =>
          (holdingField_strictMono_of_le_four hJ).injective (hu.trans hv.symm)
      replace hJ := not_le.mp hJ
      rcases lt_abs.mp hw with hw | hw
      · exact subsingleton_of_above hJ (by linarith)
      · exact subsingleton_of_below hJ (by linarith)

/-- **Three fixed points inside the window.** For `J > 4` and `|h + J/2| < w(J)`, the
self-consistent cheat probabilities are exactly three: a low one below `(1 − s)/2`, a middle one
between the knee probabilities, and a high one above `(1 + s)/2`. -/
theorem meanField_three_fixedPoints {h J : ℝ} (hJ : 4 < J)
    (hw : |h + J / 2| < bistableHalfWidth J) :
    ∃ p₁ p₂ p₃, p₁ < lowKneeProb J ∧ lowKneeProb J < p₂ ∧ p₂ < highKneeProb J ∧
      highKneeProb J < p₃ ∧ meanFieldFixedPoints h J = {p₁, p₂, p₃} := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hw
  have hlt := lowKnee_lt_highKnee hJ
  have hL := holdingField_lowKnee hJ
  have hH := holdingField_highKnee hJ
  obtain ⟨u₁, hu₁, hu₁'⟩ := exists_low_solution hJ (h := h) (by linarith)
  obtain ⟨u₃, hu₃, hu₃'⟩ := exists_high_solution hJ (h := h) (by linarith)
  obtain ⟨u₂, hu₂, hu₂'⟩ := intermediate_value_Icc' hlt.le
    (continuous_holdingField J).continuousOn (show h ∈ Icc _ _ by
      rw [hL, hH]; exact ⟨by linarith, by linarith⟩)
  -- The three solutions avoid the knees, since the window is open.
  have h₁ : u₁ < lowKnee J := lt_of_le_of_ne hu₁ fun he => by rw [he] at hu₁'; linarith
  have h₃ : highKnee J < u₃ := lt_of_le_of_ne hu₃ fun he => by rw [← he] at hu₃'; linarith
  have h₂l : lowKnee J < u₂ := lt_of_le_of_ne hu₂.1 fun he => by rw [← he] at hu₂'; linarith
  have h₂h : u₂ < highKnee J := lt_of_le_of_ne hu₂.2 fun he => by rw [he] at hu₂'; linarith
  refine ⟨sigmoid u₁, sigmoid u₂, sigmoid u₃, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← sigmoid_lowKnee hJ]; exact sigmoid_lt h₁
  · rw [← sigmoid_lowKnee hJ]; exact sigmoid_lt h₂l
  · rw [← sigmoid_highKnee hJ]; exact sigmoid_lt h₂h
  · rw [← sigmoid_highKnee hJ]; exact sigmoid_lt h₃
  ext p
  rw [mem_meanFieldFixedPoints_iff]
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases le_total u (lowKnee J) with hu1 | hu1
    · exact Or.inl (congrArg sigmoid
        ((holdingField_strictMonoOn_Iic hJ).injOn hu1 hu₁ (hu.trans hu₁'.symm)))
    rcases le_total u (highKnee J) with hu2 | hu2
    · exact Or.inr (Or.inl (congrArg sigmoid
        ((holdingField_strictAntiOn_Icc hJ).injOn ⟨hu1, hu2⟩ hu₂ (hu.trans hu₂'.symm))))
    · exact Or.inr (Or.inr (congrArg sigmoid
        ((holdingField_strictMonoOn_Ici hJ).injOn hu2 hu₃ (hu.trans hu₃'.symm))))
  · rintro (rfl | rfl | rfl)
    · exact ⟨u₁, hu₁', rfl⟩
    · exact ⟨u₂, hu₂', rfl⟩
    · exact ⟨u₃, hu₃', rfl⟩

end LeanInterp.SwarmCollusion
