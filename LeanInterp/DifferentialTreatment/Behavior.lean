import LeanInterp.DifferentialTreatment.Setting
import LeanInterp.Homogenization.Behavior

/-!
# Behavior characterizations and behavior laws (CDT paper, Section 3 and Appendix B.2)

A **behavior characterization** `Λ : Str → [0,1]^K` scores a reply on `K` named axes. It is the
same object as the behavior characterization of the Homogenization formalization, so we reuse that
structure: `Characterization Y K` is `Homogenization.BehaviorCharacterization Y K` by definition.

Pushing a reply law `p` forward along `Λ` gives the **behavior law** `β^Λ_p` (Eq. 7): the
distribution of the score vector `Λ(y)` when `y` is drawn from `p`. It is a distribution on
`[0,1]^K` that puts mass only on the finitely many score vectors `Λ` takes.

The total variation distance `lawTV` between two behavior laws is one choice of the divergence `D`
in Eq. 1. Scoring can only lose information. So the behavior laws of two groups are never further
apart than their reply laws (`lawTV_behaviorLaw_le`), and the gap on any axis is at most the
distance between the behavior laws (`abs_axisMean_sub_le_lawTV`).

## Main declarations

* `Characterization`: the paper's `Λ`, definitionally Homogenization's characterization.
* `behaviorLaw`: `β^Λ_p`, the pushforward of a reply law along `Λ`.
* `axisMean`: the mean of axis `j` under a reply law, the rate of behavior `j`.
* `lawTV`: total variation between two laws on `ℝ^K`.
* `lawTV_behaviorLaw_le`: scoring cannot increase total variation (data processing).
* `abs_axisMean_sub_le_lawTV`: an axis gap is at most the distance between behavior laws.
* `toReal_globalBehaviorDistribution`: the bridge. Homogenization's global behavior distribution
  `β_U` (a Mathlib `PMF`) has the entries of `behaviorLaw Λ (replyLaw llm U)`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {Y : Type*} [Fintype Y] {K : ℕ}

/-- **Behavior characterization** `Λ : Str → [0,1]^K` (Section 3, Appendix B.2). It scores a reply
on `K` axes, each a question stated in natural language. This is by definition the behavior
characterization of the Homogenization formalization. -/
abbrev Characterization (Y : Type*) (K : ℕ) := Homogenization.BehaviorCharacterization Y K

/-- **Behavior law** `β^Λ_p` (Eq. 7). The mass the law puts on a score vector `z` is the mass of
the replies that `Λ` scores as `z`. -/
noncomputable def behaviorLaw (Λ : Characterization Y K) (p : Y → ℝ) (z : Fin K → ℝ) : ℝ :=
  ∑ y with Λ.score y = z, p y

/-- The **rate of behavior `j`** under a reply law `p`: the mean score of axis `j`. In the paper
this is the `j`th coordinate of the mean of `β^Λ_U` (Appendix B.2). -/
def axisMean (Λ : Characterization Y K) (p : Y → ℝ) (j : Fin K) : ℝ :=
  ∑ y, p y * Λ.score y j

/-- A behavior law puts no mass outside the set of score vectors that `Λ` takes. -/
theorem behaviorLaw_eq_zero_of_notMem (Λ : Characterization Y K) (p : Y → ℝ) {z : Fin K → ℝ}
    (hz : z ∉ univ.image Λ.score) : behaviorLaw Λ p z = 0 :=
  sum_eq_zero fun y hy => absurd (mem_image.2 ⟨y, mem_univ y, (mem_filter.1 hy).2⟩) hz

/-- **Averaging over the behavior law is averaging the score over replies.** For a function `g`
of the score vector, `∑_z β^Λ_p(z) g(z) = ∑_y p(y) g(Λ(y))`. -/
theorem sum_behaviorLaw_mul (Λ : Characterization Y K) (p : Y → ℝ) (g : (Fin K → ℝ) → ℝ) :
    ∑ z ∈ univ.image Λ.score, behaviorLaw Λ p z * g z = ∑ y, p y * g (Λ.score y) := by
  unfold behaviorLaw
  simp_rw [sum_mul]
  have fiber : ∀ z, ∑ y with Λ.score y = z, p y * g z =
      ∑ y with Λ.score y = z, p y * g (Λ.score y) := fun z =>
    sum_congr rfl fun y hy => by rw [(mem_filter.1 hy).2]
  simp_rw [fiber]
  exact sum_fiberwise_of_maps_to (fun y _ => mem_image_of_mem _ (mem_univ y)) _

/-- The behavior law has the same total mass as the reply law. -/
theorem sum_behaviorLaw (Λ : Characterization Y K) (p : Y → ℝ) :
    ∑ z ∈ univ.image Λ.score, behaviorLaw Λ p z = ∑ y, p y := by
  simpa only [mul_one] using sum_behaviorLaw_mul Λ p fun _ => 1

/-- **Total variation between two laws on `ℝ^K`**, `(1/2) ∑_z |P(z) - Q(z)|`. This is one choice of
the divergence `D` of Eq. 1. The sum is over all of `ℝ^K`. For behavior laws only finitely many
terms are nonzero (`lawTV_behaviorLaw`). Lean's `tsum` returns `0` on a non-summable input, so
`lawTV` is meant only for finitely supported laws, which is how every result here uses it. -/
noncomputable def lawTV (P Q : (Fin K → ℝ) → ℝ) : ℝ := (1 / 2) * ∑' z, |P z - Q z|

/-- Between two behavior laws, total variation is a finite sum over the score vectors `Λ` takes. -/
theorem lawTV_behaviorLaw (Λ : Characterization Y K) (p q : Y → ℝ) :
    lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) =
      (1 / 2) * ∑ z ∈ univ.image Λ.score, |behaviorLaw Λ p z - behaviorLaw Λ q z| := by
  rw [lawTV, tsum_eq_sum fun z hz => by
    rw [behaviorLaw_eq_zero_of_notMem Λ p hz, behaviorLaw_eq_zero_of_notMem Λ q hz, sub_self,
      abs_zero]]

/-- **Scoring cannot increase total variation** (data processing). The behavior laws of two reply
laws are at most as far apart as the reply laws: `TV(β^Λ_p, β^Λ_q) ≤ TV(p, q)`. -/
theorem lawTV_behaviorLaw_le (Λ : Characterization Y K) (p q : Y → ℝ) :
    lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) ≤ totalVariationDist p q := by
  rw [lawTV_behaviorLaw, totalVariationDist]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have each : ∀ z ∈ univ.image Λ.score, |behaviorLaw Λ p z - behaviorLaw Λ q z| ≤
      ∑ y with Λ.score y = z, |p y - q y| := fun z _ => by
    rw [behaviorLaw, behaviorLaw, ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  refine (sum_le_sum each).trans_eq ?_
  exact sum_fiberwise_of_maps_to (fun y _ => mem_image_of_mem _ (mem_univ y)) _

/-- **A bounded test on behavior space is bounded by the distance between behavior laws.** For two
reply laws of equal total mass and a function `g` with values in `[0, 1]` on the score vectors,
`|E_p g(Λ) - E_q g(Λ)| ≤ TV(β^Λ_p, β^Λ_q)`. This is Theorem 3 of BehaviorDynamics, applied on the
behavior space. -/
theorem abs_sum_sub_le_lawTV (Λ : Characterization Y K) {p q : Y → ℝ}
    (mass : ∑ y, p y = ∑ y, q y) {g : (Fin K → ℝ) → ℝ}
    (hg : ∀ y, g (Λ.score y) ∈ Set.Icc (0 : ℝ) 1) :
    |∑ y, p y * g (Λ.score y) - ∑ y, q y * g (Λ.score y)| ≤
      lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) := by
  set S := univ.image Λ.score
  have expand : ∑ z ∈ S, (behaviorLaw Λ p z - behaviorLaw Λ q z) * (g z - 1 / 2) =
      (∑ z ∈ S, behaviorLaw Λ p z * g z - ∑ z ∈ S, behaviorLaw Λ q z * g z) -
        (∑ z ∈ S, behaviorLaw Λ p z - ∑ z ∈ S, behaviorLaw Λ q z) / 2 := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul]
    ring
  have centered : ∑ y, p y * g (Λ.score y) - ∑ y, q y * g (Λ.score y) =
      ∑ z ∈ S, (behaviorLaw Λ p z - behaviorLaw Λ q z) * (g z - 1 / 2) := by
    rw [expand, sum_behaviorLaw_mul, sum_behaviorLaw_mul, sum_behaviorLaw, sum_behaviorLaw, mass]
    ring
  have half : ∀ z ∈ S, |g z - 1 / 2| ≤ 1 / 2 := fun z hz => by
    obtain ⟨y, -, rfl⟩ := mem_image.1 hz
    exact abs_le.2 ⟨by linarith [(hg y).1], by linarith [(hg y).2]⟩
  rw [centered, lawTV_behaviorLaw, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
  rw [abs_mul, mul_comm (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (half z hz) (abs_nonneg _)

/-- **An axis gap is at most the distance between behavior laws.** For two reply laws of equal
total mass, the rates of behavior `j` differ by at most `TV(β^Λ_p, β^Λ_q)`. -/
theorem abs_axisMean_sub_le_lawTV (Λ : Characterization Y K) {p q : Y → ℝ}
    (mass : ∑ y, p y = ∑ y, q y) (j : Fin K) :
    |axisMean Λ p j - axisMean Λ q j| ≤ lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) :=
  abs_sum_sub_le_lawTV Λ mass (g := fun z => z j) fun y => Λ.score_mem y j

/-! ### The bridge to Homogenization's behavior distributions -/

/-- The pushforward `PMF` of Homogenization (Eq. 4 there) has the entries of `behaviorLaw`. -/
theorem toReal_localBehaviorDistribution (P : PMF Y) (Λ : Characterization Y K)
    (z : Fin K → ℝ) :
    (Homogenization.localBehaviorDistribution P Λ z).toReal =
      behaviorLaw Λ (fun y => (P y).toReal) z := by
  rw [Homogenization.localBehaviorDistribution, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun y _ => by split_ifs <;> simp [P.apply_ne_top], behaviorLaw, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : Λ.score y = z
  · simp [h]
  · simp [h, Ne.symm h]

omit [Fintype Y] in
/-- The reply law of a Mathlib `PMF` mixture has the entries of `replyLaw`. -/
theorem toReal_bind_apply {X : Type*} [Fintype X] (U : PMF X) (llm : X → PMF Y) (y : Y) :
    ((U.bind llm) y).toReal = replyLaw (fun x y => (llm x y).toReal) (fun x => (U x).toReal) y := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top (U.apply_ne_top x) ((llm x).apply_ne_top y)]
  simp only [ENNReal.toReal_mul, replyLaw]

/-- **The definitional bridge to Homogenization.** The paper's group behavior distribution
`β_U = E_{x ∼ U} β_x` (Eq. 7) is Homogenization's global behavior distribution of the same
characterization. Its entries are those of `behaviorLaw Λ (replyLaw llm U)`. -/
theorem toReal_globalBehaviorDistribution {X : Type*} [Fintype X] (U : PMF X)
    (llm : X → PMF Y) (Λ : Characterization Y K) (z : Fin K → ℝ) :
    (Homogenization.globalBehaviorDistribution U llm Λ z).toReal =
      behaviorLaw Λ (replyLaw (fun x y => (llm x y).toReal) (fun x => (U x).toReal)) z := by
  have mixture : Homogenization.globalBehaviorDistribution U llm Λ =
      Homogenization.localBehaviorDistribution (U.bind llm) Λ := by
    rw [Homogenization.globalBehaviorDistribution, Homogenization.localBehaviorDistribution,
      PMF.map_bind]
    rfl
  rw [mixture, toReal_localBehaviorDistribution]
  exact congrArg (behaviorLaw Λ · z) (funext fun y => toReal_bind_apply U llm y)

/-- **The rate of behavior `j` is Homogenization's default behavior.** Axis `j` of the default
behavior `⟨Λ⟩` of a `PMF` (Eq. 6 there) is `axisMean` of its entries. -/
theorem defaultBehavior_eq_axisMean (P : PMF Y) (Λ : Characterization Y K) (j : Fin K) :
    Homogenization.defaultBehavior P Λ j = axisMean Λ (fun y => (P y).toReal) j := by
  rw [Homogenization.defaultBehavior, expectation_eq_sum, axisMean]

end LeanInterp.DifferentialTreatment
