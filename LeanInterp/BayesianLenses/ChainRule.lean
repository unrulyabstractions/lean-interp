import LeanInterp.BayesianLenses.Composition
import LeanInterp.BayesianLenses.Examples
import LeanInterp.KLChain.TwoStage

/-!
# The loss of a composite inversion is at most the sum of the losses

Smithe, thesis, Section 5.1. A Bayesian lens pairs a channel with an inversion, a channel that
runs backwards from effects to causes. The **loss** `L(c, π, b)` of an inversion `b` of a channel
`c` at a prior `π` (`inferenceLoss c π b`) is the expected KL divergence from the exact posterior
`c†_π(y)` (`bayesInverse c π y`) to the approximate one `b(y)`, for `y` drawn from `c ∘ π`. Here
`c ∘ π` is the prior pushed through `c` (`π.bind c`). Take two channels in a row, `c : X ⟶ Y`
and `d : Y ⟶ Z`, a prior `π` on `X`, and approximate inversions `b₁ : Y ⟶ X` of `c` and
`b₂ : Z ⟶ Y` of `d`. `ChainRuleBound` asks that the loss of the composite inversion
`b₂ ≫ b₁` be at most the loss of `b₂` at the pushed-forward prior plus the loss of `b₁`.

**Proof idea.** We look at all three variables at once. The true joint law of cause `x`, middle
`y` and effect `z` is `π(x) c(y | x) d(z | y)`. The approximate one draws `z` from its true
marginal, then `y` from `b₂(z)`, then `x` from `b₁(y)`. The true law factors the same way, with
the exact posteriors in place of `b₂` and `b₁`: by the Markov property, `x` depends on `z` only
through `y`. So the two-stage chain rule splits the divergence between the two laws into the two
losses exactly. The loss of the composite is the divergence of the marginals on `(x, z)`, and
forgetting `y` can only lower a divergence (data processing).

**The role of full support.** The repository's KL divergence reads `ln (p / 0)` as `0`, not
`∞`. An inversion that puts zero weight on a true cause then has a loss that is too small. With
such a `b₁` the bound fails (`not_chainRuleBound_flip`): the loss of `b₁` counts as `0`, while
the composite, smoothed by a noisy `b₂`, has full support and pays its true price. So the bound
holds for inversions of full support (`chainRuleBound_of_ne_zero`) and fails without that.

## Main declarations

* `BayesianLenses.trueTriple`, `BayesianLenses.approxTriple`: the two joint laws of `(x, z, y)`.
* `BayesianLenses.chainRuleBound_of_ne_zero`: `ChainRuleBound` for inversions of full support.
* `BayesianLenses.not_chainRuleBound_flip`: without full support it fails.
* `BayesianLenses.chainRuleBound_ignoreObservation`: the hypotheses hold with a positive loss.
-/

namespace LeanInterp

open CategoryTheory Finset LeanInterp.KLChain

open scoped ENNReal

universe u

namespace BayesianLenses

noncomputable section

/-- **Pushing a law through a channel, in real numbers**:
`(k ∘ μ)(b) = ∑ₐ μ(a) k(b | a)`. -/
theorem probVector_bind {A B : DStoch.{u}} [Fintype A] (μ : PMF A) (k : A ⟶ B) (b : B) :
    probVector (μ.bind k) b = ∑ a, probVector μ a * probVector (k a) b := by
  rw [probVector, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top μ a) (PMF.apply_ne_top (k a) b)]
  simp only [ENNReal.toReal_mul, probVector]

/-- A distribution has total mass `1`, in real numbers. -/
theorem sum_probVector {A : DStoch.{u}} [Fintype A] (μ : PMF A) : ∑ a, probVector μ a = 1 :=
  (isProbabilityVector_pmf μ).2

/-- A probability that is nonzero as an extended real is nonzero as a real. -/
theorem probVector_ne_zero {A : DStoch.{u}} {μ : PMF A} {a : A} (h : μ a ≠ 0) :
    probVector μ a ≠ 0 :=
  (ENNReal.toReal_pos h (PMF.apply_ne_top μ a)).ne'

variable {X Y Z : DStoch.{u}} [Fintype X] [Fintype Y] [Fintype Z]

/-! ### The two joint laws of cause, middle and effect -/

/-- **The true joint law** of cause `x`, middle `y` and effect `z`, `π(x) c(y | x) d(z | y)`,
indexed by `((x, z), y)` so that forgetting `y` is forgetting the second coordinate. -/
def trueTriple (c : X ⟶ Y) (d : Y ⟶ Z) (π : PMF X) : (X × Z) × Y → ℝ :=
  fun p => probVector π p.1.1 * probVector (c p.1.1) p.2 * probVector (d p.2) p.1.2

/-- **The approximate joint law**: the effect `z` from its true marginal, then the middle `y` from
`b₂(z)`, then the cause `x` from `b₁(y)`. -/
def approxTriple (c : X ⟶ Y) (d : Y ⟶ Z) (π : PMF X) (b₁ : Y ⟶ X) (b₂ : Z ⟶ Y) :
    (X × Z) × Y → ℝ :=
  fun p => probVector ((π.bind c).bind d) p.1.2 * probVector (b₂ p.1.2) p.2 *
    probVector (b₁ p.2) p.1.1

omit [Fintype X] [Fintype Z] in
/-- Forgetting the middle of the true triple gives the true joint of the composite. -/
theorem sum_trueTriple (c : X ⟶ Y) (d : Y ⟶ Z) (π : PMF X) (a : X × Z) :
    ∑ y, trueTriple c d π (a, y) = trueJoint (c ≫ d) π a := by
  obtain ⟨x, z⟩ := a
  change _ = probVector π x * probVector ((c ≫ d) x) z
  rw [DStoch.comp_apply, probVector_bind, mul_sum]
  exact sum_congr rfl fun y _ => mul_assoc _ _ _

omit [Fintype X] [Fintype Z] in
/-- Forgetting the middle of the approximate triple gives the approximate joint of the composite
inversion. -/
theorem sum_approxTriple (c : X ⟶ Y) (d : Y ⟶ Z) (π : PMF X) (b₁ : Y ⟶ X) (b₂ : Z ⟶ Y)
    (a : X × Z) :
    ∑ y, approxTriple c d π b₁ b₂ (a, y) = approxJoint (c ≫ d) π (b₂ ≫ b₁) a := by
  obtain ⟨x, z⟩ := a
  rw [approxJoint, bind_comp, DStoch.comp_apply, probVector_bind (b₂ z) b₁, mul_sum]
  exact sum_congr rfl fun y _ => mul_assoc _ _ _

omit [Fintype X] [Fintype Y] [Fintype Z] in
/-- **The Markov factorization of the true triple**: `π(x) c(y | x) d(z | y)` is the true joint of
`(y, z)` times the exact posterior `c†_π(x | y)`. -/
theorem trueTriple_eq (c : X ⟶ Y) (d : Y ⟶ Z) (π : PMF X) (x : X) (z : Z) (y : Y) :
    trueTriple c d π ((x, z), y) =
      trueJoint d (π.bind c) (y, z) * probVector (bayesInverse c π y) x := by
  have first := trueJoint_eq c π x y
  change probVector π x * probVector (c x) y = _ at first
  change probVector π x * probVector (c x) y * probVector (d y) z =
    probVector (π.bind c) y * probVector (d y) z * _
  rw [first]
  ring

omit [Fintype X] [Fintype Y] [Fintype Z] in
/-- The approximate triple factors the same way, with `b₂` and `b₁` in place of the exact
posteriors. -/
theorem approxTriple_eq (c : X ⟶ Y) (d : Y ⟶ Z) (π : PMF X) (b₁ : Y ⟶ X) (b₂ : Z ⟶ Y)
    (x : X) (z : Z) (y : Y) :
    approxTriple c d π b₁ b₂ ((x, z), y) =
      approxJoint d (π.bind c) b₂ (y, z) * probVector (b₁ y) x :=
  rfl

/-- Relabel `((y, z), x)` as `((x, z), y)`. -/
def tripleEquiv : (Y × Z) × X ≃ (X × Z) × Y where
  toFun p := ((p.2, p.1.2), p.1.1)
  invFun p := ((p.2, p.1.2), p.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The two triples are exactly the two losses apart** (the chain rule): the divergence between
the true and the approximate triple is the loss of `b₂` at the pushed-forward prior plus the loss
of `b₁`, for `b₁` and `b₂` of full support. -/
theorem klDiv_triple (c : X ⟶ Y) (d : Y ⟶ Z) (π : PMF X) {b₁ : Y ⟶ X} {b₂ : Z ⟶ Y}
    (hb₁ : ∀ y x, b₁ y x ≠ 0) (hb₂ : ∀ z y, b₂ z y ≠ 0) :
    klDiv (trueTriple c d π) (approxTriple c d π b₁ b₂) =
      inferenceLoss d (π.bind c) b₂ + inferenceLoss c π b₁ := by
  -- The middle and the effect come first; the cause is the second stage.
  have dominated : AbsCont (trueJoint d (π.bind c)) (approxJoint d (π.bind c) b₂) := by
    rintro ⟨y, z⟩ h
    have marginal : probVector ((π.bind c).bind d) z = 0 :=
      (mul_eq_zero.1 h).resolve_right (probVector_ne_zero (hb₂ z y))
    rw [trueJoint_eq, marginal, zero_mul]
  have chain := klDiv_twoStage (u := trueJoint d (π.bind c)) (u' := approxJoint d (π.bind c) b₂)
    (v := fun p x => probVector (bayesInverse c π p.1) x) (v' := fun p x => probVector (b₁ p.1) x)
    (fun p => sum_probVector _) dominated
    (fun p => absCont_of_ne_zero fun x => probVector_ne_zero (hb₁ p.1 x))
  have relabel := klDiv_comp_equiv tripleEquiv (trueTriple c d π) (approxTriple c d π b₁ b₂)
  simp only [tripleEquiv, Equiv.coe_fn_mk, trueTriple_eq, approxTriple_eq] at relabel
  rw [← relabel, chain, ← inferenceLoss_eq_klDiv_joint, add_right_inj, inferenceLoss,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  -- Summing out the effect leaves the probability of the middle.
  change ∑ z, probVector (π.bind c) y * probVector (d y) z * posteriorLoss c π b₁ y = _
  rw [← sum_mul, ← mul_sum, sum_probVector, mul_one]

/-- **The loss of a composite lens is at most the sum of the losses** (`ChainRuleBound`, for
inversions of full support). If `b₁` and `b₂` give every outcome positive probability, then
`L(c ≫ d, π, b₂ ≫ b₁) ≤ L(d, c ∘ π, b₂) + L(c, π, b₁)`. The loss of the composite is the
divergence of the `(x, z)` marginals of the two triples, which is at most the divergence of the
triples (data processing), which is the sum of the losses (`klDiv_triple`). -/
theorem chainRuleBound_of_ne_zero (c : X ⟶ Y) (d : Y ⟶ Z) (π : PMF X) {b₁ : Y ⟶ X}
    {b₂ : Z ⟶ Y} (hb₁ : ∀ y x, b₁ y x ≠ 0) (hb₂ : ∀ z y, b₂ z y ≠ 0) :
    ChainRuleBound c d π b₁ b₂ := by
  have dominated : AbsCont (trueTriple c d π) (approxTriple c d π b₁ b₂) := by
    rintro ⟨⟨x, z⟩, y⟩ h
    rw [approxTriple_eq] at h
    have joint := (mul_eq_zero.1 h).resolve_right (probVector_ne_zero (hb₁ y x))
    have marginal : probVector ((π.bind c).bind d) z = 0 :=
      (mul_eq_zero.1 joint).resolve_right (probVector_ne_zero (hb₂ z y))
    rw [trueTriple_eq, trueJoint_eq, marginal, zero_mul, zero_mul]
  have marginals := klDiv_marginal_le (P := trueTriple c d π) (Q := approxTriple c d π b₁ b₂)
    (fun p => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg)
    (fun p => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg) dominated
  rw [ChainRuleBound, inferenceLoss_eq_klDiv_joint, ← klDiv_triple c d π hb₁ hb₂]
  convert marginals using 2
  · exact (funext (sum_trueTriple c d π)).symm
  · exact (funext (sum_approxTriple c d π b₁ b₂)).symm

/-! ### Without full support the bound fails -/

/-- The posterior of the identity channel is the observation itself, at every observation of
positive prior probability. -/
theorem bayesInverse_id {A : DStoch.{u}} (π : PMF A) {z : A} (hz : π z ≠ 0) :
    bayesInverse (𝟙 A) π z = PMF.pure z := by
  have hbind : (π.bind (𝟙 A)) z = π z := by
    change (π.bind PMF.pure) z = π z
    rw [PMF.bind_pure]
  ext x
  rw [bayesInverse_apply _ _ (by rwa [hbind]), hbind, DStoch.id_apply, PMF.pure_apply,
    PMF.pure_apply]
  by_cases hx : x = z
  · subst hx
    simp [ENNReal.inv_mul_cancel hz (PMF.apply_ne_top π x)]
  · simp [hx, Ne.symm hx]

/-- With the identity channel, the loss at an observation `z` is `ln (1 / b(z | z))`: the exact
posterior is the point mass at `z`. -/
theorem posteriorLoss_id {A : DStoch.{u}} [Fintype A] (π : PMF A) (b : A ⟶ A) {z : A}
    (hz : π z ≠ 0) : posteriorLoss (𝟙 A) π b z = Real.log (1 / probVector (b z) z) := by
  classical
  rw [posteriorLoss, bayesInverse_id π hz, klDiv, sum_eq_single z (fun x _ hx => by
    simp [probVector, PMF.pure_apply, hx]) (by simp)]
  simp [probVector]

/-- The probabilities of the noisy channel, in real numbers. -/
theorem probVector_noisy (x y : boolObj) :
    probVector (noisy x) y = if x = y then 3 / 4 else 1 / 4 := by
  rw [probVector, noisy_apply]
  split_ifs
  · rw [ENNReal.toReal_div]
    norm_num
  · rw [ENNReal.toReal_inv]
    norm_num

/-- The composite of the noisy channel and the flip keeps its input with probability `1/4`. -/
theorem noisy_comp_flip_self (z : boolObj) :
    probVector ((noisy ≫ DStoch.ofFun (fun b : Bool => !b)) z) z = 1 / 4 := by
  rw [DStoch.comp_apply, probVector_bind, Fintype.sum_bool]
  simp only [probVector_noisy]
  cases z <;> simp [probVector, PMF.pure_apply]

/-- The noisy channel keeps its input with probability `3/4`. -/
theorem noisy_self (z : boolObj) : probVector (noisy z) z = 3 / 4 := by
  rw [probVector_noisy, ite_eq_left rfl]

/-- Under the fair prior, the loss with the identity channel is the common loss at each
observation, when that loss is the same at both. -/
theorem inferenceLoss_id_fair (b : boolObj ⟶ boolObj) {ℓ : ℝ}
    (h : ∀ z, Real.log (1 / probVector (b z) z) = ℓ) :
    inferenceLoss (𝟙 boolObj) fairPrior b = ℓ := by
  have prior : fairPrior.bind (𝟙 boolObj) = fairPrior := PMF.bind_pure fairPrior
  have half : ∀ z, probVector fairPrior z = 1 / 2 := fun z => by
    simp [probVector, fairPrior_apply]
  rw [inferenceLoss, prior, Fintype.sum_bool]
  simp only [half, posteriorLoss_id fairPrior b (by simp [fairPrior_apply]), h]
  ring

/-- **`ChainRuleBound` fails without full support.** Take the identity for both channels, the
fair prior on `Bool`, the inversion `b₁` that flips its input (it gives the true cause probability
`0`), and the noisy inversion `b₂`. The loss of the composite is `ln 4`, while the two losses add
up to `ln (4/3) + 0`: the loss of `b₁` counts as `0` because `klDiv` reads `ln (1/0)` as `0`. -/
theorem not_chainRuleBound_flip :
    ¬ ChainRuleBound (𝟙 boolObj) (𝟙 boolObj) fairPrior (DStoch.ofFun fun b : Bool => !b)
      noisy := by
  have composite : inferenceLoss (𝟙 boolObj ≫ 𝟙 boolObj) fairPrior
      (noisy ≫ DStoch.ofFun fun b : Bool => !b) = Real.log 4 := by
    rw [Category.comp_id]
    exact inferenceLoss_id_fair _ fun z => by rw [noisy_comp_flip_self]; norm_num
  have second : inferenceLoss (𝟙 boolObj) (fairPrior.bind (𝟙 boolObj)) noisy =
      Real.log (4 / 3) := by
    rw [show fairPrior.bind (𝟙 boolObj) = fairPrior from PMF.bind_pure fairPrior]
    exact inferenceLoss_id_fair _ fun z => by rw [noisy_self]; norm_num
  have first : inferenceLoss (𝟙 boolObj) fairPrior (DStoch.ofFun fun b : Bool => !b) = 0 :=
    inferenceLoss_id_fair _ fun z => by cases z <;> simp [probVector, PMF.pure_apply]
  rw [ChainRuleBound, composite, second, first, add_zero]
  exact not_le.2 (Real.log_lt_log (by norm_num) (by norm_num))

/-- **The full-support hypotheses hold in a non-degenerate case.** Take `noisy ≫ noisy` with the
inversion that ignores its observation at both stages. That inversion gives every outcome positive
probability, and its loss for one noisy stage is positive, so `chainRuleBound_of_ne_zero` bounds a
loss that is not trivially zero. -/
theorem chainRuleBound_ignoreObservation :
    ChainRuleBound noisy noisy fairPrior ignoreObservation ignoreObservation ∧
      0 < inferenceLoss noisy fairPrior ignoreObservation := by
  have hfull : ∀ y x, ignoreObservation y x ≠ 0 := fun _ _ => by
    simp [ignoreObservation, fairPrior_apply]
  exact ⟨chainRuleBound_of_ne_zero _ _ _ hfull hfull, ignoreObservation_loss_pos⟩

end

end BayesianLenses

end LeanInterp
