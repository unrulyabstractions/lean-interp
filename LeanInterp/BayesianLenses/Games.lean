import LeanInterp.BayesianLenses.Inversion
import LeanInterp.Common.Information

/-!
# Statistical games: the relative-entropy loss of an approximate inversion

Smithe, thesis, Chapter 5, Section 5.1 and Section 5.3.3.1 (relative entropy and Bayesian
inference). **Direction of the divergence.** The thesis (Definition 5.3.20, Proposition 5.3.22)
uses `KL(approximate ‖ exact)`. We use the reverse, `KL(exact ‖ approximate)`, because
`Common/Information.lean` proves its theorems for a second argument of full support, and the
approximate inversion is the one we can assume has full support. So this file proves a variant of
the thesis's loss, not the loss itself. The per-observation loss is averaged over observations
drawn from `c ∘ π`; the thesis states the loss per observation.

An exact Bayesian inversion is often too expensive to compute, so we use an **approximate**
inversion: any channel `b : Y ⟶ X` in place of `c†_π`. A **statistical game** attaches a loss to
such a lens. The loss measures how far the approximate update is from the exact one. For
Bayesian inference the loss is the relative entropy (KL divergence):

`L(c, π, b) = E_{y ∼ c ∘ π} [ KL( c†_π(y) ‖ b(y) ) ]`.

We prove that this loss is the right one. It is never negative, and it is zero exactly when `b` is
an exact inversion, up to almost-equality. It is also the relative entropy between two joint
distributions on pairs: the true joint of cause and effect, and the one built from `b`. That is
the **chain rule for relative entropy** in the one case where the two marginals agree.

We work on finite types and use `klDiv` from `Common/Information.lean`. That formula assumes the
second distribution has full support, so the main theorems assume `b` has full support.

## Main declarations

* `BayesianLenses.inferenceLoss`: the loss of an approximate inversion.
* `BayesianLenses.inferenceLoss_nonneg`: the loss is nonnegative (Gibbs' inequality).
* `BayesianLenses.inferenceLoss_eq_zero_iff`: the loss is zero exactly when `b` is almost-equal
  to the canonical inversion.
* `BayesianLenses.inferenceLoss_eq_klDiv_joint`: the loss is the KL divergence of joints.
* `BayesianLenses.ChainRuleBound`: the compositional bound, stated here. `ChainRule.lean` proves
  it for inversions of full support and refutes it without.
* `BayesianLenses.inferenceLoss_eq_zero_of_isInversion`: exact inversions have loss zero.
-/

namespace LeanInterp

open CategoryTheory Finset

open scoped ENNReal

universe u

namespace BayesianLenses

noncomputable section

variable {X Y Z : DStoch.{u}} [Fintype X] [Fintype Y]

/-- The real-valued probability vector of a distribution on a finite type. -/
def probVector {A : DStoch.{u}} (μ : PMF A) : A → ℝ := fun a => (μ a).toReal

/-- The loss at one observation `y`: the KL divergence from the exact posterior to the approximate
one. -/
def posteriorLoss (c : X ⟶ Y) (π : PMF X) (b : Y ⟶ X) (y : Y) : ℝ :=
  klDiv (probVector (bayesInverse c π y)) (probVector (b y))

/-- **The relative-entropy loss of an approximate inversion** (variant of thesis
Section 5.3.3.1, reverse KL). It is the
average, over observations `y` drawn from `c ∘ π`, of the KL divergence from the exact posterior
`c†_π(y)` to the approximate posterior `b(y)`. -/
def inferenceLoss (c : X ⟶ Y) (π : PMF X) (b : Y ⟶ X) : ℝ :=
  ∑ y, probVector (π.bind c) y * posteriorLoss c π b y

omit [Fintype Y] in
/-- If the approximate posterior has full support, the loss at one observation is nonnegative
(Gibbs' inequality). -/
theorem posteriorLoss_nonneg (c : X ⟶ Y) (π : PMF X) {b : Y ⟶ X} (hb : ∀ y x, b y x ≠ 0) (y : Y) :
    0 ≤ posteriorLoss c π b y := by
  refine klDiv_nonneg (fun x => ENNReal.toReal_nonneg) (fun x => ?_) ?_
  · exact ENNReal.toReal_pos (hb y x) (PMF.apply_ne_top _ _)
  · exact (isProbabilityVector_pmf (bayesInverse c π y)).2.trans
      (isProbabilityVector_pmf (b y)).2.symm

/-- **The loss is nonnegative** (Gibbs' inequality; variant of thesis Section 5.3.3.1). -/
theorem inferenceLoss_nonneg (c : X ⟶ Y) (π : PMF X) {b : Y ⟶ X} (hb : ∀ y x, b y x ≠ 0) :
    0 ≤ inferenceLoss c π b :=
  sum_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg (posteriorLoss_nonneg c π hb y)

/-- **A loss of zero from almost-equality.** If `b` agrees with the canonical inversion on every
observation of positive probability, the loss is zero. No support assumption on `b` is needed. -/
theorem inferenceLoss_eq_zero_of_almostEq (c : X ⟶ Y) (π : PMF X) {b : Y ⟶ X}
    (h : AlmostEq (π.bind c) (bayesInverse c π) b) : inferenceLoss c π b = 0 := by
  refine sum_eq_zero fun y _ => ?_
  by_cases hy : y ∈ (π.bind c).support
  · have : posteriorLoss c π b y = 0 := by
      rw [posteriorLoss, h y hy]
      exact klDiv_self _
    rw [this, mul_zero]
  · have : (π.bind c) y = 0 := not_not.1 (mt (PMF.mem_support_iff _ _).2 hy)
    rw [probVector, this, ENNReal.toReal_zero, zero_mul]

/-- **Exact inversions have loss zero.** If `b` is a Bayesian inversion of `c` at `π`, the loss
of `b` is zero. -/
theorem inferenceLoss_eq_zero_of_isInversion (c : X ⟶ Y) (π : PMF X) {b : Y ⟶ X}
    (h : IsInversion c π b) : inferenceLoss c π b = 0 :=
  inferenceLoss_eq_zero_of_almostEq c π ((isInversion_bayesInverse c π).almostEq h)

/-- **A loss of zero means an exact inversion.** If `b` has full support and the loss is zero,
then `b` agrees with the canonical inversion on every observation of positive probability. -/
theorem almostEq_of_inferenceLoss_eq_zero (c : X ⟶ Y) (π : PMF X) {b : Y ⟶ X}
    (hb : ∀ y x, b y x ≠ 0) (h : inferenceLoss c π b = 0) :
    AlmostEq (π.bind c) (bayesInverse c π) b := by
  intro y hy
  have terms := (sum_eq_zero_iff_of_nonneg fun y _ =>
    mul_nonneg ENNReal.toReal_nonneg (posteriorLoss_nonneg c π hb y)).1 h y (mem_univ y)
  have hq : 0 < probVector (π.bind c) y :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 hy) (PMF.apply_ne_top _ _)
  have hkl : posteriorLoss c π b y = 0 := (mul_eq_zero.1 terms).resolve_left hq.ne'
  have heq := (klDiv_eq_zero_iff (fun x => ENNReal.toReal_nonneg)
    (fun x => ENNReal.toReal_pos (hb y x) (PMF.apply_ne_top _ _))
    ((isProbabilityVector_pmf (bayesInverse c π y)).2.trans
      (isProbabilityVector_pmf (b y)).2.symm)).1 hkl
  ext x
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1
    (congrFun heq x)

/-- **The loss vanishes exactly at the Bayesian inversion** (variant of
thesis Section 5.3.3.1, reverse KL). For `b` of
full support, the relative-entropy loss is zero if and only if `b` is almost-equal to the exact
inversion. -/
theorem inferenceLoss_eq_zero_iff (c : X ⟶ Y) (π : PMF X) {b : Y ⟶ X} (hb : ∀ y x, b y x ≠ 0) :
    inferenceLoss c π b = 0 ↔ AlmostEq (π.bind c) (bayesInverse c π) b :=
  ⟨almostEq_of_inferenceLoss_eq_zero c π hb, inferenceLoss_eq_zero_of_almostEq c π⟩

/-! ## The loss as a relative entropy of joint distributions -/

/-- The **true joint** of cause and effect, `(x, y) ↦ π(x) c(y | x)`, as a real vector. -/
def trueJoint (c : X ⟶ Y) (π : PMF X) : X × Y → ℝ := fun p => (π p.1).toReal * (c p.1 p.2).toReal

/-- The **approximate joint**, `(x, y) ↦ (c ∘ π)(y) b(x | y)`: the true marginal on effects, with
the approximate inversion supplying the causes. -/
def approxJoint (c : X ⟶ Y) (π : PMF X) (b : Y ⟶ X) : X × Y → ℝ :=
  fun p => probVector (π.bind c) p.2 * probVector (b p.2) p.1

omit [Fintype X] [Fintype Y] in
/-- The true joint is the effect marginal times the exact posterior: the product rule in real
numbers. -/
theorem trueJoint_eq (c : X ⟶ Y) (π : PMF X) (x : X) (y : Y) :
    trueJoint c π (x, y) = probVector (π.bind c) y * probVector (bayesInverse c π y) x := by
  have h := congrArg ENNReal.toReal (isInversion_bayesInverse c π x y)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul] at h

/-- **The loss is a relative entropy of joints** (thesis, Section 5.1, the chain rule for relative
entropy when the marginals agree). The relative-entropy loss of an approximate inversion is the
KL divergence from the true joint of cause and effect to the approximate joint. The two joints
have the same marginal on effects, so the chain rule leaves only the conditional term. -/
theorem inferenceLoss_eq_klDiv_joint (c : X ⟶ Y) (π : PMF X) (b : Y ⟶ X) :
    inferenceLoss c π b = klDiv (trueJoint c π) (approxJoint c π b) := by
  rw [klDiv, Fintype.sum_prod_type_right, inferenceLoss]
  refine sum_congr rfl fun y _ => ?_
  rw [posteriorLoss, klDiv, mul_sum]
  by_cases hq : probVector (π.bind c) y = 0
  · refine sum_congr rfl fun x _ => ?_
    rw [trueJoint_eq, approxJoint, hq]
    simp
  · refine sum_congr rfl fun x _ => ?_
    rw [trueJoint_eq, approxJoint, mul_assoc]
    congr 2
    rw [mul_div_mul_left _ _ hq]

/-! ## Composition of losses -/

/-- **The chain rule for the loss of a composite** (our conjecture, in the spirit of thesis
Section 5.1, which proves the chain rule as an equality only for copy-composition). The loss of
the approximate lens composite `b₂ ≫ b₁` for `c ≫ d` is at most the loss of `d` at the
pushed-forward prior plus the loss of `c`. We state it for given channels and approximate
inversions. `chainRuleBound_of_ne_zero` in `ChainRule.lean` proves it when `b₁` and `b₂` have
full support, and `not_chainRuleBound_flip` shows that it fails without that hypothesis. -/
def ChainRuleBound (c : X ⟶ Y) (d : Y ⟶ Z) [Fintype Z] (π : PMF X) (b₁ : Y ⟶ X)
    (b₂ : Z ⟶ Y) : Prop :=
  inferenceLoss (c ≫ d) π (b₂ ≫ b₁) ≤
    inferenceLoss d (π.bind c) b₂ + inferenceLoss c π b₁

end

end BayesianLenses

end LeanInterp
