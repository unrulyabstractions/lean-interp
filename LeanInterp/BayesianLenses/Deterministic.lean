import LeanInterp.BayesianLenses.Composition

/-!
# Inverting a function: conditioning on a fibre

Smithe, thesis, Section 4.1.1.4 (Bayesian inversion), specialized to a deterministic channel.

A function `t : X → Y` is a channel with no randomness. Given a prior `π` on `X`, observing
`y = t(x)` tells us that `x` lies in the **fibre** `t⁻¹(y)`. The Bayesian inversion is the prior
**conditioned** on that fibre: it keeps `π(x)` for `x` in the fibre, drops every other `x`, and
rescales by the probability of the fibre.

This is the simplest nontrivial inversion. It is the posterior of a coarse-graining, of a scoring
function on responses, and of a readout.

## Main declarations

* `BayesianLenses.pushforward_ofFun`: pushing a prior through `ofFun t` is `PMF.map t`.
* `BayesianLenses.bayesInverse_ofFun_apply`: the posterior is the prior conditioned on the fibre.
* `BayesianLenses.support_bayesInverse_ofFun`: the posterior lives on the fibre.
-/

namespace LeanInterp

open CategoryTheory

open scoped ENNReal

universe u

namespace BayesianLenses

noncomputable section

variable {X Y : DStoch.{u}}

/-- Pushing a prior through a function channel is the pushforward `PMF.map`. -/
theorem pushforward_ofFun (t : X → Y) (π : PMF X) : π.bind (DStoch.ofFun t) = π.map t :=
  (PMF.bind_pure_comp t π)

open Classical in
/-- **The posterior of a function is the prior conditioned on the fibre.** If the observation `y`
can happen, the posterior probability of `x` is `π(x)` divided by the probability of the fibre,
when `t x = y`, and `0` otherwise. -/
theorem bayesInverse_ofFun_apply (t : X → Y) (π : PMF X) {y : Y} (hy : (π.map t) y ≠ 0) (x : X) :
    bayesInverse (DStoch.ofFun t) π y x = if t x = y then ((π.map t) y)⁻¹ * π x else 0 := by
  have hy' : (π.bind (DStoch.ofFun t)) y ≠ 0 := by rwa [pushforward_ofFun]
  rw [bayesInverse_apply _ _ hy', pushforward_ofFun, DStoch.ofFun_apply]
  by_cases h : t x = y
  · rw [h, PMF.pure_apply_self]
    simp
  · rw [PMF.pure_apply_of_ne _ _ (Ne.symm h)]
    simp [h]

open Classical in
/-- **The posterior lives on the fibre.** If the observation `y` can happen, every `x` with
positive posterior probability satisfies `t x = y`. -/
theorem support_bayesInverse_ofFun (t : X → Y) (π : PMF X) {y : Y} (hy : (π.map t) y ≠ 0)
    {x : X} (hx : x ∈ (bayesInverse (DStoch.ofFun t) π y).support) : t x = y := by
  by_contra h
  rw [PMF.mem_support_iff, bayesInverse_ofFun_apply t π hy] at hx
  simp [h] at hx

open Classical in
/-- **The fibre posterior has total mass one.** For `y` that can happen, the prior restricted to
the fibre of `y` and divided by the fibre's probability is a probability distribution. -/
theorem tsum_bayesInverse_ofFun (t : X → Y) (π : PMF X) {y : Y} (hy : (π.map t) y ≠ 0) :
    ∑' x, (if t x = y then ((π.map t) y)⁻¹ * π x else 0) = 1 := by
  have h := (bayesInverse (DStoch.ofFun t) π y).tsum_coe
  simpa only [bayesInverse_ofFun_apply t π hy] using h

end

end BayesianLenses

end LeanInterp
