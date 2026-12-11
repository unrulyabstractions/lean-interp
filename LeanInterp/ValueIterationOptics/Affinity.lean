import LeanInterp.ValueIterationOptics.OptimalValue

/-!
# The optimality operator is not the closure of an optic

Hedges and Rodríguez Sakamoto, *Reinforcement Learning in Categorical Cybernetics*
(arXiv 2404.02688), Section 5. The paper says the Bellman operator of a policy has the form
`K(ℓ_π)`, and then asks whether policy improvement `𝔅_pol` is also the image of an optic under
`K`: "the answer is negative", because `𝔅_pol` "involves two currying maps".

**What we prove.** The paper's reason is structural and we do not formalize it. We prove a
concrete version for the real-valued part of policy improvement, the optimality operator
`V ↦ maxₐ q_V(·, a)`.

* Every costate map `V ↦ K(ℓ)(V)` of a stochastic optic is **affine in `V`**: it preserves
  affine combinations `(1 - t) V + t W` for every real `t`. The reason is that the backward
  pass of an optic uses `V` once, through a probability-weighted sum.
* The optimality operator of the two-state chain is not affine.

So the optimality operator of that MDP is not `K(ℓ)` for any stochastic optic `ℓ` of the kind
in `Optic.lean`. The optic composite of Value iteration with policy improvement does not
contradict this: each round closes a backup optic whose policy is chosen from the guess.

Main declarations:

* `IsAffineMap`: preserving affine combinations of value functions.
* `StochOptic.costate_isAffine`: every costate map is affine.
* `chain_optimalityOperator_not_affine`, `chain_not_costate`: the counterexample.
-/

namespace LeanInterp.ValueIterationOptics

open LeanInterp Finset

universe u

/-- **A map of value functions is affine** when it preserves affine combinations
`(1 - t) V + t W` of its inputs, for every real `t`, in each state. -/
def IsAffineMap {X Y : Type*} (F : (Y → ℝ) → X → ℝ) : Prop :=
  ∀ (t : ℝ) (V W : Y → ℝ) (x : X),
    F (fun y => (1 - t) * V y + t * W y) x = (1 - t) * F V x + t * F W x

/-- **Every costate map of a stochastic optic is affine in the value function.** Closing an optic
by `V` uses `V` once inside a probability-weighted sum, and the backward maps are affine. -/
theorem StochOptic.costate_isAffine {X Y : Type u} [Finite Y] (ℓ : StochOptic X Y) :
    IsAffineMap (fun V => ℓ.costate V) := by
  intro t V W x
  have := ℓ.finite_residual
  have pointwise : ∀ my : ℓ.Residual × Y,
      (ℓ.backward my.1).apply ((1 - t) * V my.2 + t * W my.2)
        = (1 - t) * (ℓ.backward my.1).apply (V my.2)
          + t * (ℓ.backward my.1).apply (W my.2) := fun my => by
    simp only [RealAffine.apply]
    ring
  simp only [StochOptic.costate, pointwise]
  refine (expectation_add (ℓ.forward x) (fun my => (1 - t) * (ℓ.backward my.1).apply (V my.2))
    (fun my => t * (ℓ.backward my.1).apply (W my.2))).trans ?_
  rw [expectation_const_mul, expectation_const_mul]

/-- In `chainMDP` the next state is the action, so `(𝔅* V)(0) = max(V 0 / 2, V 1 / 2)`. -/
theorem chain_optimalityOperator_zero (V : Fin 2 → ℝ) :
    optimalityOperator chainMDP chainMDP.discount V 0 = max (V 0 / 2) (V 1 / 2) := by
  have q : ∀ a : Fin 2, actionValue chainMDP chainMDP.discount V 0 a = V a / 2 := fun a => by
    fin_cases a <;> simp [actionValue, chainMDP] <;> ring
  refine le_antisymm (sup'_le _ _ fun a _ => ?_) (max_le ?_ ?_)
  · rw [q]
    fin_cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  · have := actionValue_le_optimalityOperator chainMDP chainMDP.discount V 0 0
    rwa [q] at this
  · have := actionValue_le_optimalityOperator chainMDP chainMDP.discount V 0 1
    rwa [q] at this

/-- **The optimality operator of the chain is not affine.** The guesses `(1, 0)` and `(0, 1)`
both give `1/2` at state `0`, but their midpoint `(1/2, 1/2)` gives `1/4`, not `1/2`. -/
theorem chain_optimalityOperator_not_affine :
    ¬ IsAffineMap (optimalityOperator chainMDP chainMDP.discount) := by
  intro h
  have key := h (1 / 2) (fun s : Fin 2 => if s = 0 then 1 else 0)
    (fun s : Fin 2 => if s = 0 then 0 else 1) 0
  simp only [chain_optimalityOperator_zero] at key
  norm_num at key

/-- **The optimality operator of the chain is not `K(ℓ)` of any stochastic optic.** This is the
concrete form, in our encoding, of the remark of Section 5 that policy improvement is not in the
image of an optic under `K`. -/
theorem chain_not_costate (ℓ : StochOptic (Fin 2) (Fin 2)) :
    (fun V => ℓ.costate V) ≠ optimalityOperator chainMDP chainMDP.discount := fun h =>
  chain_optimalityOperator_not_affine (h ▸ ℓ.costate_isAffine)

end LeanInterp.ValueIterationOptics
