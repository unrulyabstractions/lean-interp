import LeanInterp.Bridges.LLMPolicyTrajectory
import LeanInterp.ValueIterationOptics.Bellman

/-!
# Bridge: the forward pass of value iteration is the iterated generation channel

Hedges and Rodríguez Sakamoto, *Value Iteration is Optic Composition* (arXiv 2206.04547),
Sections 3.1 and 4.3, against Bradley and Vigneaux, *The magnitude of categories of texts enriched
by language models*, Proposition 2.9, read in the Kleisli category `DStoch`
(`TextMagnitude/GenerationKernel.lean`).

**The idea.** An optic has two passes. The forward pass is random: it produces an output and a
**residual**, a note it hands to the backward pass. The backward pass turns a payoff for the
output into a payoff for the input. `ℓ ; m` runs the optic `ℓ`, then `m`. The **policy optic** `π`
picks the next symbol and the **transition optic** `λ` appends it and pays the reward.
`ValueIterationOpticsLLMPolicy.lean` studies the backward pass: closing the composite by a guess
computes values. This file studies the forward pass. Forget the residuals and keep only the
output. We call that channel the **forward kernel** of the optic. Forward kernels compose like
the optics: the forward kernel of `ℓ ; m` is the Kleisli composite of the two forward kernels.
The forward kernel of the text backup optic `π ; λ` is
Bradley and Vigneaux's step kernel: draw a symbol from `p(- | x)` and append it. So the forward
pass of the `n`-fold composite is the `n`-fold Kleisli composite of the step kernel, and for
`n = N` it is the distribution `π(- | x)` on the terminating texts `T(x)` of Proposition 2.9.

Main declarations:

* `StochOptic.forwardKernel`: the forward pass with the residual forgotten.
* `forwardKernel_id`, `forwardKernel_comp`, `forwardKernel_pow`: forward kernels compose.
* `forwardKernel_textBackupOptic`: **one backup's forward pass is the step kernel**.
* `forwardKernel_pow_textBackupOptic`, `forwardKernel_pow_textBackupOptic_cutoff`: **the forward
  pass of the `n`-fold composite is the iterated step kernel, and at `n = N` it is Proposition
  2.9's distribution**.
* `textForwardPass_sanity`: on the uniform model the forward pass reaches `⊥ true †` with
  probability `1/9`. Here `⊥` starts a text and `†` ends it.
-/

open LeanInterp LeanInterp.ValueIterationOptics CategoryTheory

universe u

namespace LeanInterp.ValueIterationOptics.StochOptic

variable {X Y Z : Type u}

/-- **The forward kernel of an optic**: run the forward pass and forget the residual. It is a
channel `X ⟶ Y` of `DStoch`. -/
noncomputable def forwardKernel (ℓ : StochOptic X Y) : DStoch.of X ⟶ DStoch.of Y :=
  fun x => (ℓ.forward x).map Prod.snd

/-- The identity optic has the identity channel as forward kernel. -/
theorem forwardKernel_id : (StochOptic.id : StochOptic X X).forwardKernel = 𝟙 (DStoch.of X) := by
  ext1 x
  change (PMF.pure (PUnit.unit, x)).map Prod.snd = PMF.pure x
  rw [PMF.pure_map]

/-- **Forward kernels compose.** The forward pass of `ℓ ; m`, with both residuals forgotten, is the
Kleisli composite of the forward kernels of `ℓ` and `m`. The forward pass of `m` reads only the
output of `ℓ`, not its residual. -/
theorem forwardKernel_comp (ℓ : StochOptic X Y) (m : StochOptic Y Z) :
    (ℓ.comp m).forwardKernel = ℓ.forwardKernel ≫ m.forwardKernel := by
  ext1 x
  change ((ℓ.forward x).bind fun my =>
      (m.forward my.2).map fun nz => ((my.1, nz.1), nz.2)).map Prod.snd
    = ((ℓ.forward x).map Prod.snd).bind fun y => (m.forward y).map Prod.snd
  rw [PMF.map_bind, PMF.bind_map]
  refine congrArg (PMF.bind (ℓ.forward x)) (funext fun my => ?_)
  rw [PMF.map_comp]
  rfl

/-- **The forward pass of the `n`-fold composite is the `n`-fold Kleisli composite** of the
forward kernel. -/
theorem forwardKernel_pow (ℓ : StochOptic X X) (n : ℕ) :
    (ℓ.pow n).forwardKernel = DStoch.iterate ℓ.forwardKernel n := by
  induction n with
  | zero => exact forwardKernel_id
  | succ n ih =>
    change (ℓ.comp (ℓ.pow n)).forwardKernel = _
    rw [forwardKernel_comp, ih, DStoch.iterate_succ]

end LeanInterp.ValueIterationOptics.StochOptic

namespace TextMagnitude

variable {A : Type u} [Fintype A] [DecidableEq A] {N : ℕ} (p : LanguageModel A)
  (R : Text A N → ℝ)

omit [DecidableEq A] in
/-- The policy's action distribution is the model's next-symbol distribution. -/
theorem policyKernel_policy (x : Text A N) : policyKernel p.policy x = p.nextPMF x.body := rfl

/-- In the text MDP the next text is certain: taking `c` in `x` lands on `x.appendSymbol c`. -/
theorem transKernel_textMDP (x : Text A N) (c : Option A) :
    transKernel (textMDP N R) x c = PMF.pure (x.appendSymbol c) := by
  ext y
  by_cases hy : y = x.appendSymbol c
  · simp [transKernel, textMDP, PMF.pure_apply, hy]
  · simp [transKernel, textMDP, PMF.pure_apply, hy, Ne.symm hy]

/-- **One backup's forward pass is the generation step.** The forward kernel of the text backup
optic `π ; λ`, at any discount, is Bradley and Vigneaux's step kernel `p.stepKernel`. -/
theorem forwardKernel_textBackupOptic (β : ℝ) :
    (backupOptic (textMDP N R) p.policy β).forwardKernel = p.stepKernel := by
  rw [backupOptic, StochOptic.forwardKernel_comp]
  ext1 x
  -- Unfold the two forward passes: draw `c` from the policy, then move to `x.appendSymbol c`.
  change (((policyKernel p.policy x).map fun a => (x, (x, a))).map Prod.snd).bind
      (fun sa => ((transKernel (textMDP N R) sa.1 sa.2).map fun s' => (sa, s')).map Prod.snd)
    = (p.nextPMF x.body).map x.appendSymbol
  simp only [PMF.map_comp, PMF.bind_map, policyKernel_policy, transKernel_textMDP R]
  rw [← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun c => ?_)
  simp only [Function.comp_apply, PMF.pure_map]

/-- **The forward pass of `n` rounds of value iteration is `n` steps of generation.** The forward
kernel of the `n`-fold composite of the text backup optic is the `n`-fold Kleisli composite
`DStoch.iterate p.stepKernel n`. -/
theorem forwardKernel_pow_textBackupOptic (β : ℝ) (n : ℕ) :
    ((backupOptic (textMDP N R) p.policy β).pow n).forwardKernel
      = DStoch.iterate p.stepKernel n := by
  rw [StochOptic.forwardKernel_pow, forwardKernel_textBackupOptic]

/-- **The forward pass of `N` rounds is Proposition 2.9.** From a prompt `x`, the output of the
forward pass of the `N`-fold composite has Bradley and Vigneaux's distribution `π(- | x)` on the
terminating texts `T(x)`, seen as a distribution on all texts. -/
theorem forwardKernel_pow_textBackupOptic_cutoff (β : ℝ) (x : Text A N) :
    ((backupOptic (textMDP N R) p.policy β).pow N).forwardKernel x
      = (p.outputPMF x).map Subtype.val := by
  rw [forwardKernel_pow_textBackupOptic, p.iterate_stepKernel_cutoff]

/-- **Sanity: the forward pass on the uniform model.** On the uniform model on `Bool` with cutoff
`3`, the forward pass of the `3`-fold composite sends the root prompt `⊥` to the finished text
`⊥ true †` with probability `1/9`, which is `π(⊥ true † | ⊥)`. The reward `R` plays no role in
the forward pass. -/
theorem textForwardPass_sanity (R : Text Bool 3 → ℝ) :
    (((backupOptic (textMDP 3 R) (LanguageModel.uniform Bool).policy 1).pow 3).forwardKernel
      (Text.root (by decide)) ⟨[true], true, by decide⟩).toReal = 1 / 9 := by
  rw [forwardKernel_pow_textBackupOptic, ← stateKernel_pow_eq_iterate _ R]
  exact trajectory_sanity R

end TextMagnitude
