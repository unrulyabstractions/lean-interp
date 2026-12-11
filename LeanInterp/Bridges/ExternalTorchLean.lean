import LeanInterp.Common.MDP
import LeanInterp.External.TorchLean.MDP

/-!
# Bridge: TorchLean's MDPs and our finite MDPs

TorchLean (arXiv:2602.22631) defines discounted MDPs with probability rows, the Bellman operator of
a deterministic policy, and the Bellman optimality operator. Our `Common/MDP.lean` defines finite
MDPs with stochastic policies and the value `V^π` as a discounted sum. This file proves that the two
agree where they overlap, and where they differ.

## Main declarations

* `FiniteMDP.toTorch`: a finite MDP as a TorchLean MDP, with no terminal pairs.
* `actionValue_value_eq_qValue`: TorchLean's action value of `V^π` is our `Q^π`.
* `bellmanPolicy_value`, `eq_value_of_bellmanPolicy`: our value of a deterministic policy is a fixed
  point of TorchLean's `bellmanPolicy`, and the only one.
* `sum_policy_qValue_le_bellmanMax`: one step of any policy against `Q^π` is at most TorchLean's
  Bellman optimality operator applied to `V^π`.
* `terminal_actionValue_shift`, `finite_actionValue_shift`: where they differ. A TorchLean terminal
  pair ignores the next-state values. A finite MDP with positive discount does not. So terminal
  pairs are not finite MDPs.
* `example_bellmanPolicy`: the equivalence on the two-state `chainMDP`.
-/

namespace LeanInterp.Bridges

open LeanInterp LeanInterp.External.TorchLean Finset

variable {S A : Type*} [Fintype S] [Fintype A]

/-- **A finite MDP as a TorchLean MDP.** The rows, rewards and discount are the same. No pair is
terminal. -/
def _root_.LeanInterp.FiniteMDP.toTorch (M : FiniteMDP S A) : TorchMDP S A where
  transition := M.trans
  reward := M.reward
  discount := M.discount

/-- **A deterministic policy as a stationary policy** that puts all its weight on `p s` in state
`s`. -/
def pointPolicy [DecidableEq A] (p : S → A) : StationaryPolicy S A where
  prob s a := if p s = a then 1 else 0
  prob_nonneg s a := by split_ifs <;> norm_num
  prob_sum s := by simp

/-- **TorchLean's action value of `V^π` is our `Q^π`.** -/
theorem actionValue_value_eq_qValue [DecidableEq S] (M : FiniteMDP S A)
    (π : StationaryPolicy S A) (s : S) (a : A) :
    M.toTorch.actionValue (M.value π) s a = M.qValue π s a := by
  simp [TorchMDP.actionValue, TorchMDP.expectedNextValue, discountedBackup, FiniteMDP.toTorch,
    FiniteMDP.qValue]

/-- **Our value of a deterministic policy is a fixed point of TorchLean's `bellmanPolicy`.** -/
theorem bellmanPolicy_value [DecidableEq S] [DecidableEq A] (M : FiniteMDP S A) (p : S → A) :
    M.toTorch.bellmanPolicy p (M.value (pointPolicy p)) = M.value (pointPolicy p) := by
  funext s
  have h := M.value_eq_sum_qValue (pointPolicy p) s
  have hsum : ∑ a, (pointPolicy p).prob s a * M.qValue (pointPolicy p) s a =
      M.qValue (pointPolicy p) s (p s) := by
    simp [pointPolicy]
  change M.toTorch.actionValue (M.value (pointPolicy p)) s (p s) = M.value (pointPolicy p) s
  rw [actionValue_value_eq_qValue, h, hsum]

/-- **It is the only fixed point.** Any `w` with `bellmanPolicy p w = w` is our value of the
deterministic policy `p`. -/
theorem eq_value_of_bellmanPolicy [DecidableEq S] [DecidableEq A] (M : FiniteMDP S A)
    (p : S → A) {w : S → ℝ}
    (hw : M.toTorch.bellmanPolicy p w = w) (s : S) : w s = M.value (pointPolicy p) s := by
  refine M.eq_value_of_bellman (pointPolicy p) (fun s => ?_) s
  have h := congrFun hw s
  have hsum : ∑ a, (pointPolicy p).prob s a *
      (M.reward s a + M.discount * ∑ s', M.trans s a s' * w s') =
      M.reward s (p s) + M.discount * ∑ s', M.trans s (p s) s' * w s' := by
    simp [pointPolicy]
  rw [hsum, ← h]
  simp [TorchMDP.bellmanPolicy, TorchMDP.actionValue, TorchMDP.expectedNextValue,
    discountedBackup, FiniteMDP.toTorch]

/-- **Policy improvement against the optimality operator.** One step of any stochastic policy `π'`
followed by `π` earns at most what TorchLean's `bellmanMax` gives at `V^π`. -/
theorem sum_policy_qValue_le_bellmanMax [DecidableEq S] [Nonempty A] (M : FiniteMDP S A)
    (π π' : StationaryPolicy S A) (s : S) :
    ∑ a, π'.prob s a * M.qValue π s a ≤ M.toTorch.bellmanMax (M.value π) s := by
  have hle : ∀ a, M.qValue π s a ≤ M.toTorch.bellmanMax (M.value π) s := fun a => by
    rw [← actionValue_value_eq_qValue]
    exact Finset.le_sup' (M.toTorch.actionValue (M.value π) s) (Finset.mem_univ a)
  calc ∑ a, π'.prob s a * M.qValue π s a
      ≤ ∑ a, π'.prob s a * M.toTorch.bellmanMax (M.value π) s :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hle a) (π'.prob_nonneg s a)
    _ = M.toTorch.bellmanMax (M.value π) s := by rw [← Finset.sum_mul, π'.prob_sum, one_mul]

omit [Fintype A] in
/-- **A TorchLean terminal pair ignores the next-state values.** Adding a constant to the values
does not change the action value of a pair with `terminated s a = true`. -/
theorem terminal_actionValue_shift (mdp : TorchMDP S A) (v : S → ℝ) (c : ℝ) (s : S) (a : A)
    (h : mdp.terminated s a = true) :
    mdp.actionValue (fun s' => v s' + c) s a = mdp.actionValue v s a := by
  simp [TorchMDP.actionValue, discountedBackup, h]

/-- **A finite MDP does not.** Adding `c` to the values adds `γ c` to the action value, because the
rows sum to `1`. -/
theorem finite_actionValue_shift (M : FiniteMDP S A) (v : S → ℝ) (c : ℝ) (s : S) (a : A) :
    M.toTorch.actionValue (fun s' => v s' + c) s a =
      M.toTorch.actionValue v s a + M.discount * c := by
  simp only [TorchMDP.actionValue, TorchMDP.expectedNextValue, discountedBackup,
    FiniteMDP.toTorch, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, M.trans_sum s a,
    one_mul, Bool.false_eq_true, ite_false]
  ring

/-- **The difference is real.** If a TorchLean MDP has a terminal pair and a finite MDP has positive
discount, they cannot have the same action value at that pair: shifting the values by `1` changes
one and not the other. So TorchLean's MDPs with terminal pairs are not finite MDPs. -/
theorem terminal_not_finite (mdp : TorchMDP S A) (M : FiniteMDP S A) (s : S) (a : A)
    (hterm : mdp.terminated s a = true) (hγ : 0 < M.discount) :
    ¬ ∀ v : S → ℝ, mdp.actionValue v s a = M.toTorch.actionValue v s a := by
  intro h
  have h1 := h (fun _ => 0)
  have h2 := h (fun _ => 1)
  have e1 := terminal_actionValue_shift mdp (fun _ => 0) 1 s a hterm
  have e2 := finite_actionValue_shift M (fun _ => 0) 1 s a
  simp only [zero_add] at e1 e2
  linarith

/-- **Sanity: the equivalence on a concrete chain.** On the two-state `chainMDP` of
`Common/MDP.lean`, every deterministic policy has a value that TorchLean's `bellmanPolicy` fixes. -/
theorem example_bellmanPolicy (p : Fin 2 → Fin 2) :
    chainMDP.toTorch.bellmanPolicy p (chainMDP.value (pointPolicy p)) =
      chainMDP.value (pointPolicy p) :=
  bellmanPolicy_value chainMDP p

end LeanInterp.Bridges
