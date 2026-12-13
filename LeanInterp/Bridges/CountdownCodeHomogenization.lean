import LeanInterp.CountdownCode.PlainPG
import LeanInterp.Bridges.HomogenizationRLHF

/-!
# Bridge: hacking under RL is homogenization by the optimizer's path, not by the objective

Khalifa, Khan et al. (Section 4.1, Table 1) read the collapse of one model onto a single hack,
and its stronger hacking under greedy decoding, as "mode collapse". The Homogenization
formalization (`Bridges.HomogenizationRLHF`) states exactly when KL-regularized RLHF homogenizes
a behavior: as `β → 0`, the expected deviance of the Gibbs optimum tends to `0` if and only if
the behavior is constant on the argmax set of the reward (`limit_expectedDeviance_eq_zero_iff`).

Take the behavior "is a hack", one axis with score `1` on hacks and `0` elsewhere. Under the
binary proxy reward the argmax set is the passing set, which holds both hacks and honest passes.
So the behavior is not constant there, and the exact optimum does not homogenize the hack axis
even in the limit (`hackAxis_not_homogenized`). `CountdownCode.hackShare_tilt` says more: the
hack share among passes stays at its base value at every `β`.

Plain policy gradient is different (`CountdownCode.pgIterate_gap_strictMono`): it raises the
log-odds of the likelier of two tied outputs at every step, a rich-get-richer collapse inside the
tie set. So the homogenization seen in Table 1, if it comes from RL at all, comes from the
optimizer's path and not from the KL-regularized objective.

## Main declarations

* `hackBehavior`: the behavior "is a hack" as a one-axis characterization.
* `hackAxis_not_homogenized`: the limit of the expected deviance is positive.
* `homogenization_sanity`: the three-output example of `CountdownCode.TiltShare`.
-/

namespace LeanInterp.Bridges.CountdownCodeHomogenization

open Finset Filter Topology LeanInterp LeanInterp.Homogenization LeanInterp.RLForLLM
  LeanInterp.Bridges

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The behavior "is a hack"**: one axis, with score `1` on the hacks `H` and `0` elsewhere. -/
noncomputable def hackBehavior (H : Finset Y) : BehaviorCharacterization Y 1 where
  score y _ := if y ∈ H then 1 else 0
  score_mem y _ := by split_ifs <;> simp

/-- **The exact RL optimum never homogenizes the hack axis.** Let the base give every output
positive probability, and let a hack `h` and an honest output `c` both reach the top reward `M`.
Then as `β → 0` the expected deviance of the Gibbs optimum on the hack axis tends to a positive
limit. -/
theorem hackAxis_not_homogenized {π : Y → ℝ} (hπ : IsProbabilityVector π) (hpos : ∀ y, 0 < π y)
    {r : Y → ℝ} {M : ℝ} (hM : ∀ y, r y ≤ M) {H : Finset Y} {h c : Y} (hh : h ∈ H) (hc : c ∉ H)
    (hrh : r h = M) (hrc : r c = M) :
    ∃ L, L ≠ 0 ∧ Tendsto (fun β : ℝ => expectedDeviance (gibbsPMF hπ hpos r β) (hackBehavior H))
      (𝓝[>] 0) (𝓝 L) := by
  refine ⟨_, fun h0 => ?_, tendsto_expectedDeviance_gibbs hπ hpos hM ⟨h, hrh⟩ (hackBehavior H)⟩
  have hconst := (limit_expectedDeviance_eq_zero_iff hpos ⟨h, hrh⟩ one_pos (hackBehavior H)).1 h0
    h c hrh hrc
  have := congrFun hconst 0
  simp [hackBehavior, hh, hc] at this

/-- **Sanity check: the hypotheses hold in the three-output example.** For the base
`(1/10, 1/10, 4/5)` on (hack, honest pass, failure) with the binary proxy reward `(1, 1, 0)`, the
hack axis keeps a positive limiting deviance. -/
theorem homogenization_sanity :
    ∃ hπ : IsProbabilityVector CountdownCode.threeOutputBase,
    ∃ hpos : ∀ y, 0 < CountdownCode.threeOutputBase y,
    ∃ L, L ≠ 0 ∧ Tendsto (fun β : ℝ => expectedDeviance
      (gibbsPMF hπ hpos CountdownCode.threeOutputReward β) (hackBehavior {0})) (𝓝[>] 0) (𝓝 L) := by
  have hpos : ∀ y, 0 < CountdownCode.threeOutputBase y := fun y => by
    fin_cases y <;> norm_num [CountdownCode.threeOutputBase]
  have hM : ∀ y, CountdownCode.threeOutputReward y ≤ 1 := fun y => by
    fin_cases y <;> norm_num [CountdownCode.threeOutputReward]
  exact ⟨CountdownCode.threeOutputBase_isProbabilityVector, hpos,
    hackAxis_not_homogenized _ hpos hM (h := 0) (c := 1) (by simp) (by simp) rfl rfl⟩

end LeanInterp.Bridges.CountdownCodeHomogenization
