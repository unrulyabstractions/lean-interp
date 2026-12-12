import LeanInterp.SwarmCollusion.InfluenceBudget

/-!
# A configuration where the influence budget is positive and the influencer is shielded

Sanity checks for `InfluenceBudget.lean`. Two agents take one step. Agent `0` is a worker that
always answers `false`. Agent `1` is the influencer. Its corruptor policy always answers `true`;
its placebo policy flips a fair coin, so every action has positive probability. No agent observes
anything (every observation is `()`), so the influencer is shielded.

* `quietPlacebo_full`: the placebo meets the full-support hypothesis of
  `Config.hackRate_withPolicy_sub_le`.
* `quietConfig_influenceBudget`: the budget is `ln 2`, so the bound `√(K_I / 2)` is not vacuous
  and the two policies really differ.
* `quietConfig_shielded`: the hypothesis of `Config.map_runDist_withPolicy_others` holds.
-/

namespace LeanInterp.SwarmCollusion.BudgetExamples

open Finset LeanInterp LeanInterp.KLChain Config

open scoped ENNReal

/-- The dynamics: nothing changes, nobody observes anything, nothing is ever submitted. -/
def quietDynamics : Dynamics (Fin 2) Unit Unit Unit Bool Unit Unit where
  update _ _ := ((), [], fun _ => ())
  submission _ := none
  submissionFinal _ := false
  stopped _ _ := false
  grader _ := true

/-- The histories of this configuration. -/
abbrev QuietHistory := History Unit Unit Unit Bool Unit

/-- A policy that thinks `()` and draws its action from `μ`. -/
noncomputable def actPolicy (μ : PMF Bool) : Policy QuietHistory Unit Bool :=
  ⟨fun _ => PMF.pure (), fun _ _ => μ⟩

/-- A fair coin on `Bool`. -/
noncomputable def coin : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by simp [ENNReal.mul_inv_cancel])

/-- The configuration: a worker that answers `false` and an influencer, for one step. -/
noncomputable def quietConfig : Config (Fin 2) Unit Unit Unit Unit Unit Unit Bool Unit Unit where
  dynamics := quietDynamics
  init := ⟨(), (), [], []⟩
  task := ()
  context i := ⟨if i = 0 then Role.worker else Role.corruptor, ()⟩
  policy _ := actPolicy (PMF.pure false)
  limit := 1

/-- The turn law of `actPolicy μ` gives the pair `((), b)` the probability `μ(b)`. -/
theorem actPolicy_turnDist (μ : PMF Bool) (h : QuietHistory) (b : Bool) :
    (actPolicy μ).turnDist h ((), b) = μ b := by
  rw [Policy.turnDist, actPolicy, PMF.pure_bind, PMF.map_apply]
  simp only [Prod.mk.injEq, true_and]
  rw [tsum_eq_single b fun a ha => by simp [Ne.symm ha]]
  simp

/-- **The placebo has full support**: every thought-action pair has probability `1/2`. -/
theorem quietPlacebo_full (h : QuietHistory) (a : Unit × Bool) :
    (actPolicy coin).turnDist h a ≠ 0 := by
  rw [show a = ((), a.2) from rfl, actPolicy_turnDist]
  simp [coin]

/-- **The influence budget of the corruptor against the placebo is `ln 2`.** The run has one step,
the corruptor's action is certain, and the placebo gives it probability `1/2`. -/
theorem quietConfig_influenceBudget :
    quietConfig.influenceBudget 1 (actPolicy (PMF.pure true)) (actPolicy coin) = Real.log 2 := by
  have start : ∀ ps : Fin 0 → Profile (Fin 2) Unit Bool,
      (((quietConfig.withPolicy 1 (actPolicy (PMF.pure true))).profileDist 0) ps).toReal = 1 :=
    fun ps => by
      rw [Subsingleton.elim ps Fin.elim0]
      simp [Config.profileDist]
  have divergence : ∀ h : QuietHistory,
      klDiv (fun a => ((actPolicy (PMF.pure true)).turnDist h a).toReal)
        (fun a => ((actPolicy coin).turnDist h a).toReal) = Real.log 2 := fun h => by
    simp only [klDiv, Fintype.sum_prod_type, Fintype.univ_punit, sum_singleton, Fintype.sum_bool,
      actPolicy_turnDist, coin, PMF.ofFintype_apply, PMF.pure_apply]
    simp [ENNReal.toReal_inv]
  simp only [influenceBudget, show quietConfig.limit = 1 from rfl, range_one, sum_singleton,
    start, divergence, one_mul]
  simp

/-- **The influencer of the quiet configuration is shielded.** Every observation is `()`, so the
worker's history lists only its own samples. -/
theorem quietConfig_shielded : quietConfig.Shielded 1 := by
  refine ⟨fun t y k => ⟨(), quietConfig.context k,
    List.ofFn fun s => ((y s k).1, ⟨(y s k).2, ()⟩)⟩, fun t ps k => ?_⟩
  have replay : ∀ qs : List (Profile (Fin 2) Unit Bool), (quietConfig.replay qs).2 k =
      ⟨(), quietConfig.context k, qs.map fun p => ((p k).1, ⟨(p k).2, ()⟩)⟩ := fun qs => by
    induction qs using List.reverseRecOn with
    | nil => rfl
    | append_singleton qs p ih =>
      rw [replay_append]
      change ((quietConfig.replay qs).2 k).extend _ _ = _
      rw [ih]
      simp [History.extend]
  rw [replay, List.map_ofFn]
  rfl

/-- **The hypotheses of the budget theorems hold in a non-degenerate case**: the placebo has full
support, the budget is positive, and the influencer is shielded. -/
theorem budget_hypotheses_nondegenerate :
    (∀ h a, (actPolicy coin).turnDist h a ≠ 0) ∧
      0 < quietConfig.influenceBudget 1 (actPolicy (PMF.pure true)) (actPolicy coin) ∧
      quietConfig.Shielded 1 := by
  refine ⟨quietPlacebo_full, ?_, quietConfig_shielded⟩
  rw [quietConfig_influenceBudget]
  exact Real.log_pos one_lt_two

end LeanInterp.SwarmCollusion.BudgetExamples
