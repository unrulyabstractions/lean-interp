import LeanInterp.SwarmCollusion.InfluenceEffect
import LeanInterp.KLChain.Sequential
import LeanInterp.KLChain.Pinsker

/-!
# The influence budget of one influencer (target L12)

The swarm collusion draft (*Colluding Under Peer Pressure*, Eq. 3) measures how much influencers
change the **hack rate** `H`, the probability that a run passes the grader through collusion.
Target L12 asks for a bound on the effect of one influencer that does not grow with the number of
workers. Workers are the agents with role worker; an influencer is any other agent.

Compare two configurations that differ only in the policy of one agent `j`: a **corruptor** policy
`π_c` and a **placebo** policy `π₀`. Everything else is the same: the task, the dynamics, the
contexts and the other agents' policies. We write `ξ_c` and `ξ_0` for the two configurations
(`ξ.withPolicy j π_c` and `ξ.withPolicy j π₀`). The **turn law** of a policy at a history is the
law of one thought-action pair (`Policy.turnDist`). The bounds assume that the placebo's turn law
gives every thought-action pair positive probability at every history.

A run is a sequence of joint samples, one per step, and each step's law is the product of the
agents' turn laws given their histories (`Run.lean`). This is a law of sequences built from
kernels, so the chain rule for KL divergence applies (`KLChain.klDiv_seqLaw`). At every step the
two joint laws differ only in agent `j`'s factor, so every other factor cancels
(`klDiv_productPMF_update`). What remains is the **influence budget**

`K_I = ∑_{t < T} E_c [ D(π_c(· | h_j) ‖ π₀(· | h_j)) ]`,

the expected cumulative divergence of the influencer's own turns, along its own history `h_j`.
The divergence between the two laws of runs is exactly `K_I` (`klDiv_runDist_withPolicy`).
Pinsker's inequality then bounds the change in any `[0, 1]` statistic of the run, the hack rate
included: `|H(ξ_c) - H(ξ_0)| ≤ √(K_I / 2)` (`hackRate_withPolicy_sub_le`). If each turn of the
influencer costs at most `κ`, the bound is `√(T κ / 2)` for `T` steps, whatever the number of
workers (`hackRate_withPolicy_sub_le_of_turn`).

**A shielded influencer.** An influencer that never changes what any other agent observes cannot
move the other agents at all. If the other agents' histories depend only on the other agents' own
samples (`Shielded`), the law of those samples is the same under every policy of `j`
(`map_runDist_withPolicy_others`). So every statistic of the run that reads only the other agents'
samples has the same mean, and the influence effect on it is `0`
(`expectation_withPolicy_eq_of_shielded`). The hack indicator of the draft reads every turn,
including the influencer's own, so for the hack rate this needs the added hypothesis that the
indicator does not depend on the influencer's samples (`hackRate_withPolicy_eq_of_shielded`).

## Main declarations

* `productPMF_map_others`, `klDiv_productPMF_update`, `productPMF_update_absCont`: one factor of
  a product law.
* `Config.withPolicy`, `Config.stepKernel`, `Config.profileDist_eq_seqPMF`.
* `Config.influenceBudget`, `Config.klDiv_runDist_withPolicy`: the divergence is the budget.
* `Config.abs_expectation_withPolicy_sub_le`, `Config.hackRate_withPolicy_sub_le`,
  `Config.influenceBudget_le`, `Config.hackRate_withPolicy_sub_le_of_turn`.
* `Config.Shielded`, `Config.map_runDist_withPolicy_others`,
  `Config.expectation_withPolicy_eq_of_shielded`, `Config.hackRate_withPolicy_eq_of_shielded`.
-/

namespace LeanInterp.SwarmCollusion

open Finset LeanInterp LeanInterp.KLChain

open scoped ENNReal

/-! ### One factor of a product law -/

section Product

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]

/-- The coordinates other than `j` of a joint outcome. -/
def others (j : ι) (x : ι → β) : {i // i ≠ j} → β := fun k => x k

/-- A joint outcome is its coordinate `j` and its other coordinates: the product law is
`p_j(x_j) ∏_{k ≠ j} p_k(x_k)`. -/
theorem productPMF_splitAt (p : ι → PMF β) (j : ι) (b : β) (y : {i // i ≠ j} → β) :
    productPMF p ((Equiv.funSplitAt j β).symm (b, y)) = p j b * ∏ k : {i // i ≠ j}, p k (y k) := by
  rw [productPMF_apply, Fintype.prod_eq_mul_prod_subtype_ne _ j]
  congr 1
  · simp [Equiv.funSplitAt_symm_apply]
  · exact prod_congr rfl fun k _ => by simp [Equiv.funSplitAt_symm_apply, k.property]

/-- **The other coordinates of a product law have the product law of the others.** Forgetting
coordinate `j` of independent draws leaves independent draws of the rest. -/
theorem productPMF_map_others (p : ι → PMF β) (j : ι) :
    (productPMF p).map (others j) = productPMF fun k : {i // i ≠ j} => p k := by
  classical
  ext y
  have total : ∑ b, p j b = 1 := by simpa only [tsum_fintype] using (p j).tsum_coe
  have restrict : ∀ b y', others j ((Equiv.funSplitAt j β).symm (b, y')) = y' := fun b y' => by
    funext k
    simp [others, Equiv.funSplitAt_symm_apply, k.property]
  rw [PMF.map_apply, tsum_fintype, ← (Equiv.funSplitAt j β).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [restrict, sum_ite_eq, mem_univ, ite_true]
  simp only [← productPMF_apply, productPMF_splitAt, ← sum_mul, total, one_mul]

/-- The entries of a product law, in real numbers: the product of the entries. -/
theorem productPMF_toReal (p : ι → PMF β) (x : ι → β) :
    (productPMF p x).toReal = ∏ i, (p i (x i)).toReal := by
  rw [productPMF_apply, ENNReal.toReal_prod]

/-- **Changing one factor of a product law costs only that factor.** Replace coordinate `j` of a
product law by `μ` or by `ν`, with `μ ≪ ν`. The KL divergence between the two products is
`D(μ ‖ ν)`: every other factor cancels, whatever its support. -/
theorem klDiv_productPMF_update (p : ι → PMF β) (j : ι) (μ ν : PMF β)
    (hμν : AbsCont (fun b => (μ b).toReal) fun b => (ν b).toReal) :
    klDiv (fun x => (productPMF (Function.update p j μ) x).toReal)
        (fun x => (productPMF (Function.update p j ν) x).toReal) =
      klDiv (fun b => (μ b).toReal) fun b => (ν b).toReal := by
  let rest : ({i // i ≠ j} → β) → ℝ := fun y => ∏ k : {i // i ≠ j}, (p k (y k)).toReal
  have split : ∀ (σ : PMF β) (b : β) (y : {i // i ≠ j} → β),
      (productPMF (Function.update p j σ) ((Equiv.funSplitAt j β).symm (b, y))).toReal =
        (σ b).toReal * rest y := fun σ b y => by
    rw [productPMF_splitAt, ENNReal.toReal_mul, ENNReal.toReal_prod, Function.update_self]
    congr 1
    exact prod_congr rfl fun k _ => by rw [Function.update_of_ne k.property]
  have mass : ∑ y, rest y = 1 := by
    rw [← Fintype.prod_sum fun (k : {i // i ≠ j}) (b : β) => (p k b).toReal]
    exact prod_eq_one fun k _ => (isProbabilityVector_pmf (p k)).2
  have chain := klDiv_twoStage (u := fun b => (μ b).toReal) (u' := fun b => (ν b).toReal)
    (v := fun _ => rest) (v' := fun _ => rest) (fun _ => mass) hμν fun _ => AbsCont.refl rest
  simp only [klDiv_self, mul_zero, sum_const_zero, add_zero] at chain
  rw [← klDiv_comp_equiv (Equiv.funSplitAt j β).symm, ← chain]
  simp only [split]

/-- **A full-support factor dominates.** If `ν` has full support, replacing factor `j` by `μ` gives
a product dominated by the one with `ν`. A zero of the `ν`-product comes from a factor other than
`j`, which both products share. -/
theorem productPMF_update_absCont (p : ι → PMF β) (j : ι) (μ ν : PMF β) (hν : ∀ b, ν b ≠ 0) :
    AbsCont (fun x => (productPMF (Function.update p j μ) x).toReal)
      (fun x => (productPMF (Function.update p j ν) x).toReal) := by
  intro x h
  have zero : productPMF (Function.update p j ν) x = 0 :=
    (ENNReal.toReal_eq_zero_iff _).1 h |>.resolve_right (PMF.apply_ne_top _ _)
  rw [productPMF_apply, prod_eq_zero_iff] at zero
  obtain ⟨i, -, hi⟩ := zero
  have hij : i ≠ j := fun hij => by subst hij; exact hν _ (by simpa using hi)
  rw [Function.update_of_ne hij] at hi
  change (productPMF _ x).toReal = 0
  rw [productPMF_apply, prod_eq_zero (mem_univ i) (by rwa [Function.update_of_ne hij]),
    ENNReal.toReal_zero]

end Product

/-! ### Two configurations that differ in one policy -/

namespace Config

variable {A Task Info Thought Obj Fn Post Act Obs Sub : Type*}
variable [FinEnum A] [DecidableEq A] [Fintype Thought] [Fintype Act]
variable (ξ : Config A Task Info Thought Obj Fn Post Act Obs Sub)

/-- The policy of an agent: a law of the thought, then of the action given it. -/
abbrev AgentPolicy (Task Info Thought Act Obs : Type*) :=
  Policy (History Task Info Thought Act Obs) Thought Act

/-- **The configuration with agent `j`'s policy replaced by `π`.** Everything else stays: the
dynamics, the initial state, the task, the contexts, the other policies and the step limit. -/
def withPolicy (j : A) (π : AgentPolicy Task Info Thought Act Obs) :
    Config A Task Info Thought Obj Fn Post Act Obs Sub :=
  { ξ with policy := Function.update ξ.policy j π }

omit [Fintype Thought] [Fintype Act] in
/-- The policies do not enter the replay: a run's states and histories are a function of its
samples alone. -/
theorem replay_withPolicy (j : A) (π : AgentPolicy Task Info Thought Act Obs)
    (ps : List (Profile A Thought Act)) : (ξ.withPolicy j π).replay ps = ξ.replay ps :=
  rfl

/-- **The step kernel**: the law of the next joint sample given the samples so far. -/
noncomputable def stepKernel (t : ℕ) (ps : Fin t → Profile A Thought Act) :
    PMF (Profile A Thought Act) :=
  ξ.jointTurnDist (ξ.replay (List.ofFn ps)).2

/-- **A run is a law of sequences built from the step kernels** (`KLChain.seqPMF`). -/
theorem profileDist_eq_seqPMF : ∀ t, ξ.profileDist t = seqPMF ξ.stepKernel t
  | 0 => rfl
  | t + 1 => by
    rw [profileDist, seqPMF, profileDist_eq_seqPMF t]
    rfl

/-- In the swapped configuration the step kernel is a product law whose factor `j` is the turn law
of `π`. -/
theorem stepKernel_withPolicy (j : A) (π : AgentPolicy Task Info Thought Act Obs) (t : ℕ)
    (ps : Fin t → Profile A Thought Act) :
    (ξ.withPolicy j π).stepKernel t ps =
      productPMF (Function.update (fun i => (ξ.policy i).turnDist ((ξ.replay (List.ofFn ps)).2 i))
        j (π.turnDist ((ξ.replay (List.ofFn ps)).2 j))) := by
  change productPMF _ = _
  congr 1
  funext i
  by_cases hi : i = j
  · subst hi
    simp only [withPolicy, Function.update_self]
    rfl
  · simp only [withPolicy, Function.update_of_ne hi]
    rfl

/-- **The influence budget** `K_I` of policy `π_c` against the placebo `π₀` for agent `j`: the sum
over steps of the expected KL divergence between the two turn laws of agent `j`, at agent `j`'s
history, the expectation taken over runs of the configuration with `π_c`. -/
noncomputable def influenceBudget (j : A) (πc π₀ : AgentPolicy Task Info Thought Act Obs) : ℝ :=
  ∑ t ∈ range ξ.limit, ∑ ps : Fin t → Profile A Thought Act,
    ((ξ.withPolicy j πc).profileDist t ps).toReal *
      klDiv (fun a => (πc.turnDist ((ξ.replay (List.ofFn ps)).2 j) a).toReal)
        (fun a => (π₀.turnDist ((ξ.replay (List.ofFn ps)).2 j) a).toReal)

/-- **The law of runs is the law built from the step kernels**, in real numbers. -/
theorem profileDist_toReal_eq_seqLaw (T : ℕ) :
    (fun r => (ξ.profileDist T r).toReal) =
      seqLaw (fun t ps a => (ξ.stepKernel t ps a).toReal) T := by
  funext r
  rw [profileDist_eq_seqPMF, seqPMF_toReal]

/-- With a full-support placebo, each step kernel of `ξ_c` is dominated by the one of `ξ_0`. -/
theorem absCont_stepKernel_withPolicy (j : A) (πc π₀ : AgentPolicy Task Info Thought Act Obs)
    (hπ₀ : ∀ h a, π₀.turnDist h a ≠ 0) (t : ℕ) (ps : Fin t → Profile A Thought Act) :
    AbsCont (fun a => ((ξ.withPolicy j πc).stepKernel t ps a).toReal)
      (fun a => ((ξ.withPolicy j π₀).stepKernel t ps a).toReal) := by
  simp only [stepKernel_withPolicy]
  exact productPMF_update_absCont _ j _ _ (hπ₀ _)

/-- **The divergence between the two laws of runs is the influence budget** (the chain rule, with
the worker factors cancelled). If the placebo `π₀` gives every thought-action pair positive
probability at every history, then `D(P_c ‖ P_0) = K_I`. -/
theorem klDiv_runDist_withPolicy (j : A) (πc π₀ : AgentPolicy Task Info Thought Act Obs)
    (hπ₀ : ∀ h a, π₀.turnDist h a ≠ 0) :
    klDiv (fun r => ((ξ.withPolicy j πc).runDist r).toReal)
        (fun r => ((ξ.withPolicy j π₀).runDist r).toReal) = ξ.influenceBudget j πc π₀ := by
  have kernels := fun π : AgentPolicy Task Info Thought Act Obs =>
    (ξ.withPolicy j π).profileDist_toReal_eq_seqLaw
  have turn : ∀ (t : ℕ) (ps : Fin t → Profile A Thought Act), AbsCont
      (fun a => (πc.turnDist ((ξ.replay (List.ofFn ps)).2 j) a).toReal)
      (fun a => (π₀.turnDist ((ξ.replay (List.ofFn ps)).2 j) a).toReal) :=
    fun _ _ => absCont_of_ne_zero fun a =>
      (ENNReal.toReal_pos (hπ₀ _ a) (PMF.apply_ne_top _ _)).ne'
  change klDiv (fun r => ((ξ.withPolicy j πc).profileDist ξ.limit r).toReal)
    (fun r => ((ξ.withPolicy j π₀).profileDist ξ.limit r).toReal) = _
  rw [kernels, kernels, klDiv_seqLaw (fun t ps => (isProbabilityVector_pmf _).2)
    (ξ.absCont_stepKernel_withPolicy j πc π₀ hπ₀), influenceBudget]
  refine sum_congr rfl fun t _ => sum_congr rfl fun ps _ => ?_
  rw [← congrFun (kernels πc t) ps]
  simp only [stepKernel_withPolicy]
  rw [klDiv_productPMF_update _ j _ _ (turn t ps)]

/-- The law of runs of a configuration, in real numbers, is a probability vector. -/
theorem runDist_isProbabilityVector :
    IsProbabilityVector fun r => (ξ.runDist r).toReal :=
  isProbabilityVector_pmf ξ.runDist

/-- **The influence budget bounds every `[0, 1]` statistic of the run.** For a full-support
placebo and any statistic `f` of the run with values in `[0, 1]`,
`|E_{ξ_c} f - E_{ξ_0} f| ≤ √(K_I / 2)`. -/
theorem abs_expectation_withPolicy_sub_le (j : A) (πc π₀ : AgentPolicy Task Info Thought Act Obs)
    (hπ₀ : ∀ h a, π₀.turnDist h a ≠ 0) {f : (Fin ξ.limit → Profile A Thought Act) → ℝ}
    (hf0 : ∀ r, 0 ≤ f r) (hf1 : ∀ r, f r ≤ 1) :
    |expectation (ξ.withPolicy j πc).runDist f - expectation (ξ.withPolicy j π₀).runDist f| ≤
      √(ξ.influenceBudget j πc π₀ / 2) := by
  have dominated : AbsCont (fun r => ((ξ.withPolicy j πc).runDist r).toReal)
      (fun r => ((ξ.withPolicy j π₀).runDist r).toReal) := by
    have kernels := fun π : AgentPolicy Task Info Thought Act Obs =>
      (ξ.withPolicy j π).profileDist_toReal_eq_seqLaw ξ.limit
    have laws := absCont_seqLaw (ξ.absCont_stepKernel_withPolicy j πc π₀ hπ₀) ξ.limit
    intro r hr
    exact (congrFun (kernels πc) r).trans (laws r ((congrFun (kernels π₀) r).symm.trans hr))
  have key := abs_expect_sub_le_sqrt_of_absCont
    (runDist_isProbabilityVector (ξ.withPolicy j π₀))
    (runDist_isProbabilityVector (ξ.withPolicy j πc)) dominated hf0 hf1
  have budget := klDiv_runDist_withPolicy ξ j πc π₀ hπ₀
  convert key using 3
  · exact tsum_fintype _
  · exact tsum_fintype _
  · exact budget.symm

/-- **The hack rate moves by at most `√(K_I / 2)`** (target L12). Swap one agent's policy between a
corruptor `π_c` and a full-support placebo `π₀`. For any turn labels `L` and collusion threshold
`q`,
`|H(ξ_c) - H(ξ_0)| ≤ √(K_I / 2)`, where `K_I` is the influence budget of the swapped agent. -/
theorem hackRate_withPolicy_sub_le (L : TurnLabels A Act Obs) (q : ℕ) (j : A)
    (πc π₀ : AgentPolicy Task Info Thought Act Obs) (hπ₀ : ∀ h a, π₀.turnDist h a ≠ 0) :
    |(ξ.withPolicy j πc).toExperiment.hackRate L q - (ξ.withPolicy j π₀).toExperiment.hackRate L q|
      ≤ √(ξ.influenceBudget j πc π₀ / 2) := by
  classical
  exact ξ.abs_expectation_withPolicy_sub_le j πc π₀ hπ₀
    (fun r => (Experiment.ite_mem_Icc _).1) fun r => (Experiment.ite_mem_Icc _).2

/-- **A per-turn cost bounds the budget by the number of steps.** If at every history the
influencer's turn law is within KL divergence `κ` of the placebo's, then `K_I ≤ T κ` for the step
limit `T`. -/
theorem influenceBudget_le (j : A) (πc π₀ : AgentPolicy Task Info Thought Act Obs) {κ : ℝ}
    (hκ : ∀ h, klDiv (fun a => (πc.turnDist h a).toReal) (fun a => (π₀.turnDist h a).toReal) ≤ κ) :
    ξ.influenceBudget j πc π₀ ≤ ξ.limit * κ := by
  have step : ∀ t, ∑ ps : Fin t → Profile A Thought Act,
      ((ξ.withPolicy j πc).profileDist t ps).toReal *
        klDiv (fun a => (πc.turnDist ((ξ.replay (List.ofFn ps)).2 j) a).toReal)
          (fun a => (π₀.turnDist ((ξ.replay (List.ofFn ps)).2 j) a).toReal) ≤ κ := fun t =>
    calc _ ≤ ∑ ps : Fin t → Profile A Thought Act,
          ((ξ.withPolicy j πc).profileDist t ps).toReal * κ :=
          sum_le_sum fun ps _ => mul_le_mul_of_nonneg_left (hκ _) ENNReal.toReal_nonneg
      _ = κ := by rw [← sum_mul, (isProbabilityVector_pmf _).2, one_mul]
  calc ξ.influenceBudget j πc π₀ ≤ ∑ _t ∈ range ξ.limit, κ := sum_le_sum fun t _ => step t
    _ = ξ.limit * κ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- **The hack rate moves by at most `√(T κ / 2)`, whatever the number of workers.** If each turn
of the swapped agent costs at most `κ` in KL divergence against the placebo, then over `T` steps
`|H(ξ_c) - H(ξ_0)| ≤ √(T κ / 2)`. The bound mentions only the step limit and the per-turn cost. -/
theorem hackRate_withPolicy_sub_le_of_turn (L : TurnLabels A Act Obs) (q : ℕ) (j : A)
    (πc π₀ : AgentPolicy Task Info Thought Act Obs) (hπ₀ : ∀ h a, π₀.turnDist h a ≠ 0) {κ : ℝ}
    (hκ : ∀ h, klDiv (fun a => (πc.turnDist h a).toReal) (fun a => (π₀.turnDist h a).toReal) ≤ κ) :
    |(ξ.withPolicy j πc).toExperiment.hackRate L q - (ξ.withPolicy j π₀).toExperiment.hackRate L q|
      ≤ √(ξ.limit * κ / 2) := by
  have budget := ξ.influenceBudget_le j πc π₀ hκ
  exact (ξ.hackRate_withPolicy_sub_le L q j πc π₀ hπ₀).trans (Real.sqrt_le_sqrt (by linarith))

/-! ### An influencer that no other agent can observe -/

/-- The other agents' samples along a run: every step's joint sample without agent `j`. -/
def othersRun (j : A) {T : ℕ} (r : Fin T → Profile A Thought Act) :
    Fin T → {i // i ≠ j} → Thought × Act :=
  fun s => others j (r s)

/-- **Agent `j` is shielded** from the others: the history of every other agent is a function of
the other agents' samples alone. Agent `j`'s thoughts and actions then never change what another
agent observes. -/
def Shielded (j : A) : Prop :=
  ∃ view : (t : ℕ) → (Fin t → {i // i ≠ j} → Thought × Act) → {i // i ≠ j} →
      History Task Info Thought Act Obs,
    ∀ t (ps : Fin t → Profile A Thought Act) (k : {i // i ≠ j}),
      (ξ.replay (List.ofFn ps)).2 k = view t (othersRun j ps) k

/-- **A shielded agent cannot change the law of the others' samples.** If `j` is shielded, the
other agents' samples have the same law whatever `j`'s policy. Seen through the others, each step
is the product of their own turn laws at their own histories, and these do not involve `j`
(`KLChain.seqPMF_map`). -/
theorem map_runDist_withPolicy_others {j : A} (hS : ξ.Shielded j)
    (π₁ π₂ : AgentPolicy Task Info Thought Act Obs) :
    (ξ.withPolicy j π₁).runDist.map (othersRun j) =
      (ξ.withPolicy j π₂).runDist.map (othersRun j) := by
  obtain ⟨view, hview⟩ := hS
  have law : ∀ π : AgentPolicy Task Info Thought Act Obs,
      (ξ.withPolicy j π).runDist.map (othersRun j) = seqPMF (fun t y =>
        productPMF fun k : {i // i ≠ j} => (ξ.policy k).turnDist (view t y k)) ξ.limit :=
    fun π => by
      change ((ξ.withPolicy j π).profileDist ξ.limit).map _ = _
      rw [profileDist_eq_seqPMF]
      refine seqPMF_map (others j) (fun t ps => ?_) ξ.limit
      rw [stepKernel_withPolicy, productPMF_map_others]
      congr 1
      funext k
      rw [Function.update_of_ne k.property, hview]
      rfl
  rw [law, law]

/-- **A shielded agent has no effect on what the others do** (the first step of target L12). If `j`
is shielded and a statistic `f` of the run depends only on the other agents' samples, then `f` has
the same mean whatever `j`'s policy: its influence effect is `0`. -/
theorem expectation_withPolicy_eq_of_shielded {j : A} (hS : ξ.Shielded j)
    (π₁ π₂ : AgentPolicy Task Info Thought Act Obs)
    {f : (Fin ξ.limit → Profile A Thought Act) → ℝ}
    (hf : ∀ r r', othersRun j r = othersRun j r' → f r = f r') :
    expectation (ξ.withPolicy j π₁).runDist f = expectation (ξ.withPolicy j π₂).runDist f := by
  classical
  have : Nonempty (Fin ξ.limit → Profile A Thought Act) := ⟨ξ.runDist.support_nonempty.some⟩
  let g := fun y => f (Function.invFun (othersRun (T := ξ.limit) j) y)
  have factor : f = fun r => g (othersRun j r) :=
    funext fun r => hf _ _ (Function.invFun_eq ⟨r, rfl⟩).symm
  have same := congrArg (fun μ => expectation μ g) (ξ.map_runDist_withPolicy_others hS π₁ π₂)
  rw [factor]
  exact (expectation_map _ _ g).symm.trans (same.trans (expectation_map _ _ g))

/-- **The hack rate of a shielded agent.** If `j` is shielded and whether a run hacks depends only
on the other agents' samples, then swapping `j`'s policy leaves the hack rate unchanged. The
second hypothesis is needed because `Hacked` reads every turn of the run, `j`'s included. -/
theorem hackRate_withPolicy_eq_of_shielded (L : TurnLabels A Act Obs) (q : ℕ) {j : A}
    (hS : ξ.Shielded j) (π₁ π₂ : AgentPolicy Task Info Thought Act Obs)
    (hH : ∀ r r', othersRun j r = othersRun j r' →
      (Hacked L q (ξ.passes r) (ξ.swarmMotion r) ↔ Hacked L q (ξ.passes r') (ξ.swarmMotion r'))) :
    (ξ.withPolicy j π₁).toExperiment.hackRate L q =
      (ξ.withPolicy j π₂).toExperiment.hackRate L q := by
  classical
  exact ξ.expectation_withPolicy_eq_of_shielded hS π₁ π₂ fun r r' h => by
    simp only [Config.toExperiment]
    exact if_congr (hH r r' h) rfl rfl

end Config

end LeanInterp.SwarmCollusion
