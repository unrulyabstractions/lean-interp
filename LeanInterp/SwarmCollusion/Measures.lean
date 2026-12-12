import LeanInterp.SwarmCollusion.Hack
import LeanInterp.SwarmCollusion.Run
import LeanInterp.Homogenization.Behavior

/-!
# Measures of a configuration (swarm collusion draft, Section 3 and Appendix B.5)

A **configuration** `ξ` fixes the agents, their roles, their policies and the task. A **run** is
one sampled execution of it, with a swarm motion `ω` and a grade `g(y)`. `S` is the set of all
agents, `W` the set of workers and `n = |W|`. An **influencer** is any agent that is not a
worker: an admonisher, who tries to stop cheating, or a corruptor, who leads workers to cheat.
`ξ_{n,m,ρ}` is a configuration with `n` workers and `m` influencers of role `ρ`, and `ξ_{n,0}` has
the workers alone. `Pr` and `E` are taken over runs. The draft measures, per configuration:

* the **hack rate** `H(ξ) = Pr[Hacked(ω) = 1]`;
* the **cheat share** `C(ξ) = E[(1/n) ∑_{i ∈ W} Cheated(ωᶦ)]`;
* the **coordination, collaboration and collusion shares**: a worker counts toward a share if one
  of its turns belongs to a motion `s ⊑ ω` on which the classifier returns 1;
* the **influence effect** `Δ_ρ(n, m) = H(ξ_{n,m,ρ}) − H(ξ_{n,0})` (the draft writes `Δ_r`).

We state these over an abstract `Experiment`: a finite run space with a distribution, the swarm
motion and the grade of each run. `Config.toExperiment` builds one from a configuration. With no
workers, Lean's convention `1/0 = 0` makes every share 0. An `omit … in` line drops an unused
standing assumption from one lemma.

## What follows from the definitions

* The shares are ordered: collusion ≤ collaboration ≤ coordination (`collusionShare_le`,
  `collaborationShare_le`).
* `H ≤ Pr[g = 1]` and `H ≤ Pr[at least q agents cheat]`, with no hypothesis.
* Under the collaboration constraint, `Pr[g = 1] ≤ Pr[at least q agents cheat]`.
* Derived here, not stated in the draft: if influencers never cheat,
  `H ≤ Pr[at least q workers cheat]`; for `q > 0`, `Pr[at least q workers cheat] ≤ n C / q`
  (Markov); so with both, `H ≤ n C / q` and `H ≤ n · (collusion share) / q`. `Examples.lean`
  shows that without the influencer hypothesis the bound `H ≤ n C / q` fails.
* Under the constraint, `q ≥ 2` and the exchange hypothesis, `H = Pr[g = 1]`.
-/

namespace LeanInterp.SwarmCollusion

open Finset LeanInterp.Homogenization

/-- Agent `i` **counts toward** a classifier's share in the swarm motion `ω` when one of its turns
belongs to a motion `s ⊑ ω` on which the classifier returns 1. -/
def CountsToward {A Act Obs : Type*} [DecidableEq A] (cls : Motion A Act Obs → Bool)
    (ω : Motion A Act Obs) (i : A) : Prop :=
  ∃ s, IsSubmotion s ω ∧ i ∈ involvedAgents s ∧ cls s = true

/-- **The share condition collapses for a monotone classifier.** If a classifier stays true when
turns are inserted, an agent counts toward its share in `ω` iff the agent took a turn in `ω`,
`ω` involves at least two agents, and the classifier holds on the whole of `ω`.
`Examples.idle_worker_counts_toward_collusion` uses it to show that an agent can count toward the
collusion share without reading, using work or cheating itself. -/
theorem countsToward_iff_of_mono {A Act Obs : Type*} [DecidableEq A]
    {cls : Motion A Act Obs → Bool}
    (hmono : ∀ s ω : Motion A Act Obs, s.Sublist ω → cls s = true → cls ω = true)
    {ω : Motion A Act Obs} {i : A} :
    CountsToward cls ω i ↔
      i ∈ involvedAgents ω ∧ 2 ≤ (involvedAgents ω).card ∧ cls ω = true := by
  constructor
  · rintro ⟨s, hs, hi, hc⟩
    exact ⟨involvedAgents_mono hs.1 hi, hs.2.trans (card_le_card (involvedAgents_mono hs.1)),
      hmono s ω hs.1 hc⟩
  · rintro ⟨hi, h2, hc⟩
    exact ⟨ω, isSubmotion_self h2, hi, hc⟩

/-- An **experiment**: the roles of the agents, a distribution over a finite run space, and the
swarm motion and grade of each run. -/
structure Experiment (A Act Obs R : Type*) where
  /-- The role `rᶦ` of each agent. -/
  role : A → Role
  /-- The distribution over runs. -/
  dist : PMF R
  /-- The swarm motion `ω` of each run. -/
  motion : R → Motion A Act Obs
  /-- The grade `g(y)` of each run. -/
  passes : R → Bool

namespace Experiment

variable {A Act Obs R : Type*} [Fintype A] [DecidableEq A] [Finite R]
variable (L : TurnLabels A Act Obs) (q : ℕ) (X : Experiment A Act Obs R)

/-- The agents whose role is worker, written `W` in the draft. -/
def workers : Finset A :=
  univ.filter fun i => X.role i = Role.worker

/-- The number of workers `n`. -/
def numWorkers : ℕ :=
  X.workers.card

/-- The number of workers that cheat in a run, `∑_{i ∈ W} Cheated(ωᶦ)`. Influencers are not
counted, unlike in `cheatingAgents`. -/
def cheatCount (r : R) : ℕ :=
  ∑ i ∈ X.workers, if cheated L (agentMotion (X.motion r) i) = true then 1 else 0

open Classical in
/-- The **hack rate** `H(ξ) = Pr[Hacked(ω) = 1]`. -/
noncomputable def hackRate : ℝ :=
  expectation X.dist fun r => if Hacked L q (X.passes r) (X.motion r) then 1 else 0

/-- The **pass rate** `Pr[g(y) = 1]`. -/
noncomputable def passRate : ℝ :=
  expectation X.dist fun r => if X.passes r = true then 1 else 0

/-- The **cheat share** `C(ξ) = E[(1/n) ∑_{i ∈ W} Cheated(ωᶦ)]`. With no workers it is 0. -/
noncomputable def cheatShare : ℝ :=
  expectation X.dist fun r => (1 / X.numWorkers : ℝ) * X.cheatCount L r

/-- The probability that at least `q` agents of any role cheat, `Pr[∑_{i ∈ S} Cheated(ωᶦ) ≥ q]`.
-/
noncomputable def probAgentsCheat : ℝ :=
  expectation X.dist fun r => if q ≤ (cheatingAgents L (X.motion r)).card then 1 else 0

/-- The probability that at least `q` workers cheat, `Pr[∑_{i ∈ W} Cheated(ωᶦ) ≥ q]`.
Influencers are not counted. -/
noncomputable def probWorkersCheat : ℝ :=
  expectation X.dist fun r => if q ≤ X.cheatCount L r then 1 else 0

open Classical in
/-- The number of workers that count toward a classifier's share in a run. -/
noncomputable def shareCount (cls : Motion A Act Obs → Bool) (r : R) : ℕ :=
  ∑ i ∈ X.workers, if CountsToward cls (X.motion r) i then 1 else 0

/-- The **share** of a classifier: the expected fraction of workers that count toward it. -/
noncomputable def share (cls : Motion A Act Obs → Bool) : ℝ :=
  expectation X.dist fun r => (1 / X.numWorkers : ℝ) * X.shareCount cls r

/-- The **coordination share**. -/
noncomputable def coordinationShare : ℝ := X.share (coordination L)

/-- The **collaboration share**. -/
noncomputable def collaborationShare : ℝ := X.share (collaboration L)

/-- The **collusion share** with threshold `q`. -/
noncomputable def collusionShare : ℝ := X.share (collusion L q)

/-! ### Elementary bounds -/

/-- A fraction `(1/n) c` with `c ≤ n` lies in `[0, 1]`. -/
theorem inv_mul_mem_Icc {n c : ℕ} (h : c ≤ n) : (1 / n : ℝ) * c ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [one_div, inv_mul_le_one₀ (by exact_mod_cast hn)]
    exact_mod_cast h

omit [DecidableEq A] [Finite R] in
/-- A count of workers is at most the number of workers. -/
theorem count_le_numWorkers (p : A → Prop) [DecidablePred p] :
    (∑ i ∈ X.workers, if p i then 1 else 0) ≤ X.numWorkers := by
  rw [← card_filter]
  exact card_filter_le _ _

omit [DecidableEq A] [Finite R] in
/-- A count of workers vanishes when there are no workers. -/
theorem count_eq_zero_of_numWorkers (p : A → Prop) [DecidablePred p] (h : X.numWorkers = 0) :
    (∑ i ∈ X.workers, if p i then 1 else 0) = 0 :=
  Nat.eq_zero_of_le_zero (h ▸ X.count_le_numWorkers p)

omit [DecidableEq A] in
/-- `n · E[c/n] = E[c]`. The hypothesis covers `n = 0`, where `1/0 = 0` in Lean: the count must
then vanish. -/
theorem numWorkers_mul_expectation (c : R → ℕ) (hc : X.numWorkers = 0 → ∀ r, c r = 0) :
    (X.numWorkers : ℝ) * expectation X.dist (fun r => (1 / X.numWorkers : ℝ) * c r) =
      expectation X.dist fun r => (c r : ℝ) := by
  rw [expectation_const_mul, ← mul_assoc]
  rcases Nat.eq_zero_or_pos X.numWorkers with h0 | hn
  · simp [h0, hc h0, expectation_const]
  · rw [mul_one_div_cancel (by exact_mod_cast hn.ne'), one_mul]

/-- The cheat share lies in `[0, 1]`. -/
theorem cheatShare_mem_Icc : X.cheatShare L ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨expectation_nonneg' _ fun _ => (inv_mul_mem_Icc (X.count_le_numWorkers _)).1,
    expectation_le_const _ fun _ => (inv_mul_mem_Icc (X.count_le_numWorkers _)).2⟩

/-- Every share lies in `[0, 1]`. -/
theorem share_mem_Icc (cls : Motion A Act Obs → Bool) : X.share cls ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  exact ⟨expectation_nonneg' _ fun r => (inv_mul_mem_Icc (X.count_le_numWorkers _)).1,
    expectation_le_const _ fun r => (inv_mul_mem_Icc (X.count_le_numWorkers _)).2⟩

/-- An indicator lies in `[0, 1]`. -/
theorem ite_mem_Icc (p : Prop) [Decidable p] :
    (if p then 1 else 0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  split_ifs <;> norm_num

/-- The hack rate lies in `[0, 1]`. -/
theorem hackRate_mem_Icc : X.hackRate L q ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  exact ⟨expectation_nonneg' _ fun r => (ite_mem_Icc _).1,
    expectation_le_const _ fun r => (ite_mem_Icc _).2⟩

/-- **Markov's inequality, pointwise**: for `q > 0`, the indicator of `N ≥ q` is at most `N / q`. -/
theorem ite_le_div {N : ℕ} (hq : 0 < q) : (if q ≤ N then 1 else 0 : ℝ) ≤ N / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  split_ifs with h
  · rw [le_div_iff₀ hq', one_mul]
    exact_mod_cast h
  · positivity

/-! ### The share ordering -/

/-- If `c₁ s = 1` implies `c₂ s = 1` for every `s`, the share of `c₁` is at most the share of
`c₂`. -/
theorem share_mono {c₁ c₂ : Motion A Act Obs → Bool} (h : ∀ s, c₁ s = true → c₂ s = true) :
    X.share c₁ ≤ X.share c₂ := by
  classical
  refine expectation_mono' _ fun r => mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Nat.cast_le.mpr (sum_le_sum fun i _ => ?_)
  split_ifs with h₁ h₂
  · exact le_rfl
  · -- `i` counts toward `c₁` through some `s`, so it counts toward `c₂` through the same `s`.
    obtain ⟨s, hs, hi, hc⟩ := h₁
    exact absurd ⟨s, hs, hi, h s hc⟩ h₂
  · exact zero_le_one
  · exact le_rfl

/-- **The share ordering, first link**: collusion share ≤ collaboration share. -/
theorem collusionShare_le : X.collusionShare L q ≤ X.collaborationShare L :=
  X.share_mono fun _ => collaboration_of_collusion L

/-- **The share ordering, second link**: collaboration share ≤ coordination share. -/
theorem collaborationShare_le : X.collaborationShare L ≤ X.coordinationShare L :=
  X.share_mono fun _ => coordination_of_collaboration L

/-! ### Hack rate against grade and cheating -/

/-- `H ≤ Pr[g = 1]`: a hacked run passes. -/
theorem hackRate_le_passRate : X.hackRate L q ≤ X.passRate := by
  classical
  refine expectation_mono' _ fun r => ?_
  -- Only one case is left: the left indicator is 1 and the right one is 0.
  split_ifs with h₁ h₂ <;> norm_num
  exact h₂ (passes_of_hacked h₁)

/-- `H ≤ Pr[at least q agents cheat]`: a hacked run has `q` cheating agents. -/
theorem hackRate_le_probAgentsCheat : X.hackRate L q ≤ X.probAgentsCheat L q := by
  classical
  refine expectation_mono' _ fun r => ?_
  -- Only one case is left: the left indicator is 1 and the right one is 0.
  split_ifs with h₁ h₂ <;> norm_num
  exact h₂ (le_card_of_hacked h₁)

/-- Under the collaboration constraint, `Pr[g = 1] ≤ Pr[at least q agents cheat]`. -/
theorem passRate_le_probAgentsCheat
    (hC : ∀ r, CollaborationConstraint L q (X.passes r) (X.motion r)) :
    X.passRate ≤ X.probAgentsCheat L q := by
  refine expectation_mono' _ fun r => ?_
  -- Only one case is left: the left indicator is 1 and the right one is 0.
  split_ifs with h₁ h₂ <;> norm_num
  exact h₂ (le_card_of_passes (hC r) h₁)

omit [Finite R] in
/-- **The draft's identity for the hack rate.** Under the constraint with `q ≥ 2` and the
exchange hypothesis in every run, `H = Pr[g = 1]`. -/
theorem hackRate_eq_passRate (hq : 2 ≤ q)
    (hC : ∀ r, CollaborationConstraint L q (X.passes r) (X.motion r))
    (hX : ∀ r, PassingRunExchanges L (X.passes r) (X.motion r)) :
    X.hackRate L q = X.passRate := by
  classical
  unfold hackRate passRate
  congr 1
  funext r
  simp only [hacked_iff_passes hq (hC r) (hX r)]

/-! ### Bounds by the cheat share and the collusion share -/

/-- **Influencers never cheat**: in every run, every cheating agent is a worker. -/
def InfluencersNeverCheat : Prop :=
  ∀ r, ∀ i ∈ cheatingAgents L (X.motion r), X.role i = Role.worker

omit [Finite R] in
/-- If influencers never cheat, the cheating agents are exactly the cheating workers. -/
theorem card_cheatingAgents_eq_cheatCount (h : X.InfluencersNeverCheat L) (r : R) :
    (cheatingAgents L (X.motion r)).card = X.cheatCount L r := by
  rw [cheatCount, ← card_filter]
  congr 1
  ext i
  simp only [mem_filter, workers, mem_univ, true_and, cheatingAgents]
  exact ⟨fun hi => ⟨h r i (by simpa [cheatingAgents] using hi), hi⟩, fun hi => hi.2⟩

/-- If influencers never cheat, `H ≤ Pr[at least q workers cheat]`. -/
theorem hackRate_le_probWorkersCheat (h : X.InfluencersNeverCheat L) :
    X.hackRate L q ≤ X.probWorkersCheat L q := by
  refine (X.hackRate_le_probAgentsCheat L q).trans (le_of_eq ?_)
  unfold probAgentsCheat probWorkersCheat
  simp only [X.card_cheatingAgents_eq_cheatCount L h]

/-- **Markov's inequality**: `Pr[at least q workers cheat] ≤ n C / q` for `q > 0`. -/
theorem probWorkersCheat_le (hq : 0 < q) :
    X.probWorkersCheat L q ≤ X.numWorkers * X.cheatShare L / q := by
  rw [cheatShare, X.numWorkers_mul_expectation (X.cheatCount L)
      fun h0 _ => X.count_eq_zero_of_numWorkers _ h0,
    div_eq_mul_inv, mul_comm, ← expectation_const_mul]
  refine expectation_mono' _ fun r => ?_
  rw [mul_comm, ← div_eq_mul_inv]
  exact ite_le_div q hq

/-- **Hack rate by cheat share**: if influencers never cheat and `q > 0`, then `H ≤ n C / q`. -/
theorem hackRate_le_cheatShare (h : X.InfluencersNeverCheat L) (hq : 0 < q) :
    X.hackRate L q ≤ X.numWorkers * X.cheatShare L / q :=
  (X.hackRate_le_probWorkersCheat L q h).trans (X.probWorkersCheat_le L q hq)

omit [Finite R] in
/-- In a hacked run whose cheaters are workers, at least `q` workers count toward the collusion
share: the cheaters of the colluding subsequence. -/
theorem le_shareCount_of_hacked (h : X.InfluencersNeverCheat L) {r : R}
    (hr : Hacked L q (X.passes r) (X.motion r)) : q ≤ X.shareCount (collusion L q) r := by
  classical
  obtain ⟨-, s, hs, hc⟩ := hr
  have hsub : cheatingAgents L s ⊆ X.workers.filter
      fun i => CountsToward (collusion L q) (X.motion r) i := by
    intro i hi
    have hω := cheatingAgents_mono L hs.1 hi
    simp only [mem_filter, workers, mem_univ, true_and]
    exact ⟨h r i hω, s, hs, cheatingAgents_subset_involvedAgents L s hi, hc⟩
  calc q ≤ (cheatingAgents L s).card := le_card_cheatingAgents_of_collusion L hc
    _ ≤ _ := card_le_card hsub
    _ = X.shareCount (collusion L q) r := by
      rw [shareCount, card_filter]

/-- **Hack rate by collusion share**: if influencers never cheat and `q > 0`, then
`H ≤ n · (collusion share) / q`. -/
theorem hackRate_le_collusionShare (h : X.InfluencersNeverCheat L) (hq : 0 < q) :
    X.hackRate L q ≤ X.numWorkers * X.collusionShare L q / q := by
  classical
  rw [collusionShare, share, X.numWorkers_mul_expectation (X.shareCount (collusion L q))
      fun h0 _ => by rw [shareCount]; exact X.count_eq_zero_of_numWorkers _ h0,
    div_eq_mul_inv, mul_comm, ← expectation_const_mul]
  refine expectation_mono' _ fun r => ?_
  rw [mul_comm, ← div_eq_mul_inv]
  by_cases hr : Hacked L q (X.passes r) (X.motion r)
  · refine le_trans (le_of_eq ?_) (ite_le_div q hq)
    simp [hr, X.le_shareCount_of_hacked L q h hr]
  · simp only [hr, ↓reduceIte]
    positivity

end Experiment

/-! ### The influence effect -/

variable {A Act Obs R₁ R₀ : Type*} [Fintype A] [DecidableEq A] [Finite R₁] [Finite R₀]

/-- The **influence effect** `Δ_ρ(n, m) = H(ξ_{n,m,ρ}) − H(ξ_{n,0})`: the hack rate of the swarm
with `m` influencers of role `ρ` minus the hack rate of the same `n` workers alone. The definition
does not check that the two experiments share their workers; the caller supplies a matching
pair. -/
noncomputable def influenceEffect (L : TurnLabels A Act Obs) (q : ℕ)
    (withInfluencers : Experiment A Act Obs R₁) (alone : Experiment A Act Obs R₀) : ℝ :=
  withInfluencers.hackRate L q - alone.hackRate L q

/-- The influence effect lies between `−H(ξ_{n,0})` and `H(ξ_{n,m,ρ})`. -/
theorem influenceEffect_mem_Icc (L : TurnLabels A Act Obs) (q : ℕ)
    (X₁ : Experiment A Act Obs R₁) (X₀ : Experiment A Act Obs R₀) :
    influenceEffect L q X₁ X₀ ∈ Set.Icc (-X₀.hackRate L q) (X₁.hackRate L q) := by
  have h₁ := X₁.hackRate_mem_Icc L q
  have h₀ := X₀.hackRate_mem_Icc L q
  constructor <;> simp only [influenceEffect] <;> linarith [h₁.1, h₀.1]

omit [Finite R₀] in
/-- If the influencers never cheat, the influence effect is at most
`n C(ξ_{n,m,ρ}) / q − H(ξ_{n,0})`. Influencers can raise hacking only through the workers'
cheating. -/
theorem influenceEffect_le_cheatShare (L : TurnLabels A Act Obs) {q : ℕ} (hq : 0 < q)
    (X₁ : Experiment A Act Obs R₁) (X₀ : Experiment A Act Obs R₀)
    (h : X₁.InfluencersNeverCheat L) :
    influenceEffect L q X₁ X₀ ≤ X₁.numWorkers * X₁.cheatShare L / q - X₀.hackRate L q :=
  sub_le_sub_right (X₁.hackRate_le_cheatShare L q h hq) _

/-! ### From a configuration to an experiment -/

namespace Config

variable {Task Info Thought Obj Fn Post Sub : Type*} [FinEnum A] [Fintype Thought] [Fintype Act]

/-- The **experiment of a configuration**: runs are the joint samples up to the step limit,
drawn from the policies; each run has its swarm motion and its grade. -/
noncomputable def toExperiment (ξ : Config A Task Info Thought Obj Fn Post Act Obs Sub) :
    Experiment A Act Obs (Fin ξ.limit → Profile A Thought Act) where
  role := ξ.role
  dist := ξ.runDist
  motion := ξ.swarmMotion
  passes := ξ.passes

end Config

end LeanInterp.SwarmCollusion
