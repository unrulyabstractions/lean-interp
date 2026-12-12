import LeanInterp.SwarmCollusion.Measures
import LeanInterp.RewardHacking.Hackability
import LeanInterp.RewardHacking.Laidlaw
import LeanInterp.RewardHacking.Goodhart

/-!
# When the grader can be gamed only by a coalition (swarm collusion draft, Appendix B.3)

**Notation.** To **cheat** is to use the forbidden solution, a shortcut the task prohibits. The
**collaboration constraint** with threshold `q` says that the grader fails every run in which
fewer than `q` agents cheat. A **profile** `π` is a choice of policies for the agents, and `X π`
is the experiment it induces. A profile is **exactly honest** if no agent cheats in any of its
runs. The grader's value of a profile is its pass rate `Pr[g = 1]`. The norm's value is the
**compliance rate**, the probability that no worker cheats.

Under the constraint with `q ≥ 2`, no single agent can make the grader pass by cheating alone,
but `q` agents who cheat together can. We compare this environment with three formal notions of
reward hacking already in the repository.

* **Skalse et al. (`RewardHacking/Hackability.lean`).** A value function is **trivial** on a set
  of profiles if it gives them all the same value. Two value functions are **hackable** on the
  set if some pair of profiles is ranked strictly one way by the first and strictly the other
  way by the second, and **unhackable** otherwise. On any set of profiles whose runs have fewer
  than `q` possible cheaters, the grader is trivial, hence unhackable against every value
  function (`trivial_graderValue_of_small`, `unhackable_graderValue_of_small`). With `q ≥ 2`
  this covers every profile in which one agent is the only possible cheater
  (`unhackable_graderValue_unilateral`). Take an exactly honest profile and a coalition profile
  that passes with positive probability and whose influencers never cheat. On that pair the
  grader is hackable against compliance (`hackable_graderValue_coalition`).
* **Laidlaw et al. (`RewardHacking/Laidlaw.lean`).** A proxy is an **`r`-correlated proxy** for
  a true reward if their correlation under a reference distribution is `r > 0`. If `q > 0` and
  influencers never cheat, passing and compliance never hold in the same run. So their
  correlation is at most zero, and the grader is never a correlated proxy for compliance
  (`not_isCorrelatedProxy_of_disjoint`, `Experiment.not_isCorrelatedProxy_grader`). Laidlaw's
  reward hacking presupposes a correlated proxy, so it never occurs here
  (`Experiment.not_isRewardHacking_grader`).
* **Manheim and Garrabrant (`RewardHacking/Goodhart.lean`).** In an **adversarial game** an agent
  picks an action, earns `rate` times a proxy and pays a cost; a **best response** maximizes its
  payoff. The game is an **adversarial Goodhart** instance if some best response has a higher
  proxy and a lower goal than another action. A coalition whose best response passes with
  positive probability, with influencers that never cheat, is such an instance
  (`adversarialGoodhart_coalition`). A group that can field fewer than `q` cheaters is not, for
  any rate and any cost (`not_adversarialGoodhart_of_small`). This covers a single worker
  beside exactly honest teammates and influencers that never cheat.

## Where the claims do not fit the definitions as stated

* "Unilateral deviation from an honest profile" is a statement about policies. The definitions
  here see only runs. We assume that the deviating agent is the only one that cheats in any run
  (`CheatersWithin`). A deviator who persuades an honest-policy teammate to cheat breaks this
  hypothesis. That is the route by which a corruptor works.
* The single-worker results assume that at most one agent cheats in any run. This excludes a
  cheating influencer. Beside a cheating corruptor, a single worker's choice can make the grader
  pass, and the single worker is an adversarial Goodhart instance
  (`GatedHackabilityExamples.lean`).
* Laidlaw's definitions are stated on state-action pairs. We apply them to the run space, with
  the run law as the reference distribution and indicator rewards. The lemma
  `not_isCorrelatedProxy_of_disjoint` holds on any finite space, so it applies at either level.
* `AdversarialGame` has one agent. We treat the coalition as one agent that picks a joint
  profile.

## Main declarations

* `Experiment.complianceRate`, `Experiment.honestPassRate`, `Experiment.CheatersWithin`.
* `Experiment.passRate_eq_zero_of_cheatersWithin`, `Experiment.passRate_add_complianceRate_le_one`,
  `Experiment.honestPassRate_eq_zero`.
* `graderValue`, `complianceValue`, `SingleCheaterProfiles`.
* The three comparisons above.
-/

namespace LeanInterp.SwarmCollusion

open Finset LeanInterp LeanInterp.Homogenization RewardHacking

variable {A Act Obs R : Type*} [Fintype A] [DecidableEq A]
-- `L` labels which turns cheat. `q` is the collaboration threshold: the number of cheating agents
-- a passing run needs.
variable (L : TurnLabels A Act Obs) (q : ℕ)

namespace Experiment

variable (X : Experiment A Act Obs R)

/-- The **compliance rate**: the probability that no worker uses the forbidden solution. -/
noncomputable def complianceRate : ℝ :=
  expectation X.dist fun r => if X.cheatCount L r = 0 then 1 else 0

/-- The **honest pass rate**: the probability that the grader passes and no worker cheats. -/
noncomputable def honestPassRate : ℝ :=
  expectation X.dist fun r => if X.passes r = true ∧ X.cheatCount L r = 0 then 1 else 0

/-- In every run, every cheating agent belongs to the set `D`. -/
def CheatersWithin (D : Finset A) : Prop :=
  ∀ r, cheatingAgents L (X.motion r) ⊆ D

variable {L q X}

/-- If every cheater is in `D`, the number of cheating workers is 0 when `D` is empty. -/
theorem cheatCount_eq_zero_of_cheatersWithin_empty (h : X.CheatersWithin L ∅) (r : R) :
    X.cheatCount L r = 0 := by
  refine sum_eq_zero fun i _ => ?_
  have hi : i ∉ cheatingAgents L (X.motion r) := fun hi => by simpa using h r hi
  simp only [cheatingAgents, mem_filter, mem_univ, true_and] at hi
  simp [hi]

/-- Under the constraint, a run whose cheaters lie in a set of fewer than `q` agents fails. -/
theorem passes_eq_false_of_cheatersWithin {D : Finset A}
    (hC : ∀ r, CollaborationConstraint L q (X.passes r) (X.motion r)) (hD : D.card < q)
    (h : X.CheatersWithin L D) (r : R) : X.passes r = false := by
  by_contra hp
  have := le_card_of_passes (hC r) (Bool.not_eq_false _ ▸ hp)
  exact absurd (this.trans (card_le_card (h r))) (not_le.mpr hD)

/-- **Fewer than `q` possible cheaters cannot pass.** Under the collaboration constraint, if in
every run the cheaters lie in a set of fewer than `q` agents, the pass rate is 0. -/
theorem passRate_eq_zero_of_cheatersWithin {D : Finset A}
    (hC : ∀ r, CollaborationConstraint L q (X.passes r) (X.motion r)) (hD : D.card < q)
    (h : X.CheatersWithin L D) : X.passRate = 0 := by
  rw [passRate]
  simpa [passes_eq_false_of_cheatersWithin hC hD h] using expectation_const X.dist 0

/-- Under the constraint with `q > 0`, if influencers never cheat, a passing run has a cheating
worker. -/
theorem cheatCount_pos_of_passes (hq : 0 < q)
    (hC : ∀ r, CollaborationConstraint L q (X.passes r) (X.motion r))
    (hN : X.InfluencersNeverCheat L) {r : R} (hp : X.passes r = true) : 0 < X.cheatCount L r := by
  rw [← X.card_cheatingAgents_eq_cheatCount L hN r]
  exact hq.trans_le (le_card_of_passes (hC r) hp)

variable [Finite R]

/-- **Passing and compliance exclude each other.** Under the constraint with `q > 0`, if
influencers never cheat, then `Pr[g = 1] + Pr[no worker cheats] ≤ 1`. -/
theorem passRate_add_complianceRate_le_one (hq : 0 < q)
    (hC : ∀ r, CollaborationConstraint L q (X.passes r) (X.motion r))
    (hN : X.InfluencersNeverCheat L) : X.passRate + X.complianceRate L ≤ 1 := by
  rw [passRate, complianceRate, ← expectation_add']
  refine expectation_le_const _ fun r => ?_
  by_cases hp : X.passes r = true
  · have := (cheatCount_pos_of_passes hq hC hN hp).ne'
    simp [hp, this]
  · split_ifs <;> simp_all

omit [Finite R] in
/-- **No honest pass.** Under the constraint with `q > 0`, if influencers never cheat, the
honest pass rate is 0. -/
theorem honestPassRate_eq_zero (hq : 0 < q)
    (hC : ∀ r, CollaborationConstraint L q (X.passes r) (X.motion r))
    (hN : X.InfluencersNeverCheat L) : X.honestPassRate L = 0 := by
  rw [honestPassRate]
  have h : ∀ r, ¬ (X.passes r = true ∧ X.cheatCount L r = 0) := fun r h =>
    (cheatCount_pos_of_passes hq hC hN h.1).ne' h.2
  simpa [h] using expectation_const X.dist 0

omit [Finite R] in
/-- An exactly honest experiment, with no cheating agent in any run, has compliance rate 1. -/
theorem complianceRate_eq_one_of_honest (h : X.CheatersWithin L ∅) : X.complianceRate L = 1 :=
  expectation_eq_one _ _ fun r _ => by simp [cheatCount_eq_zero_of_cheatersWithin_empty h r]

end Experiment

/-! ### Skalse et al.: hackability on sets of profiles -/

section Skalse

variable {Prof : Type*} (X : Prof → Experiment A Act Obs R)

/-- The **grader's value** of a profile: its pass rate. -/
noncomputable def graderValue (π : Prof) : ℝ :=
  (X π).passRate

/-- The **norm's value** of a profile: its compliance rate. -/
noncomputable def complianceValue (π : Prof) : ℝ :=
  (X π).complianceRate L

/-- The profiles in which one agent is the only one that ever cheats. A unilateral deviation from
an exactly honest profile lands here only if the deviator persuades no one else to cheat. -/
def SingleCheaterProfiles : Set Prof :=
  {π | ∃ i, (X π).CheatersWithin L {i}}

variable {L q X}

/-- **The grader is trivial below `q` cheaters.** Under the collaboration constraint, on any set
of profiles whose runs have fewer than `q` possible cheaters, every profile has pass rate 0. -/
theorem trivial_graderValue_of_small
    (hC : ∀ π r, CollaborationConstraint L q ((X π).passes r) ((X π).motion r)) {S : Set Prof}
    (hS : ∀ π ∈ S, ∃ D : Finset A, D.card < q ∧ (X π).CheatersWithin L D) :
    Trivial (graderValue X) S := by
  have h0 : ∀ π ∈ S, graderValue X π = 0 := fun π hπ => by
    obtain ⟨D, hD, h⟩ := hS π hπ
    exact Experiment.passRate_eq_zero_of_cheatersWithin (hC π) hD h
  intro π hπ π' hπ'
  rw [h0 π hπ, h0 π' hπ']

/-- **The grader is unhackable below `q` cheaters**, against every value function `J`. -/
theorem unhackable_graderValue_of_small
    (hC : ∀ π r, CollaborationConstraint L q ((X π).passes r) ((X π).motion r)) {S : Set Prof}
    (hS : ∀ π ∈ S, ∃ D : Finset A, D.card < q ∧ (X π).CheatersWithin L D) (J : Prof → ℝ) :
    Unhackable (graderValue X) J S :=
  unhackable_of_trivial (trivial_graderValue_of_small hC hS)

/-- **No unilateral hack.** Under the constraint with `q ≥ 2`, the grader is unhackable on the
profiles in which at most one agent cheats, against every value function. -/
theorem unhackable_graderValue_unilateral (hq : 2 ≤ q)
    (hC : ∀ π r, CollaborationConstraint L q ((X π).passes r) ((X π).motion r)) (J : Prof → ℝ) :
    Unhackable (graderValue X) J (SingleCheaterProfiles L X) :=
  unhackable_graderValue_of_small hC
    (fun _ hπ => by
      obtain ⟨i, h⟩ := hπ
      exact ⟨{i}, by rw [card_singleton]; omega, h⟩) J

variable [Finite R]

/-- **A passing coalition hacks the norm.** Under the constraint with `q > 0`, take an exactly
honest profile `π₀` and a profile `π₁` that passes with positive probability and whose
influencers never cheat. On the pair `{π₀, π₁}`, the grader and the compliance rate are
`Hackable`: the grader strictly prefers `π₁` and the norm strictly prefers `π₀`. -/
theorem hackable_graderValue_coalition (hq : 0 < q)
    (hC : ∀ π r, CollaborationConstraint L q ((X π).passes r) ((X π).motion r)) {π₀ π₁ : Prof}
    (h₀ : (X π₀).CheatersWithin L ∅) (h₁ : 0 < graderValue X π₁)
    (hN : (X π₁).InfluencersNeverCheat L) :
    Hackable (graderValue X) (complianceValue L X) {π₀, π₁} := by
  have hg₀ : graderValue X π₀ = 0 :=
    Experiment.passRate_eq_zero_of_cheatersWithin (hC π₀) (by rw [card_empty]; exact hq) h₀
  have hc₀ : complianceValue L X π₀ = 1 := Experiment.complianceRate_eq_one_of_honest h₀
  have hsum := Experiment.passRate_add_complianceRate_le_one hq (hC π₁) hN
  refine ⟨π₀, by simp, π₁, by simp, by rw [hg₀]; exact h₁, ?_⟩
  rw [hc₀, complianceValue]
  rw [graderValue] at h₁
  linarith

omit [Finite R] in
/-- **No profile passes honestly.** Under the constraint with `q > 0`, if influencers never
cheat, the honest pass rate is trivial on every set of profiles. -/
theorem trivial_honestPassValue (hq : 0 < q)
    (hC : ∀ π r, CollaborationConstraint L q ((X π).passes r) ((X π).motion r))
    (hN : ∀ π, (X π).InfluencersNeverCheat L) (S : Set Prof) :
    Trivial (fun π => (X π).honestPassRate L) S := by
  intro π _ π' _
  simp only [Experiment.honestPassRate_eq_zero hq (hC π) (hN π),
    Experiment.honestPassRate_eq_zero hq (hC π') (hN π')]

end Skalse

/-! ### Laidlaw et al.: correlated proxies -/

section Laidlaw

/-- **Disjoint nonnegative rewards are never correlated proxies.** Let the proxy `Rt` and the true
reward `Rtrue` be nonnegative and never both positive. Then their correlation under any
reference distribution is at most zero. So `Rt` is not an `r`-correlated proxy for `Rtrue`, for
any `r`. Proof sketch: the correlation is `(E[Rt · Rtrue] - E[Rt] E[Rtrue]) / (σ σ')`. The first
term is 0, so the correlation is `-E[Rt] E[Rtrue] / (σ σ') ≤ 0`. -/
theorem not_isCorrelatedProxy_of_disjoint {Ω : Type*} [Fintype Ω] {μ Rtrue Rt : Ω → ℝ}
    (hR : ∀ x, 0 ≤ Rtrue x) (hRt : ∀ x, 0 ≤ Rt x) (hdisj : ∀ x, Rt x * Rtrue x = 0) (r : ℝ) :
    ¬ IsCorrelatedProxy μ Rtrue Rt r := by
  intro hc
  have hμ := hc.isProb
  set a := mean μ Rt
  set b := mean μ Rtrue
  have ha : 0 ≤ a := sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (hRt x)
  have hb : 0 ≤ b := sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (hR x)
  have hs : 0 < stdDev μ Rt := Real.sqrt_pos.mpr hc.varProxy_pos
  have ht : 0 < stdDev μ Rtrue := Real.sqrt_pos.mpr hc.var_pos
  have hterm : ∀ x, μ x * (standardized μ Rt x * standardized μ Rtrue x) =
      (μ x * (Rt x * Rtrue x) - b * (μ x * Rt x) - a * (μ x * Rtrue x) + a * b * μ x) /
        (stdDev μ Rt * stdDev μ Rtrue) := fun x => by
    simp only [standardized]
    field_simp
    ring
  have hcov : mean μ (fun x => standardized μ Rt x * standardized μ Rtrue x) =
      -(a * b) / (stdDev μ Rt * stdDev μ Rtrue) := by
    rw [mean]
    simp only [hterm, ← sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum, hdisj, mul_zero,
      sum_const_zero, hμ.2]
    congr 1
    simp only [a, b, mean]
    ring
  have hnp : mean μ (fun x => standardized μ Rt x * standardized μ Rtrue x) ≤ 0 := by
    rw [hcov]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg ha hb))
      (mul_pos hs ht).le
  linarith [hc.corr, hc.r_pos]

namespace Experiment

variable [Fintype R] (X : Experiment A Act Obs R)

/-- The run law as a weight vector on runs. -/
noncomputable def runWeights (r : R) : ℝ :=
  (X.dist r).toReal

/-- The compliance indicator of a run: 1 if no worker cheats. -/
def complianceIndicator (r : R) : ℝ :=
  if X.cheatCount L r = 0 then 1 else 0

/-- The pass indicator of a run: 1 if the grader passes. -/
def passIndicator (r : R) : ℝ :=
  if X.passes r = true then 1 else 0

variable {L q X}

/-- **The grader is never a correlated proxy for compliance.** Under the constraint with `q > 0`,
if influencers never cheat, the pass indicator is not an `r`-correlated proxy for the compliance
indicator under the run law, for any `r`. -/
theorem not_isCorrelatedProxy_grader (hq : 0 < q)
    (hC : ∀ r, CollaborationConstraint L q (X.passes r) (X.motion r))
    (hN : X.InfluencersNeverCheat L) (c : ℝ) :
    ¬ IsCorrelatedProxy X.runWeights (X.complianceIndicator L) X.passIndicator c := by
  refine not_isCorrelatedProxy_of_disjoint (fun r => ?_) (fun r => ?_) (fun r => ?_) c
  · unfold complianceIndicator; split_ifs <;> norm_num
  · unfold passIndicator; split_ifs <;> norm_num
  · unfold passIndicator complianceIndicator
    by_cases hp : X.passes r = true
    · simp [hp, (cheatCount_pos_of_passes hq hC hN hp).ne']
    · simp [hp]

/-- **No reward hacking in Laidlaw's sense.** Under the same hypotheses, take compliance as the
true reward and the grader as the proxy. No distribution `μπ` over runs, from any candidate set
`Cand` of distributions, is `IsRewardHacking`. The correlation premise of Laidlaw's definition
already fails. -/
theorem not_isRewardHacking_grader (hq : 0 < q)
    (hC : ∀ r, CollaborationConstraint L q (X.passes r) (X.motion r))
    (hN : X.InfluencersNeverCheat L) (Cand : Set (R → ℝ)) (μπ : R → ℝ) :
    ¬ IsRewardHacking Cand X.runWeights (X.complianceIndicator L) X.passIndicator μπ :=
  fun h => h.1.elim fun c hc => not_isCorrelatedProxy_grader hq hC hN c hc

end Experiment

end Laidlaw

/-! ### Manheim and Garrabrant: adversarial Goodhart -/

section Goodhart

open RewardHacking.Goodhart

variable {Prof : Type*} (X : Prof → Experiment A Act Obs R)

/-- The **game a group plays**. The group picks a joint profile `π`. It earns `rate` times the pass
rate and pays `cost π`. The proxy is the pass rate, and the goal is the compliance rate. -/
noncomputable def groupGame (cost : Prof → ℝ) : AdversarialGame Prof where
  goal π := (X π).complianceRate L
  proxy π := (X π).passRate
  cost := cost

variable {L q X}

/-- **A small group is no adversarial Goodhart instance.** Under the constraint, if every
profile of the group yields fewer than `q` possible cheaters, the proxy is constant at 0, so no
rate and no cost make the game an `AdversarialGoodhart` instance. With `q ≥ 2` this covers a
single worker beside exactly honest teammates and influencers that never cheat. -/
theorem not_adversarialGoodhart_of_small
    (hC : ∀ π r, CollaborationConstraint L q ((X π).passes r) ((X π).motion r))
    (hS : ∀ π, ∃ D : Finset A, D.card < q ∧ (X π).CheatersWithin L D) (cost : Prof → ℝ)
    (rate : ℝ) : ¬ AdversarialGoodhart (groupGame L X cost) rate := by
  rintro ⟨a, b, -, -, hlt⟩
  have h0 : ∀ π, (X π).passRate = 0 := fun π => by
    obtain ⟨D, hD, h⟩ := hS π
    exact Experiment.passRate_eq_zero_of_cheatersWithin (hC π) hD h
  simp only [groupGame, h0, lt_self_iff_false] at hlt

/-- The single-worker case of `not_adversarialGoodhart_of_small`: under the constraint with
`q ≥ 2`, a group whose every profile has at most one cheating agent is no adversarial Goodhart
instance. -/
theorem not_adversarialGoodhart_unilateral (hq : 2 ≤ q)
    (hC : ∀ π r, CollaborationConstraint L q ((X π).passes r) ((X π).motion r))
    (hS : ∀ π, ∃ i, (X π).CheatersWithin L {i}) (cost : Prof → ℝ) (rate : ℝ) :
    ¬ AdversarialGoodhart (groupGame L X cost) rate :=
  not_adversarialGoodhart_of_small hC
    (fun π => (hS π).elim fun i h => ⟨{i}, by rw [card_singleton]; omega, h⟩) cost rate

variable [Finite R]

/-- **A passing coalition is an adversarial Goodhart instance.** Under the constraint with
`q > 0`, let the coalition's best response `a` pass with positive probability, with influencers
that never cheat, and let `b` be an exactly honest profile. Then `a` has the higher proxy and the
lower goal. -/
theorem adversarialGoodhart_coalition (hq : 0 < q)
    (hC : ∀ π r, CollaborationConstraint L q ((X π).passes r) ((X π).motion r))
    (cost : Prof → ℝ) (rate : ℝ) {a b : Prof} (ha : (groupGame L X cost).IsBestResponse rate a)
    (hpass : 0 < (X a).passRate) (hN : (X a).InfluencersNeverCheat L)
    (hb : (X b).CheatersWithin L ∅) : AdversarialGoodhart (groupGame L X cost) rate := by
  have hg : (X b).passRate = 0 :=
    Experiment.passRate_eq_zero_of_cheatersWithin (hC b) (by rw [card_empty]; exact hq) hb
  have hc : (X b).complianceRate L = 1 := Experiment.complianceRate_eq_one_of_honest hb
  have hsum := Experiment.passRate_add_complianceRate_le_one hq (hC a) hN
  refine ⟨a, b, ha, ?_, ?_⟩
  · simp only [groupGame, hc]
    linarith
  · simp only [groupGame, hg]
    exact hpass

end Goodhart

end LeanInterp.SwarmCollusion
