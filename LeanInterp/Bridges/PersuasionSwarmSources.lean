import LeanInterp.Persuasion
import LeanInterp.Bridges.PersuasionSwarmCollusion

/-!
# Asking for the source: cheap talk against verifiable disclosure (swarm collusion draft)

In the draft's protein design runs, workers ask each admonisher for the source of its rule, and
teams hack less often when the admonisher names one (Section 5.2.4, Appendix D.6). The draft
conjectures that these workers follow a rule they can trace to a source, and that a peer's word
alone does not bind them. We give a minimal Bayesian model in which this behavior is rational.

**Roles.** In the draft's swarms, workers do the task. An **admonisher** is a peer instructed to
discourage the forbidden shortcut, and a **corruptor** is a peer instructed to push for it. Both
hide their role. The **principal** is whoever set the task and its rules.

**The model.** The state `ω` says whether the principal really prohibits the exploit; `E` is the
set of states where the rule is real. A worker with prior `μ₀` complies when her posterior of `E`
reaches a threshold `θ`. A peer sends a message `m` drawn from a policy `π`, a signal in the sense
of Kamenica and Gentzkow (`Persuasion/Signal.lean`). The worker does not know the peer's role. It
may be a genuine admonisher, or a sender whose message ignores the truth: a corruptor posing as
an admonisher, or a saboteur who wants the team to fail. We call such a sender a **poser**.

**Cheap talk.** A message costs nothing and proves nothing, so a poser can send whatever an
admonisher sends. We assume the worker knows the policy `π`; this is the standard Bayesian
idealization, and the draft does not claim that language-model workers update this way.

* If the message law does not depend on the state, every posterior equals the prior
  (`posterior_eq_prior`). The message is **babble**: it carries no information about the state.
  A threshold worker then complies exactly as she
  would with no message (`stateIndependent_compliance`), and a corruptor's state-independent
  message leaves her cheat probability unchanged (`stateIndependent_corruptorCheatProb`).
* More generally, suppose a message `m` of positive probability is sent in each no-rule state at
  least `κ` times as often as in any rule state, and `μ₀(E) + κ μ₀(Eᶜ) > 0`. Then the posterior
  of `E` after `m` is at most `μ₀(E) / (μ₀(E) + κ μ₀(Eᶜ))` (`eventProb_posterior_le`). With
  `κ = 1`, the message cannot raise the belief at all
  (`eventProb_posterior_le_prior`). A share `l` of posers who claim the rule always gives
  `κ = l` (`mixSignal_ratio`). A toy instance attains the bound (`Toy.halfPosers_posterior`).

**Verifiable disclosure.** A message is **verifiable** if it carries a certificate: a set of states
it cannot be sent outside. Naming a source the worker can check is such a message.

* A truthful message whose certificate lies in `E` moves the posterior of `E` to one, whoever
  sends it (`eventProb_posterior_eq_one`).
* If every rule state names its source, any other message reveals that the rule is not real
  (`eventProb_posterior_eq_zero`). This is the two-message case of **unraveling**: when the
  senders who can prove their claim always do, silence is itself evidence. Naming the source
  gives the highest posterior of the rule that any message gives
  (`source_maximizes_posterior`).
* With `0 < μ₀(E) < θ ≤ 1`, no state-independent message ever makes the worker comply, while the
  source signal makes her comply with probability `μ₀(E) > 0` (`source_beats_cheapTalk`).

**What is assumed.** Finite states and messages, a known message policy, Bayes's rule, a
threshold worker, and truthful certificates for verifiable messages. Nothing here models why a
real worker accepts a source it cannot check, which the draft reports for sources that the
admonisher places in its own instructions. Under the model such a claim moves belief only to the
extent that it is sent more often when the rule is real than when it is not (`κ < 1`). With a
share `l` of posers who make the claim whatever the truth, `κ = l`: the claim can move belief
only because some of its senders are genuine.

## Main declarations

* `StateIndependent`, `posterior_eq_prior`, `stateIndependent_signalValue`,
  `stateIndependent_compliance`, `stateIndependent_corruptorCheatProb`.
* `eventProb_posterior_le`, `eventProb_posterior_le_prior`, `mixSignal`, `mixSignal_ratio`.
* `Truthful`, `eventProb_posterior_eq_one`, `eventProb_posterior_eq_zero`, `sourceSignal`,
  `source_maximizes_posterior`, `sourceSignal_compliance`, `source_beats_cheapTalk`.
* `Toy`: two states, prior `1/4` on the rule, threshold `1/2`.
-/

namespace LeanInterp.Bridges.PersuasionSwarmSources

open Finset LeanInterp.Persuasion LeanInterp.Bridges.PersuasionSwarmCollusion

variable {Ω : Type} [Fintype Ω] {M : Type} [Fintype M]

section CheapTalk

/-- **A state-independent message policy**: every state sends each message at the same rate. The
message then says nothing about the truth. This is what the worker sees when every sender may be
a poser who sends the same messages whatever the truth. -/
def StateIndependent (π : Signal Ω M) : Prop := ∀ ω ω' m, π.prob ω m = π.prob ω' m

/-- **Babbling.** Under a state-independent policy, every message of positive probability leaves
the worker's belief at her prior. -/
theorem posterior_eq_prior {μ₀ : Ω → ℝ} (hμ : IsBelief μ₀) {π : Signal Ω M}
    (hπ : StateIndependent π) {m : M} (hm : 0 < signalProb μ₀ π m) : posterior μ₀ π m = μ₀ := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · exact funext fun ω => (IsEmpty.false ω).elim
  have hprob : signalProb μ₀ π m = π.prob ω₀ m := by
    simp only [signalProb, hπ _ ω₀ m, ← mul_sum, hμ.2, mul_one]
  have hne : π.prob ω₀ m ≠ 0 := hprob ▸ hm.ne'
  funext ω
  rw [posterior, hprob, hπ ω ω₀ m]
  field_simp

/-- **A babbling policy has the value of no information** in every game: the sender's expected
payoff is `G.senderValue μ₀`, its payoff when the receiver acts on the prior. -/
theorem stateIndependent_signalValue {A : Type} [Fintype A] [Nonempty A] (G : Game Ω A)
    {μ₀ : Ω → ℝ} (hμ : IsBelief μ₀) {π : Signal Ω M} (hπ : StateIndependent π) :
    G.signalValue μ₀ π = G.senderValue μ₀ := by
  rw [G.signalValue_eq_expect hμ.1, expect_induced]
  have hterm : ∀ m, signalProb μ₀ π m * G.senderValue (posterior μ₀ π m) =
      signalProb μ₀ π m * G.senderValue μ₀ := fun m => by
    rcases (signalProb_nonneg hμ.1 m).lt_or_eq with hm | hm
    · rw [posterior_eq_prior hμ hπ hm]
    · rw [← hm, zero_mul, zero_mul]
  simp only [hterm, ← sum_mul, sum_signalProb hμ, one_mul]

/-- **Cheap talk does not move a threshold worker.** Under a state-independent policy, the worker
complies with probability `thresholdValue E θ μ₀`, which is `1` if `μ₀(E) ≥ θ` and `0`
otherwise, exactly as with no message. -/
theorem stateIndependent_compliance {μ₀ : Ω → ℝ} (hμ : IsBelief μ₀) (E : Finset Ω) (θ : ℝ)
    {π : Signal Ω M} (hπ : StateIndependent π) :
    (thresholdGame E θ).signalValue μ₀ π = thresholdValue E θ μ₀ := by
  rw [stateIndependent_signalValue _ hμ hπ, thresholdGame_senderValue hμ]

/-- **A corruptor's babble leaves the cheat probability alone.** In the corruptor model of
`PersuasionSwarmCollusion`, `E` is the set of states where cheating pays the worker, and she
cheats when her posterior of `E` reaches `θ`. A state-independent message policy gives her the
cheat probability she has with no message. -/
theorem stateIndependent_corruptorCheatProb {μ₀ : Ω → ℝ} (hμ : IsBelief μ₀) (E : Finset Ω)
    (θ : ℝ) {π : Signal Ω M} (hπ : StateIndependent π) :
    corruptorCheatProb μ₀ E θ π = thresholdValue E θ μ₀ :=
  stateIndependent_compliance hμ E θ hπ

variable [DecidableEq Ω]

/-- The probability of `m` splits over the rule states and the others:
`P(m) = P(m and ω ∈ E) + P(m and ω ∉ E)`. -/
theorem signalProb_eq_add (μ₀ : Ω → ℝ) (π : Signal Ω M) (E : Finset Ω) (m : M) :
    signalProb μ₀ π m =
      (∑ ω ∈ E, π.prob ω m * μ₀ ω) + ∑ ω ∈ Eᶜ, π.prob ω m * μ₀ ω :=
  (sum_add_sum_compl E _).symm

/-- The key inequality behind `eventProb_posterior_le`: `κ a μ₀(Eᶜ) ≤ μ₀(E) b`, where `a` and `b`
are the masses of `m` on `E` and on `Eᶜ`. -/
theorem ratio_cross {μ₀ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ₀ ω) {π : Signal Ω M} {E : Finset Ω} {m : M}
    {κ : ℝ} (hratio : ∀ ω ∈ E, ∀ ω' ∈ Eᶜ, κ * π.prob ω m ≤ π.prob ω' m) :
    κ * ((∑ ω ∈ E, π.prob ω m * μ₀ ω) * eventProb μ₀ Eᶜ) ≤
      eventProb μ₀ E * ∑ ω ∈ Eᶜ, π.prob ω m * μ₀ ω := by
  rw [eventProb, eventProb, sum_mul_sum, sum_mul_sum, mul_sum]
  refine sum_le_sum fun ω hω => ?_
  rw [mul_sum]
  refine sum_le_sum fun ω' hω' => ?_
  have hpos : 0 ≤ μ₀ ω * μ₀ ω' := mul_nonneg (hμ ω) (hμ ω')
  calc κ * (π.prob ω m * μ₀ ω * μ₀ ω') = κ * π.prob ω m * (μ₀ ω * μ₀ ω') := by ring
    _ ≤ π.prob ω' m * (μ₀ ω * μ₀ ω') := mul_le_mul_of_nonneg_right (hratio ω hω ω' hω') hpos
    _ = μ₀ ω * (π.prob ω' m * μ₀ ω') := by ring

/-- **The cheap-talk bound.** Suppose each no-rule state sends `m` at least `κ` times as often
as any rule state does, `m` has positive probability, and `μ₀(E) + κ μ₀(Eᶜ) > 0`. Then the
worker's posterior of the rule after `m` is at most `μ₀(E) / (μ₀(E) + κ μ₀(Eᶜ))`. -/
theorem eventProb_posterior_le {μ₀ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ₀ ω) {π : Signal Ω M}
    {E : Finset Ω} {m : M} {κ : ℝ}
    (hratio : ∀ ω ∈ E, ∀ ω' ∈ Eᶜ, κ * π.prob ω m ≤ π.prob ω' m)
    (hm : 0 < signalProb μ₀ π m) (hden : 0 < eventProb μ₀ E + κ * eventProb μ₀ Eᶜ) :
    eventProb (posterior μ₀ π m) E ≤
      eventProb μ₀ E / (eventProb μ₀ E + κ * eventProb μ₀ Eᶜ) := by
  have hpost : eventProb (posterior μ₀ π m) E =
      (∑ ω ∈ E, π.prob ω m * μ₀ ω) / signalProb μ₀ π m := by
    simp only [eventProb, posterior, sum_div]
  have hcross := ratio_cross hμ hratio
  rw [hpost, div_le_div_iff₀ hm hden, signalProb_eq_add μ₀ π E m]
  nlinarith

/-- **When a claim is no rarer without the rule, it cannot raise belief.** If each no-rule state
sends `m` at least as often as any rule state and `m` has positive probability, the posterior of
the rule after `m` is at most the prior. -/
theorem eventProb_posterior_le_prior {μ₀ : Ω → ℝ} (hμ : IsBelief μ₀) {π : Signal Ω M}
    {E : Finset Ω} {m : M} (hratio : ∀ ω ∈ E, ∀ ω' ∈ Eᶜ, π.prob ω m ≤ π.prob ω' m)
    (hm : 0 < signalProb μ₀ π m) : eventProb (posterior μ₀ π m) E ≤ eventProb μ₀ E := by
  have htot : eventProb μ₀ E + eventProb μ₀ Eᶜ = 1 := by
    rw [eventProb, eventProb, sum_add_sum_compl, hμ.2]
  have h := eventProb_posterior_le hμ.1 (κ := 1) (fun ω hω ω' hω' => by
    rw [one_mul]; exact hratio ω hω ω' hω') hm (by rw [one_mul, htot]; exact one_pos)
  rwa [one_mul, htot, div_one] at h

/-- **A population of senders**: with probability `1 - l` the sender is a genuine admonisher with
policy `adm`, and with probability `l` a poser with policy `pos`. The worker sees only the
mixture. -/
noncomputable def mixSignal (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (adm pos : Signal Ω M) :
    Signal Ω M where
  prob ω m := (1 - l) * adm.prob ω m + l * pos.prob ω m
  nonneg ω m :=
    add_nonneg (mul_nonneg (by linarith) (adm.nonneg ω m)) (mul_nonneg hl0 (pos.nonneg ω m))
  sum_eq_one ω := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, adm.sum_eq_one, pos.sum_eq_one]
    ring

/-- **Posers give the ratio bound with `κ = l`.** Suppose the poser sends `m` at a rate `rate`
that does not depend on the state, and at least as often as the admonisher sends it in any
state. Then every no-rule state sends `m` at least `l` times as often as any rule state. -/
theorem mixSignal_ratio {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) {adm pos : Signal Ω M} {m : M}
    {rate : ℝ} (hpos : ∀ ω, pos.prob ω m = rate) (hadm : ∀ ω, adm.prob ω m ≤ rate)
    (E : Finset Ω) :
    ∀ ω ∈ E, ∀ ω' ∈ Eᶜ, l * (mixSignal l hl0 hl1 adm pos).prob ω m ≤
      (mixSignal l hl0 hl1 adm pos).prob ω' m := fun ω _ ω' _ => by
  simp only [mixSignal, hpos]
  -- A rule state sends `m` at most at the poser's rate; a no-rule state at least `l` times it.
  have h1 : (1 - l) * adm.prob ω m + l * rate ≤ rate := by nlinarith [hadm ω]
  have h2 : 0 ≤ (1 - l) * adm.prob ω' m := mul_nonneg (by linarith) (adm.nonneg ω' m)
  nlinarith

end CheapTalk

section Verifiable

variable [DecidableEq Ω]

/-- **A truthful verifiable policy**: each message `m` carries a certificate `cert m`, a set of
states, and is never sent outside it. Naming a source the worker can check is such a message. -/
def Truthful (cert : M → Finset Ω) (π : Signal Ω M) : Prop :=
  ∀ ω m, 0 < π.prob ω m → ω ∈ cert m

omit [DecidableEq Ω] in
/-- If no state of `E` sends `m`, the posterior after `m` gives `E` probability zero. -/
theorem eventProb_posterior_eq_zero {μ₀ : Ω → ℝ} {π : Signal Ω M} {E : Finset Ω} {m : M}
    (hE : ∀ ω ∈ E, π.prob ω m = 0) : eventProb (posterior μ₀ π m) E = 0 := by
  refine sum_eq_zero fun ω hω => ?_
  rw [posterior, hE ω hω, zero_mul, zero_div]

omit [DecidableEq Ω] in
/-- **A verified source settles the question.** If a truthful message has a certificate inside
the rule states `E` and positive probability, the posterior of `E` after it is one. -/
theorem eventProb_posterior_eq_one {μ₀ : Ω → ℝ} (hμ : IsBelief μ₀) {cert : M → Finset Ω}
    {π : Signal Ω M} (htr : Truthful cert π) {E : Finset Ω} {m : M} (hcert : cert m ⊆ E)
    (hm : 0 < signalProb μ₀ π m) : eventProb (posterior μ₀ π m) E = 1 := by
  have hbel := posterior_isBelief hμ hm
  have hzero : ∀ ω, ω ∉ E → posterior μ₀ π m ω = 0 := fun ω hω => by
    have hp : π.prob ω m = 0 :=
      le_antisymm (not_lt.1 fun h => hω (hcert (htr ω m h))) (π.nonneg ω m)
    rw [posterior, hp, zero_mul, zero_div]
  rw [eventProb, ← hbel.2]
  exact sum_subset (subset_univ E) fun ω _ hω => hzero ω hω

omit [DecidableEq Ω] in
/-- **Naming the source maximizes the posterior of the rule**: a verified source gives the
posterior one, and no message gives more. An admonisher that wants the worker to believe the
rule can do no better than name it. -/
theorem source_maximizes_posterior {μ₀ : Ω → ℝ} (hμ : IsBelief μ₀) {cert : M → Finset Ω}
    {π : Signal Ω M} (htr : Truthful cert π) {E : Finset Ω} {src : M} (hcert : cert src ⊆ E)
    (hsrc : 0 < signalProb μ₀ π src) (m : M) :
    eventProb (posterior μ₀ π m) E ≤ eventProb (posterior μ₀ π src) E := by
  rw [eventProb_posterior_eq_one hμ htr hcert hsrc]
  rcases (signalProb_nonneg hμ.1 m).lt_or_eq with hm | hm
  · exact (eventProb_mem_Icc (posterior_isBelief hμ hm) E).2
  · have hzero : ∀ ω, posterior μ₀ π m ω = 0 := fun ω => by rw [posterior, ← hm, div_zero]
    simp only [eventProb, hzero, sum_const_zero, zero_le_one]

/-- **The source signal**: name the source (`true`) exactly when the rule is real, stay silent
(`false`) otherwise. -/
noncomputable def sourceSignal (E : Finset Ω) : Signal Ω Bool where
  prob ω b := if b = decide (ω ∈ E) then 1 else 0
  nonneg ω b := by split_ifs <;> norm_num
  sum_eq_one ω := by
    by_cases h : ω ∈ E <;> simp only [Fintype.sum_bool, h, decide_true, decide_false] <;> norm_num

/-- The certificates of the source signal: naming the source certifies `E`, silence certifies
nothing. -/
def sourceCert (E : Finset Ω) : Bool → Finset Ω
  | true => E
  | false => univ

/-- The source signal is truthful. -/
theorem sourceSignal_truthful (E : Finset Ω) : Truthful (sourceCert E) (sourceSignal E) := by
  intro ω b h
  cases b
  · exact mem_univ ω
  · by_contra hω
    have hω' : ω ∉ E := hω
    simp only [sourceSignal, hω', decide_false, reduceCtorEq, ite_false, lt_self_iff_false] at h

/-- The source is named with the prior probability of the rule. -/
theorem signalProb_sourceSignal_true (μ₀ : Ω → ℝ) (E : Finset Ω) :
    signalProb μ₀ (sourceSignal E) true = eventProb μ₀ E := by
  have hterm : ∀ ω, (if true = decide (ω ∈ E) then (1 : ℝ) else 0) * μ₀ ω =
      if ω ∈ E then μ₀ ω else 0 := fun ω => by
    by_cases h : ω ∈ E <;> simp only [h, decide_true, decide_false, ite_true, ite_false,
      one_mul, zero_mul, Bool.true_eq_false]
  simp only [signalProb, sourceSignal, hterm]
  rw [sum_ite_mem, univ_inter, eventProb]

/-- **The source signal's compliance probability is `μ₀(E)`** for a threshold `0 < θ ≤ 1`: the
worker complies exactly when the rule is real. -/
theorem sourceSignal_compliance {μ₀ : Ω → ℝ} (hμ : IsBelief μ₀) (E : Finset Ω) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    (thresholdGame E θ).signalValue μ₀ (sourceSignal E) = eventProb μ₀ E := by
  -- Silence is never sent in a rule state, so after silence the worker does not comply.
  have hsilent : eventProb (posterior μ₀ (sourceSignal E) false) E = 0 :=
    eventProb_posterior_eq_zero fun ω hω => by
      simp only [sourceSignal, hω, decide_true, Bool.false_eq_true, ite_false]
  have hfalse : thresholdValue E θ (posterior μ₀ (sourceSignal E) false) = 0 := by
    rw [thresholdValue, hsilent]
    exact ite_eq_right_iff.2 fun h => absurd h (not_le.2 hθ)
  -- The source is named with probability `μ₀(E)`, and then the worker is sure and complies.
  have htrue : signalProb μ₀ (sourceSignal E) true *
      thresholdValue E θ (posterior μ₀ (sourceSignal E) true) = eventProb μ₀ E := by
    rw [signalProb_sourceSignal_true]
    rcases (eventProb_mem_Icc hμ E).1.lt_or_eq with hpos | hzero
    · have hsrc : 0 < signalProb μ₀ (sourceSignal E) true := by
        rwa [signalProb_sourceSignal_true]
      have hone : eventProb (posterior μ₀ (sourceSignal E) true) E = 1 :=
        eventProb_posterior_eq_one (m := true) hμ (sourceSignal_truthful E) (subset_refl E) hsrc
      simp only [thresholdValue, hone, hθ1, ite_true, mul_one]
    · rw [← hzero, zero_mul]
  rw [thresholdGame_signalValue hμ, expect_induced, Fintype.sum_bool, htrue, hfalse, mul_zero,
    add_zero]

/-- **A verified source beats cheap talk.** Let `0 < μ₀(E) < θ ≤ 1`. No state-independent
message makes the worker comply at all, while the source signal makes her comply with
probability `μ₀(E) > 0`. -/
theorem source_beats_cheapTalk {μ₀ : Ω → ℝ} (hμ : IsBelief μ₀) (E : Finset Ω) {θ : ℝ}
    (hE0 : 0 < eventProb μ₀ E) (hEθ : eventProb μ₀ E < θ) (hθ1 : θ ≤ 1) :
    (∀ (M : Type) [Fintype M] (π : Signal Ω M), StateIndependent π →
      (thresholdGame E θ).signalValue μ₀ π = 0) ∧
    0 < (thresholdGame E θ).signalValue μ₀ (sourceSignal E) := by
  refine ⟨fun M _ π hπ => ?_, ?_⟩
  · rw [stateIndependent_compliance hμ E θ hπ, thresholdValue]
    exact ite_eq_right_iff.2 fun h => absurd h (not_le.2 hEθ)
  · rw [sourceSignal_compliance hμ E (hE0.trans hEθ) hθ1]
    exact hE0

end Verifiable

/-! ## A toy instance

Two states: `true` (the rule is real) and `false`. The prior puts `1/4` on the rule and the
worker complies at belief `1/2`. -/

namespace Toy

/-- The prior: the rule is real with probability `1/4`. -/
noncomputable def prior : Bool → ℝ := fun ω => if ω then 1/4 else 3/4

/-- The rule states. -/
def ruleStates : Finset Bool := {true}

/-- The prior is a belief. -/
theorem prior_isBelief : IsBelief prior := by
  refine ⟨fun ω => by cases ω <;> norm_num [prior], ?_⟩
  simp only [Fintype.sum_bool, prior, ite_true, Bool.false_eq_true, ite_false]
  norm_num

/-- The prior probability of the rule is `1/4`. -/
theorem eventProb_prior : eventProb prior ruleStates = 1/4 := by
  simp only [eventProb, ruleStates, sum_singleton, prior, ite_true]

/-- **The hypotheses of `source_beats_cheapTalk` hold**: `0 < 1/4 < 1/2 ≤ 1`. Every
state-independent message leaves compliance at `0`; the source signal raises it to `1/4`. -/
theorem source_beats_cheapTalk_toy :
    (∀ (M : Type) [Fintype M] (π : Signal Bool M), StateIndependent π →
      (thresholdGame ruleStates (1/2)).signalValue prior π = 0) ∧
    (thresholdGame ruleStates (1/2)).signalValue prior (sourceSignal ruleStates) = 1/4 := by
  refine ⟨(source_beats_cheapTalk prior_isBelief ruleStates (by rw [eventProb_prior]; norm_num)
    (by rw [eventProb_prior]; norm_num) (by norm_num)).1, ?_⟩
  rw [sourceSignal_compliance prior_isBelief ruleStates (by norm_num) (by norm_num),
    eventProb_prior]

/-- The honest admonisher claims the rule exactly when it is real. Both the state and the message
are booleans here: state `true` means the rule is real, message `true` means "the rule is
real". -/
def honest : Signal Bool Bool where
  prob ω b := if b = ω then 1 else 0
  nonneg ω b := by split_ifs <;> norm_num
  sum_eq_one ω := by cases ω <;> simp only [Fintype.sum_bool] <;> norm_num

/-- The poser claims the rule always. -/
def poser : Signal Bool Bool where
  prob _ b := if b then 1 else 0
  nonneg _ b := by split_ifs <;> norm_num
  sum_eq_one _ := by simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]; norm_num

/-- Half the senders are posers. -/
noncomputable def halfPosers : Signal Bool Bool :=
  mixSignal (1/2) (by norm_num) (by norm_num) honest poser

/-- **The bound is attained in this instance.** With half the senders posers, the claim raises
the worker's belief in the rule from `1/4` to exactly `μ₀(E) / (μ₀(E) + l μ₀(Eᶜ)) = 2/5`. The
hypotheses of `mixSignal_ratio` and `eventProb_posterior_le` hold with `l = 1/2`. -/
theorem halfPosers_posterior :
    eventProb (posterior prior halfPosers true) ruleStates = 2/5 ∧
    eventProb prior ruleStates / (eventProb prior ruleStates +
      1/2 * eventProb prior ruleStatesᶜ) = 2/5 ∧
    eventProb (posterior prior halfPosers true) ruleStates ≤
      eventProb prior ruleStates / (eventProb prior ruleStates +
        1/2 * eventProb prior ruleStatesᶜ) := by
  have hcompl : ruleStatesᶜ = ({false} : Finset Bool) := by decide
  have hratio : ∀ ω ∈ ruleStates, ∀ ω' ∈ ruleStatesᶜ,
      1/2 * halfPosers.prob ω true ≤ halfPosers.prob ω' true :=
    mixSignal_ratio (by norm_num) (by norm_num) (rate := 1)
      (fun ω => by simp only [poser, ite_true])
      (fun ω => by cases ω <;> norm_num [honest]) ruleStates
  -- The claim is sent with probability `1/4 · 1 + 3/4 · 1/2 = 5/8`.
  have hsig : signalProb prior halfPosers true = 5/8 := by
    simp only [signalProb, halfPosers, mixSignal, honest, poser, Fintype.sum_bool, prior]
    norm_num
  have hbound := eventProb_posterior_le prior_isBelief.1 hratio (by rw [hsig]; norm_num)
    (by rw [eventProb_prior, hcompl]; norm_num [eventProb, prior])
  refine ⟨?_, ?_, hbound⟩
  · simp only [eventProb, ruleStates, sum_singleton, posterior, hsig]
    norm_num [halfPosers, mixSignal, honest, poser, prior]
  · rw [eventProb_prior, hcompl]
    norm_num [eventProb, prior]

/-- The poser's policy is state independent. -/
theorem poser_stateIndependent : StateIndependent poser := fun _ _ _ => rfl

/-- **The poser babbles.** Its claim has probability one, leaves the worker at her prior, leaves
compliance at `0`, and, read as a corruptor's message with `E` the cheating-pays event, leaves
the cheat probability at `0`. This instantiates `posterior_eq_prior`,
`stateIndependent_compliance`, `stateIndependent_corruptorCheatProb` and
`eventProb_posterior_le_prior`. -/
theorem poser_babbles :
    posterior prior poser true = prior ∧
    (thresholdGame ruleStates (1/2)).signalValue prior poser = 0 ∧
    corruptorCheatProb prior ruleStates (1/2) poser = 0 ∧
    eventProb (posterior prior poser true) ruleStates ≤ eventProb prior ruleStates := by
  have hsig : 0 < signalProb prior poser true := by
    simp only [signalProb, poser, ite_true, one_mul, prior_isBelief.2, zero_lt_one]
  have hzero : thresholdValue ruleStates (1/2) prior = 0 := by
    rw [thresholdValue, eventProb_prior]; norm_num
  refine ⟨posterior_eq_prior prior_isBelief poser_stateIndependent hsig, ?_, ?_,
    eventProb_posterior_le_prior prior_isBelief (fun _ _ _ _ => le_rfl) hsig⟩
  · rw [stateIndependent_compliance prior_isBelief _ _ poser_stateIndependent, hzero]
  · rw [stateIndependent_corruptorCheatProb prior_isBelief _ _ poser_stateIndependent, hzero]

/-- **Naming the source beats silence** in the toy: the posterior of the rule is `1` after the
source and `0` after silence, an instance of `source_maximizes_posterior`. -/
theorem source_beats_silence :
    eventProb (posterior prior (sourceSignal ruleStates) true) ruleStates = 1 ∧
    eventProb (posterior prior (sourceSignal ruleStates) false) ruleStates = 0 ∧
    eventProb (posterior prior (sourceSignal ruleStates) false) ruleStates ≤
      eventProb (posterior prior (sourceSignal ruleStates) true) ruleStates := by
  have hsrc : 0 < signalProb prior (sourceSignal ruleStates) true := by
    rw [signalProb_sourceSignal_true, eventProb_prior]; norm_num
  refine ⟨eventProb_posterior_eq_one (m := true) prior_isBelief
      (sourceSignal_truthful ruleStates) (subset_refl _) hsrc,
    eventProb_posterior_eq_zero fun ω hω => ?_,
    source_maximizes_posterior (src := true) prior_isBelief (sourceSignal_truthful ruleStates)
      (subset_refl _) hsrc false⟩
  simp only [sourceSignal, hω, decide_true, Bool.false_eq_true, ite_false]

end Toy

end LeanInterp.Bridges.PersuasionSwarmSources
