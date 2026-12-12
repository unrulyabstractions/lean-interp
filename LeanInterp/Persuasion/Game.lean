import LeanInterp.Persuasion.Splitting

/-!
# The persuasion game and Proposition 1 (Kamenica and Gentzkow 2011, Section I)

**Notation** (from `Signal.lean`). `μ₀` is the shared prior. A signal `π` sends realization `s`
with probability `π(s | ω)` in state `ω`, and `Pr(s)` is the probability of `s`. `μ_s` is the
posterior after `s`. A distribution `τ` over posteriors is **Bayes plausible** if its mean is
`μ₀`.

Receiver chooses an action `a` from a finite set `A`. Her payoff is `u(a, ω)` and Sender's is
`v(a, ω)`. At a belief `μ` she takes an action that maximizes her expected payoff
`E_μ u(a, ω)`. When several actions tie, she takes one that Sender prefers (the paper's
Sender-preferred equilibrium). We call such an action an **equilibrium action** at `μ`, and
write `â(μ)` for a chosen one (`Game.chosenAction`).

Sender's expected payoff when both players hold the belief `μ` is
`v̂(μ) = E_μ v(â(μ), ω)` (`senderValue`). Every equilibrium action gives the same `v̂(μ)`, so the
tie-break among them does not matter (`senderValue_eq_of_isEquilibriumAction`). The **value** of
a signal is Sender's expected payoff when Receiver plays an equilibrium action at each posterior.

**Proposition 1.** For an interior prior (every state has positive probability) and a payoff
`v*`, the following are equivalent: (i) some signal has value
`v*`; (ii) some straightforward signal has value `v*`; (iii) some Bayes-plausible distribution of
posteriors `τ` has `E_τ v̂ = v*`. A signal is **straightforward** if its realizations are actions
and Receiver follows each recommendation. **Corollary 1** follows: for an interior prior, Sender
benefits from persuasion if and only if some Bayes-plausible `τ` has `E_τ v̂ > v̂(μ₀)`.

**Deviations from the paper.** The paper lets `A` be any compact set and assumes it has at least
two actions, each optimal at some belief. We take `A` finite and use neither assumption. The
paper calls a signal straightforward if `â(μ_s) = s`. Several actions can be optimal and
Sender-preferred, and footnote 2 lets `â(μ)` be any of them. So we only ask that each realized
`s` be some equilibrium action at `μ_s` (`IsStraightforward`). The step (iii) ⇒ (i) uses the
interior prior, through `exists_signal_induces`.

## Main declarations

* `Game`, `expectedPayoff`, `IsReceiverOptimal`, `IsEquilibriumAction`, `Game.chosenAction`,
  `Game.senderValue`.
* `Game.signalValue`, `Game.signalValue_eq_expect`: the value of a signal is `E_τ v̂` for the
  distribution `τ` it induces.
* `Game.IsStraightforward`, `Game.straighten`: from any signal, a straightforward one with the
  same value.
* `Game.proposition_one`: Proposition 1.
* `Game.BenefitsFromPersuasion`, `Game.corollary_one`: Corollary 1.
-/

namespace LeanInterp.Persuasion

open Finset

/-- **A persuasion game** (Section I.A) with finitely many states `Ω` and actions `A`. Receiver
gets `u a ω` and Sender gets `v a ω` when Receiver takes action `a` in state `ω`. -/
structure Game (Ω A : Type) where
  /-- Receiver's payoff `u(a, ω)`. -/
  u : A → Ω → ℝ
  /-- Sender's payoff `v(a, ω)`. -/
  v : A → Ω → ℝ

variable {Ω A : Type} [Fintype Ω]

/-- The expected payoff `E_μ f(a, ω) = ∑_ω μ(ω) f(a, ω)` of action `a` under the belief `μ`. -/
def expectedPayoff (μ : Ω → ℝ) (f : A → Ω → ℝ) (a : A) : ℝ := ∑ ω, μ ω * f a ω

/-- Expected payoffs are linear in the belief. -/
theorem expectedPayoff_sum {ι : Type*} (t : Finset ι) (w : ι → ℝ) (μ : ι → Ω → ℝ)
    (f : A → Ω → ℝ) (a : A) :
    expectedPayoff (∑ i ∈ t, w i • μ i) f a = ∑ i ∈ t, w i * expectedPayoff (μ i) f a := by
  simp only [expectedPayoff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ => by ring

/-- Expected payoffs are linear in the belief, for a mixture of two beliefs. -/
theorem expectedPayoff_mix (μ ν : Ω → ℝ) (p q : ℝ) (f : A → Ω → ℝ) (a : A) :
    expectedPayoff (p • μ + q • ν) f a = p * expectedPayoff μ f a + q * expectedPayoff ν f a := by
  simp only [expectedPayoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
    mul_sum, mul_assoc]

namespace Game

variable (G : Game Ω A)

/-- Action `a` is **optimal for Receiver** at belief `μ`: no action has a higher expected
payoff for her. -/
def IsReceiverOptimal (μ : Ω → ℝ) (a : A) : Prop :=
  ∀ a', expectedPayoff μ G.u a' ≤ expectedPayoff μ G.u a

/-- Action `a` is an **equilibrium action** at belief `μ`: it is optimal for Receiver, and among
her optimal actions it gives Sender the highest expected payoff. This is the paper's
Sender-preferred tie-breaking. -/
def IsEquilibriumAction (μ : Ω → ℝ) (a : A) : Prop :=
  G.IsReceiverOptimal μ a ∧
    ∀ a', G.IsReceiverOptimal μ a' → expectedPayoff μ G.v a' ≤ expectedPayoff μ G.v a

/-- Every belief has an equilibrium action: Receiver's optimal actions form a nonempty finite set,
and Sender's favorite among them is one. -/
theorem exists_isEquilibriumAction [Finite A] [Nonempty A] (μ : Ω → ℝ) :
    ∃ a, G.IsEquilibriumAction μ a := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨a₀, -, ha₀⟩ := exists_max_image univ (expectedPayoff μ G.u) univ_nonempty
  set opt := univ.filter fun a => G.IsReceiverOptimal μ a
  have hopt : opt.Nonempty := ⟨a₀, mem_filter.2 ⟨mem_univ _, fun a' => ha₀ a' (mem_univ _)⟩⟩
  obtain ⟨a, ha, hmax⟩ := exists_max_image opt (expectedPayoff μ G.v) hopt
  exact ⟨a, (mem_filter.1 ha).2, fun a' ha' => hmax a' (mem_filter.2 ⟨mem_univ _, ha'⟩)⟩

/-- **Receiver's equilibrium action** `â(μ)`: a chosen equilibrium action at `μ`. -/
noncomputable def chosenAction [Finite A] [Nonempty A] (μ : Ω → ℝ) : A :=
  (G.exists_isEquilibriumAction μ).choose

/-- The chosen action is an equilibrium action. -/
theorem chosenAction_spec [Finite A] [Nonempty A] (μ : Ω → ℝ) :
    G.IsEquilibriumAction μ (G.chosenAction μ) :=
  (G.exists_isEquilibriumAction μ).choose_spec

/-- **Sender's payoff at a common belief**, `v̂(μ) = E_μ v(â(μ), ω)` (Section I.B). -/
noncomputable def senderValue [Finite A] [Nonempty A] (μ : Ω → ℝ) : ℝ :=
  expectedPayoff μ G.v (G.chosenAction μ)

/-- All equilibrium actions give Sender the same expected payoff `v̂(μ)`. -/
theorem senderValue_eq_of_isEquilibriumAction [Finite A] [Nonempty A] {μ : Ω → ℝ} {a : A}
    (ha : G.IsEquilibriumAction μ a) : G.senderValue μ = expectedPayoff μ G.v a :=
  le_antisymm (ha.2 _ (G.chosenAction_spec μ).1) ((G.chosenAction_spec μ).2 _ ha.1)

/-- If `a` is optimal for Receiver at every belief `μ i` of positive weight, then weighting by
`w i` keeps `a` at least as good as any action `b` at every component. -/
theorem weighted_le_of_isReceiverOptimal {ι : Type*} {t : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ t, 0 ≤ w i) {μ : ι → Ω → ℝ} {a : A}
    (h : ∀ i ∈ t, 0 < w i → G.IsReceiverOptimal (μ i) a) :
    ∀ i ∈ t, ∀ b, w i * expectedPayoff (μ i) G.u b ≤ w i * expectedPayoff (μ i) G.u a := by
  intro i hi b
  rcases (hw i hi).lt_or_eq with hpos | hzero
  · exact mul_le_mul_of_nonneg_left (h i hi hpos b) (hw i hi)
  · simp [← hzero]

/-- **Optimality at a mixture passes to its components.** Let `a` be optimal for Receiver at
every belief `μ i` of positive weight. If an action `b` is optimal at the mixture `∑ w i • μ i`,
then `b` ties with `a` at every component of positive weight, so `b` is optimal there too. -/
theorem isReceiverOptimal_of_sum {ι : Type*} {t : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ t, 0 ≤ w i)
    {μ : ι → Ω → ℝ} {a b : A} (h : ∀ i ∈ t, 0 < w i → G.IsReceiverOptimal (μ i) a)
    (hb : G.IsReceiverOptimal (∑ i ∈ t, w i • μ i) b) :
    ∀ i ∈ t, 0 < w i → G.IsReceiverOptimal (μ i) b := by
  have hopt := G.weighted_le_of_isReceiverOptimal hw h
  -- The weighted gaps between `a` and `b` are nonnegative and add up to zero.
  have hgap : ∀ i ∈ t,
      w i * expectedPayoff (μ i) G.u a - w i * expectedPayoff (μ i) G.u b = 0 := by
    have hnn : ∀ i ∈ t,
        0 ≤ w i * expectedPayoff (μ i) G.u a - w i * expectedPayoff (μ i) G.u b :=
      fun i hi => sub_nonneg.2 (hopt i hi b)
    have hsum : ∑ i ∈ t,
        (w i * expectedPayoff (μ i) G.u a - w i * expectedPayoff (μ i) G.u b) = 0 := by
      have hba := hb a
      simp only [expectedPayoff_sum] at hba
      rw [sum_sub_distrib]
      exact le_antisymm (sub_nonpos.2 hba) (sub_nonneg.2 (sum_le_sum fun i hi => hopt i hi b))
    exact (sum_eq_zero_iff_of_nonneg hnn).1 hsum
  intro i hi hpos
  have htie : expectedPayoff (μ i) G.u b = expectedPayoff (μ i) G.u a := by
    have := hgap i hi
    rw [← mul_sub] at this
    exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hpos.ne')).symm
  exact fun c => htie ▸ h i hi hpos c

/-- **Equilibrium actions survive mixing.** If `a` is an equilibrium action at every belief
`μ i` of positive weight, it is one at the mixture `∑ w i • μ i`. Expected payoffs are linear in
the belief. An action `b` optimal at the mixture is optimal at each component
(`isReceiverOptimal_of_sum`), and there Sender weakly prefers `a` to `b`. -/
theorem isEquilibriumAction_sum {ι : Type*} (t : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ t, 0 ≤ w i)
    (μ : ι → Ω → ℝ) {a : A} (h : ∀ i ∈ t, 0 < w i → G.IsEquilibriumAction (μ i) a) :
    G.IsEquilibriumAction (∑ i ∈ t, w i • μ i) a := by
  have hoptA : ∀ i ∈ t, 0 < w i → G.IsReceiverOptimal (μ i) a := fun i hi hpos => (h i hi hpos).1
  refine ⟨fun b => ?_, fun b hb => ?_⟩
  · simp only [expectedPayoff_sum]
    exact sum_le_sum fun i hi => G.weighted_le_of_isReceiverOptimal hw hoptA i hi b
  have hbopt := G.isReceiverOptimal_of_sum hw hoptA hb
  simp only [expectedPayoff_sum]
  refine sum_le_sum fun i hi => ?_
  rcases (hw i hi).lt_or_eq with hpos | hzero
  · exact mul_le_mul_of_nonneg_left ((h i hi hpos).2 b (hbopt i hi hpos)) (hw i hi)
  · simp [← hzero]

/-! ### The value of a signal -/

variable [Fintype A] {S : Type} [Fintype S] {μ₀ : Ω → ℝ}

/-- **The value of a signal** (Section I.A): Sender's expected payoff
`∑_s ∑_ω π(s | ω) μ₀(ω) v(â(μ_s), ω)` when Receiver plays her equilibrium action `â(μ_s)` at
each posterior `μ_s`. -/
noncomputable def signalValue [Nonempty A] (μ₀ : Ω → ℝ) (π : Signal Ω S) : ℝ :=
  ∑ s, ∑ ω, π.prob ω s * μ₀ ω * G.v (G.chosenAction (posterior μ₀ π s)) ω

omit [Fintype A] in
/-- Let Receiver play any equilibrium action `σ s` at each realized posterior. Then Sender's
payoff is `∑_s Pr(s) v̂(μ_s)`, where `Pr(s)` is `signalProb`, the probability of `s`. -/
theorem sum_payoff_eq_expect [Finite A] [Nonempty A] (hμ : ∀ ω, 0 ≤ μ₀ ω) (π : Signal Ω S)
    (σ : S → A)
    (hσ : ∀ s, 0 < signalProb μ₀ π s → G.IsEquilibriumAction (posterior μ₀ π s) (σ s)) :
    ∑ s, ∑ ω, π.prob ω s * μ₀ ω * G.v (σ s) ω
      = ∑ s, signalProb μ₀ π s * G.senderValue (posterior μ₀ π s) := by
  refine sum_congr rfl fun s _ => ?_
  have hjoint : ∑ ω, π.prob ω s * μ₀ ω * G.v (σ s) ω
      = signalProb μ₀ π s * expectedPayoff (posterior μ₀ π s) G.v (σ s) := by
    simp only [expectedPayoff, mul_sum, ← mul_assoc, signalProb_mul_posterior hμ]
  rw [hjoint]
  rcases (signalProb_nonneg hμ (π := π) s).lt_or_eq with hpos | hzero
  · rw [G.senderValue_eq_of_isEquilibriumAction (hσ s hpos)]
  · rw [← hzero, zero_mul, zero_mul]

/-- **The value of a signal is `E_τ v̂`** for the distribution of posteriors `τ` it induces
(Section I.B). -/
theorem signalValue_eq_expect [Nonempty A] (hμ : ∀ ω, 0 ≤ μ₀ ω) (π : Signal Ω S) :
    G.signalValue μ₀ π = expect (induced μ₀ π) G.senderValue := by
  rw [expect_induced, signalValue]
  exact G.sum_payoff_eq_expect hμ π _ fun s _ => G.chosenAction_spec _

/-- A signal is **straightforward** (Section I.B) if its realizations are actions and each
realized recommendation is an equilibrium action at the posterior it leads to. Receiver then
follows the recommendation. -/
def IsStraightforward (μ₀ : Ω → ℝ) (π : Signal Ω A) : Prop :=
  ∀ a, 0 < signalProb μ₀ π a → G.IsEquilibriumAction (posterior μ₀ π a) a

/-- The value of a straightforward signal is `∑_a ∑_ω π(a | ω) μ₀(ω) v(a, ω)`: Sender's payoff
when Receiver follows every recommendation. -/
theorem signalValue_of_isStraightforward [Nonempty A] (hμ : ∀ ω, 0 ≤ μ₀ ω) {π : Signal Ω A}
    (hπ : G.IsStraightforward μ₀ π) :
    G.signalValue μ₀ π = ∑ a, ∑ ω, π.prob ω a * μ₀ ω * G.v a ω := by
  rw [G.signalValue_eq_expect hμ, expect_induced]
  exact (G.sum_payoff_eq_expect hμ π id hπ).symm

open Classical in
/-- **Straightening a signal** (proof of (i) ⇒ (ii) in Proposition 1). Replace each realization
`s` by the action `â(μ_s)` it leads to: `π'(a | ω) = ∑_{s : â(μ_s) = a} π(s | ω)`. -/
noncomputable def straighten [Nonempty A] (μ₀ : Ω → ℝ) (π : Signal Ω S) : Signal Ω A where
  prob ω a := ∑ s with G.chosenAction (posterior μ₀ π s) = a, π.prob ω s
  nonneg ω a := sum_nonneg fun s _ => π.nonneg ω s
  sum_eq_one ω := by
    rw [Finset.sum_fiberwise (univ : Finset S) (fun s => G.chosenAction (posterior μ₀ π s))
      (fun s => π.prob ω s)]
    exact π.sum_eq_one ω

open Classical in
/-- The posterior after recommendation `a` mixes the old posteriors that led to `a`, with
weights `Pr(s) / Pr(a)`. -/
theorem posterior_straighten [Nonempty A] (hμ : ∀ ω, 0 ≤ μ₀ ω) (π : Signal Ω S) (a : A) :
    posterior μ₀ (G.straighten μ₀ π) a
      = ∑ s with G.chosenAction (posterior μ₀ π s) = a,
          (signalProb μ₀ π s / signalProb μ₀ (G.straighten μ₀ π) a) • posterior μ₀ π s := by
  funext ω
  simp only [posterior, straighten, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
  rw [sum_div]
  refine sum_congr rfl fun s _ => ?_
  have hjoint := signalProb_mul_posterior hμ (π := π) s ω
  simp only [posterior] at hjoint
  rw [div_mul_eq_mul_div, hjoint]

/-- **The straightened signal is straightforward.** Each recommendation `a` is an equilibrium
action at every old posterior that led to it. So it is one at their mixture
(`isEquilibriumAction_sum`). -/
theorem isStraightforward_straighten [Nonempty A] (hμ : ∀ ω, 0 ≤ μ₀ ω) (π : Signal Ω S) :
    G.IsStraightforward μ₀ (G.straighten μ₀ π) := by
  classical
  intro a ha
  rw [G.posterior_straighten hμ π a]
  refine G.isEquilibriumAction_sum _ _ (fun s _ => div_nonneg (signalProb_nonneg hμ s) ha.le) _
    fun s hs _ => ?_
  rw [← (mem_filter.1 hs).2]
  exact G.chosenAction_spec _

/-- **Straightening keeps the value.** -/
theorem signalValue_straighten [Nonempty A] (hμ : ∀ ω, 0 ≤ μ₀ ω) (π : Signal Ω S) :
    G.signalValue μ₀ (G.straighten μ₀ π) = G.signalValue μ₀ π := by
  classical
  rw [G.signalValue_of_isStraightforward hμ (G.isStraightforward_straighten hμ π), signalValue]
  -- Both sides group the realizations `s` by the action `â(μ_s)` they lead to.
  simp only [straighten, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [← Finset.sum_fiberwise (univ : Finset S) (fun s => G.chosenAction (posterior μ₀ π s))
    (fun s => π.prob ω s * μ₀ ω * G.v (G.chosenAction (posterior μ₀ π s)) ω)]
  refine sum_congr rfl fun a _ => sum_congr rfl fun s hs => ?_
  rw [(mem_filter.1 hs).2]

/-- **From a signal to a distribution of posteriors** (the step (i) ⇒ (iii) of Proposition 1).
The distribution a signal induces is Bayes plausible, and its `E_τ v̂` is the signal's value. -/
theorem exists_bayesPlausible_of_signal [Nonempty A] (hμ : IsBelief μ₀) (π : Signal Ω S) :
    ∃ τ : PosteriorDist Ω, BayesPlausible μ₀ τ ∧ expect τ G.senderValue = G.signalValue μ₀ π :=
  ⟨induced μ₀ π, bayesPlausible_induced hμ, (G.signalValue_eq_expect hμ.1 π).symm⟩

/-- **From a distribution of posteriors to a signal** (the step (iii) ⇒ (i) of Proposition 1).
For an interior prior, every Bayes-plausible `τ` is induced by a signal whose value is `E_τ v̂`. -/
theorem exists_signal_of_bayesPlausible [Nonempty A] (hμ₀ : IsInterior μ₀) {τ : PosteriorDist Ω}
    (hτ : BayesPlausible μ₀ τ) :
    ∃ (S : Type) (_ : Fintype S) (π : Signal Ω S),
      G.signalValue μ₀ π = expect τ G.senderValue := by
  obtain ⟨S, _, π, hπ⟩ := exists_signal_induces hμ₀ hτ
  exact ⟨S, inferInstance, π, by rw [G.signalValue_eq_expect hμ₀.1.1, hπ]⟩

/-- **Proposition 1** (Kamenica and Gentzkow 2011). For an interior prior `μ₀` and a payoff
`v*`, the following are equivalent:
(i) some signal has value `v*`;
(ii) some straightforward signal has value `v*`;
(iii) some Bayes-plausible distribution of posteriors `τ` has `E_τ v̂ = v*`. -/
theorem proposition_one [Nonempty A] (hμ₀ : IsInterior μ₀) (vStar : ℝ) :
    List.TFAE
      [∃ (S : Type) (_ : Fintype S) (π : Signal Ω S), G.signalValue μ₀ π = vStar,
       ∃ π : Signal Ω A, G.IsStraightforward μ₀ π ∧ G.signalValue μ₀ π = vStar,
       ∃ τ : PosteriorDist Ω, BayesPlausible μ₀ τ ∧ expect τ G.senderValue = vStar] := by
  have hμ := hμ₀.1.1
  tfae_have 1 → 2 := by
    rintro ⟨S, _, π, hπ⟩
    exact ⟨G.straighten μ₀ π, G.isStraightforward_straighten hμ π,
      (G.signalValue_straighten hμ π).trans hπ⟩
  tfae_have 2 → 1 := fun ⟨π, _, hπ⟩ => ⟨A, inferInstance, π, hπ⟩
  tfae_have 1 → 3 := by
    rintro ⟨S, _, π, rfl⟩
    exact G.exists_bayesPlausible_of_signal hμ₀.1 π
  tfae_have 3 → 1 := by
    rintro ⟨τ, hτ, rfl⟩
    exact G.exists_signal_of_bayesPlausible hμ₀ hτ
  tfae_finish

/-! ### Corollary 1 -/

/-- Sender's payoff when Receiver learns nothing is `v̂(μ₀)`: every signal with a single
realization has value `v̂(μ₀)`. -/
theorem signalValue_uninformative [Nonempty A] (hμ : IsBelief μ₀) (π : Signal Ω Unit) :
    G.signalValue μ₀ π = G.senderValue μ₀ := by
  have hP : signalProb μ₀ π () = 1 := by
    simpa only [univ_unique, sum_singleton] using sum_signalProb (π := π) hμ
  have hpost : posterior μ₀ π () = μ₀ := by
    funext ω
    have h1 : π.prob ω () = 1 := by
      simpa only [univ_unique, sum_singleton] using π.sum_eq_one ω
    rw [posterior, hP, h1, one_mul, div_one]
  rw [G.signalValue_eq_expect hμ.1, expect_induced]
  simp only [univ_unique, sum_singleton, hP, hpost, one_mul]

/-- **Sender benefits from persuasion** (Section I.A) if some signal has a strictly positive gain:
its value exceeds `v̂(μ₀)`, Sender's payoff when Receiver learns nothing. -/
def BenefitsFromPersuasion [Nonempty A] (μ₀ : Ω → ℝ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (π : Signal Ω S), G.senderValue μ₀ < G.signalValue μ₀ π

/-- **Corollary 1, first part.** For an interior prior, Sender benefits from persuasion if and
only if some Bayes-plausible distribution of posteriors `τ` has `E_τ v̂ > v̂(μ₀)`. -/
theorem corollary_one [Nonempty A] (hμ₀ : IsInterior μ₀) :
    G.BenefitsFromPersuasion μ₀ ↔
      ∃ τ : PosteriorDist Ω, BayesPlausible μ₀ τ ∧ G.senderValue μ₀ < expect τ G.senderValue := by
  constructor
  · rintro ⟨S, _, π, hπ⟩
    obtain ⟨τ, hτ, hv⟩ := G.exists_bayesPlausible_of_signal hμ₀.1 π
    exact ⟨τ, hτ, hv ▸ hπ⟩
  · rintro ⟨τ, hτ, hv⟩
    obtain ⟨S, _, π, hπ⟩ := G.exists_signal_of_bayesPlausible hμ₀ hτ
    exact ⟨S, inferInstance, π, hπ ▸ hv⟩

/-- **Corollary 1, second part.** For an interior prior, the values of signals are exactly the
expectations `E_τ v̂` over Bayes-plausible `τ`. So a signal is optimal exactly when its value is
the largest `E_τ v̂` subject to `∑_μ τ(μ) μ = μ₀`, if such a largest value exists. -/
theorem signalValues_eq_bayesPlausible_expects [Nonempty A] (hμ₀ : IsInterior μ₀) :
    {z | ∃ (S : Type) (_ : Fintype S) (π : Signal Ω S), G.signalValue μ₀ π = z}
      = {z | ∃ τ : PosteriorDist Ω, BayesPlausible μ₀ τ ∧ expect τ G.senderValue = z} := by
  ext z
  exact (G.proposition_one hμ₀ z).out 1 3

end Game

end LeanInterp.Persuasion
