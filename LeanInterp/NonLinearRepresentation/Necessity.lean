import LeanInterp.NonLinearRepresentation.Assumptions
import LeanInterp.NonLinearRepresentation.InterventionMap

/-!
# Two hypotheses of Theorem 1 that its conclusion forces

We check that two hypotheses of `theorem1` are needed. In both cases the conclusion of Theorem 1
implies the hypothesis, so no weaker statement can drop it.

* **Bounded node values** (`ValueBound`, our added hypothesis). Definition 1 asks `τ` to be
  surjective. Each node map `τ_η` reads countably many real numbers, so a node with more than
  continuum many values cannot be reached (`valueBound_of_isTauAbstractionOn`). For instance no
  algorithm whose nodes are all valued in sets of reals abstracts any network, given an input and a
  node (`not_isInputRestrictedDistributedAbstraction_setReal`). One such node already suffices, by
  `valueBound_of_isTauAbstractionOn`. The paper does not bound the node values
  in the statement of Theorem 1. Its Figure 6 draws node values as real vectors.
* **The network solves the task** (Assumption 5). The empty intervention is input-restricted, so
  Equation (6) for it says that the network's prediction is the algorithm's output
  (`solvesTask_of_isInputRestrictedTauAbstraction`).
-/

namespace NonLinearRepresentation

open Cardinal

variable {X Y Node : Type} {Val : Node → Type}

/-- The values of a block of latent variables: at most continuum many, since there are countably
many latent variables. -/
theorem mk_bVal_le {N : Network X Y} (blockOf : N.Latent → Option Node) (η : Node) :
    #(BVal blockOf (some η)) ≤ 𝔠 := by
  change #({v : N.Latent // blockOf v = some η} → ℝ) ≤ 𝔠
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_real]
  calc 𝔠 ^ #{v : N.Latent // blockOf v = some η} ≤ 𝔠 ^ ℵ₀ :=
        Cardinal.power_le_power_left continuum_ne_zero Cardinal.mk_le_aleph0
    _ = 𝔠 := Cardinal.continuum_power_aleph0

/-- **Definition 1 forces bounded node values.** If `A` is a `τ`-abstraction of `N` for any sets
of interventions, and there is an input, then every node has a value and at most continuum many. -/
theorem valueBound_of_isTauAbstractionOn [Nonempty X] {A : Algorithm X Y Node Val}
    {N : Network X Y} {τ : DistributedMap N Val} {argmax : (Y → ℝ) → Y}
    {IA : Set (AlgIntervention Y Val)} {IN : Set (NetIntervention τ.blockOf)}
    (h : τ.IsTauAbstractionOn argmax A IA IN) : ValueBound Val := by
  intro η
  refine ⟨⟨A.runNodes (Classical.arbitrary X) AlgIntervention.none η⟩, ?_⟩
  -- every value of `η` is `τ_η` of some block value
  have hsurj : Function.Surjective (τ.tauNode η) := by
    intro v
    classical
    obtain ⟨s, hs⟩ := h.surjective (Function.update
      (fun o ↦ A.state (Classical.arbitrary X) AlgIntervention.none o) (some η) v)
    refine ⟨τ.blockVal s (some η), ?_⟩
    have := congrFun hs (some η)
    simpa [DistributedMap.tau] using this
  exact (Cardinal.mk_le_of_surjective hsurj).trans (mk_bVal_le τ.blockOf η)

/-- **No algorithm whose nodes are valued in sets of reals abstracts a network**, for any `τ` and
any sets of interventions: there are `2^𝔠 > 𝔠` sets of reals. The statement asks every node to be
valued in `Set ℝ`, with at least one input and one node. A single node valued in `Set ℝ` already
rules out abstraction, by `valueBound_of_isTauAbstractionOn`. -/
theorem not_isTauAbstractionOn_setReal [Nonempty X] [Nonempty Node]
    (A : Algorithm X Y Node fun _ ↦ Set ℝ) {N : Network X Y} (τ : DistributedMap N fun _ ↦ Set ℝ)
    (argmax : (Y → ℝ) → Y) (IA : Set (AlgIntervention Y fun _ ↦ Set ℝ))
    (IN : Set (NetIntervention τ.blockOf)) : ¬ τ.IsTauAbstractionOn argmax A IA IN := by
  intro h
  have hle := (valueBound_of_isTauAbstractionOn h (Classical.arbitrary Node)).2
  rw [Cardinal.mk_set, Cardinal.mk_real] at hle
  exact absurd hle (not_le.2 (Cardinal.cantor 𝔠))

/-- **Theorem 1 fails for nodes valued in sets of reals**: an algorithm whose nodes are all valued
in `Set ℝ`, with at least one input and one node, is never an input-restricted distributed
abstraction of a network. A single node valued in `Set ℝ` already suffices, by
`valueBound_of_isTauAbstractionOn`. -/
theorem not_isInputRestrictedDistributedAbstraction_setReal [Nonempty X] [Nonempty Node]
    (A : Algorithm X Y Node fun _ ↦ Set ℝ) (N : Network X Y) (argmax : (Y → ℝ) → Y) :
    ¬ IsInputRestrictedDistributedAbstraction A N argmax := fun ⟨τ, h⟩ ↦
  not_isTauAbstractionOn_setReal A τ argmax _ _ h

namespace Network

variable (N : Network X Y) (phi : (ℓ : ℕ) → N.Hid ℓ ≃ N.Hid ℓ)
  (blockOf : N.Latent → Option Node)

/-- Without interventions, the network's activations are `f^{:ℓ}(x)`. -/
theorem post_none (x : X) {ℓ : ℕ} (h1 : 1 ≤ ℓ) :
    N.post phi blockOf (fun _ ↦ none) x ℓ = N.hidden x ℓ := by
  induction ℓ, h1 using Nat.le_induction with
  | base => exact N.interv_none phi blockOf _
  | succ ℓ h1 ih =>
    rw [Network.post, N.interv_none, N.pre_succ phi blockOf _ x h1, ih, N.hidden_succ x h1]

/-- Without interventions, the network's output is `p_N(· ∣ x)`. -/
theorem outp_none (x : X) : N.outp phi blockOf (fun _ ↦ none) x = N.outputScores x := by
  rw [Network.outp]
  change N.head (N.post phi blockOf (fun _ ↦ none) x N.L) = _
  rw [N.post_none phi blockOf x N.one_le_L, ← N.rest_L, N.rest_hidden x N.one_le_L le_rfl]

end Network

/-- **Equation (6) forces Assumption 5.** If `A` is an input-restricted `τ`-abstraction of `N`,
then the network predicts what the algorithm computes: `argmax p_N(· ∣ x) = f_A(x)`. -/
theorem solvesTask_of_isInputRestrictedTauAbstraction {A : Algorithm X Y Node Val}
    {N : Network X Y} {τ : DistributedMap N Val} {argmax : (Y → ℝ) → Y}
    (h : IsInputRestrictedTauAbstraction A τ argmax) : SolvesTask N argmax A.compute := by
  intro x
  have : ∀ o, Nonempty (IntVal Y Val o) := fun o ↦ by
    cases o with
    | none => exact ⟨argmax 0⟩
    | some η => exact ⟨A.runNodes x AlgIntervention.none η⟩
  set I : NetIntervention τ.blockOf := fun _ ↦ none
  have hI : I ∈ τ.netInputRestricted := InputRestricted.none
  -- the empty algorithm intervention is `ω_τ` of the empty network intervention
  have hnone : τ.OmegaRel argmax I AlgIntervention.none := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro _
      obtain ⟨s, hs⟩ := h.surjective n
      exact ⟨s, fun o c hc ↦ (by cases hc), hs⟩
    · intro _ o c hc
      cases hc
  obtain ⟨J, -, hJ⟩ := h.maps I hI
  have hcorr := congrFun (h.correspond x I hI J hJ) none
  rw [DistributedMap.state_eq_of_omegaRel τ argmax A hJ hnone x] at hcorr
  change argmax (N.outp τ.phi τ.blockOf I x) = A.state x AlgIntervention.none none at hcorr
  rw [N.outp_none] at hcorr
  exact hcorr

end NonLinearRepresentation
