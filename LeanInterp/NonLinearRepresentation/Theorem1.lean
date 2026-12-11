import LeanInterp.NonLinearRepresentation.Invariants
import LeanInterp.NonLinearRepresentation.InterventionMap
import LeanInterp.NonLinearRepresentation.Lemma6

/-!
# Theorem 1: under Assumptions 1 to 5, every algorithm abstracts every network (Section 4)

**Theorem 1** of Sutter et al. says that, under Assumptions 1 to 5, any algorithm `A` is an
input-restricted distributed abstraction of any network `N` (Definition 7). This file proves it as
`theorem1` for interventions on whole node blocks (see the scope paragraph below), using the
construction of `Construction.lean`. Besides Assumptions 1 to 5 we use the
four hypotheses listed in `Assumptions.lean`: `IsArgmax`, `ValueBound`, `LayersContinuous` and
`Finite Y`.

**Scope: interventions on whole blocks.** The latent variables `ψ^ϕ_int` are the hidden neurons
seen through the alignment map `ϕ`. They split into a block `ψ^ϕ_η` for each node `η` and an unused
block `ψ^ϕ_⊥`. A network intervention here (`NetIntervention`) fixes some whole node blocks and
possibly the output, and nothing else. We call this the **block-only** reading of Definition 7.
Alternative Definition 1 of the paper allows an intervention on any subset `ψ^ϕ` of `ψ^ϕ_int`,
including `ψ^ϕ_⊥` and parts of node blocks. So `theorem1` proves Theorem 1 for the block-only
reading. The paper's literal Theorem 1, with interventions on any subset, is open (see
`STATUS.md`).

Continuity, finite `Y` and Assumption 3 enter only through `FreshRoom` (`freshRoom_of_continuous`).
The general form, `theorem1_of_freshRoom`, assumes `FreshRoom` directly, or that there is at most
one input. With at most one input no intervention changes a node, so no run needs a fresh
activation.

Terms from `Construction.lean`: a **configuration** is an input with values for all nodes. Each node
value has a real **code**. The **target latent vector** `enc ℓ c` of a configuration `c` puts each
node's code in that node's neuron. `cPre ℓ c` is the activation that the layer maps carry into
layer `ℓ` for `c`. `cPost ℓ c` is the same activation, or a fresh one when an intervention changes
a node of layer `ℓ`. The bijection `ϕ_ℓ` sends `cPost ℓ c` to `enc ℓ c` (`phiC_spec`).

The proof runs by induction over input-restricted network interventions, and inside it by
induction over layers. For an intervention `I` with algorithm image `J = ω_τ(I)` and input `x`, the
network's activation at every hidden layer `ℓ` is `cPost ℓ c`, where `c` is the configuration of
the algorithm's run on `x` under `J` (`post_eq_cPost`). The values that `I` patches in come from
other runs, so by the outer induction they are codes of node values. Patching the code of a node
value into the target latent vector of the unpatched run gives the target latent vector of the
patched run.

## Main declarations

* `MatchableOrdering.post_eq_cPost`: the network's activations follow the construction.
* `MatchableOrdering.tau_netRun_of_post`: reading the network through `τ` gives the algorithm.
* `MatchableOrdering.post_eq_cPost_of_mem`: the induction over input-restricted interventions.
* `theorem1_of_freshRoom`: Theorem 1, with `FreshRoom` as a hypothesis.
* `theorem1`: Theorem 1, with continuity and finitely many classes.
-/

namespace NonLinearRepresentation

open DistributedMap

variable {X Y Node : Type} {Val : Node → Type} {A : Algorithm X Y Node Val} {N : Network X Y}

namespace MatchableOrdering

variable (M : MatchableOrdering A N)

/-! ## Comparing a run with the same run below a layer

To compute the activation of layer `ℓ` under `J`, we compare with the run `c1` under
`restrictBelow ℓ J`. That run keeps only the fixes below layer `ℓ`, so it changes no node of layer
`ℓ`, and its activation at layer `ℓ` is the activation that enters layer `ℓ` under `J`. -/

/-- Keep only the fixes of `J` on nodes of layers below `ℓ`, and drop the fixed output. -/
def restrictBelow (ℓ : ℕ) (J : AlgIntervention Y Val) : AlgIntervention Y Val
  | none => none
  | some η => if M.layer η < ℓ then J (some η) else none

/-- Dropping fixes keeps an intervention input-restricted. -/
theorem restrictBelow_mem {ℓ : ℕ} {J : AlgIntervention Y Val} (hJ : J ∈ algInputRestricted A) :
    M.restrictBelow ℓ J ∈ algInputRestricted A := by
  refine InputRestricted.mono_values hJ fun o ↦ ?_
  cases o with
  | none => exact Or.inl rfl
  | some η =>
    by_cases h : M.layer η < ℓ
    · exact Or.inr (by simp [restrictBelow, h])
    · exact Or.inl (by simp [restrictBelow, h])

/-- Below layer `ℓ`, dropping the fixes of later layers changes no node value. -/
theorem runNodes_restrictBelow (x : X) {ℓ : ℕ} (J : AlgIntervention Y Val) (η : Node)
    (hη : M.layer η < ℓ) : A.runNodes x (M.restrictBelow ℓ J) η = A.runNodes x J η := by
  induction η using A.wf.induction with
  | _ η ih =>
    have hfix : M.restrictBelow ℓ J (some η) = J (some η) := by simp [restrictBelow, hη]
    have hmech : (fun η' (_ : A.prec η' η) ↦ A.runNodes x (M.restrictBelow ℓ J) η') =
        fun η' _ ↦ A.runNodes x J η' := by
      funext η' hη'
      exact ih η' hη' ((M.respects η' η hη').trans hη)
    rw [A.runNodes_eq, hfix, hmech, ← A.runNodes_eq]

/-- The restricted run agrees with the full run below layer `ℓ`. -/
theorem agreeUpTo_restrictBelow (x : X) (ℓ : ℕ) (J : AlgIntervention Y Val) :
    M.AgreeUpTo (ℓ - 1) (x, A.runNodes x (M.restrictBelow ℓ J)) (x, A.runNodes x J) :=
  ⟨rfl, fun η hη ↦ M.runNodes_restrictBelow x J η (by have := M.one_le_layer η; omega)⟩

/-- The restricted run does not deviate at layer `ℓ`: it fixes no node there. -/
theorem not_deviates_restrictBelow (x : X) (ℓ : ℕ) (J : AlgIntervention Y Val) :
    ¬ M.Deviates ℓ (x, A.runNodes x (M.restrictBelow ℓ J)) := by
  rintro ⟨η, hη, hne⟩
  exact hne (A.runNodes_of_none (by simp [restrictBelow, hη]))

/-- Fixing every node to its value in `s` gives exactly `s`. -/
theorem runNodes_fixUpTo_L (x : X) (s : (η : Node) → Val η) :
    A.runNodes x (M.fixUpTo (Y := Y) N.L s) = s := by
  funext η
  exact A.runNodes_of_some (by simp [fixUpTo, M.layer_le η])

/-! ## The network follows the construction -/

variable [∀ η, Nonempty (Val η)] [Countable X] (hV : ValueBound Val) (hInj : InputInjective N)
  (hS : Subsingleton X ∨ FreshRoom N)

include hInj hS in
/-- If the network's activation at the layer of node `η` follows the construction for a reachable
configuration `c`, then the neuron of `η` holds the code of `η`'s value in `c`. -/
theorem latent_slot {I : NetIntervention (M.tauMap hV).blockOf} {x : X} {c : Config X Val}
    (hc : c ∈ A.reach) (η : Node)
    (hpost : N.post (M.tauMap hV).phi (M.tauMap hV).blockOf I x (M.layer η) =
      M.cPost (M.layer η) c) :
    N.latent (M.tauMap hV).phi ((M.tauMap hV).netRun I x) (M.slot η) = hV.code η (c.2 η) := by
  change M.phiC hV (M.layer η) (N.post (M.tauMap hV).phi (M.tauMap hV).blockOf I x (M.layer η))
    (M.slot η).2 = _
  rw [hpost, M.phiC_spec hV hInj hS (M.one_le_layer η) (M.layer_le η) c hc, M.enc_slot]

include hInj hS in
/-- **The network's activations follow the construction.** Let `I` be a network intervention whose
algorithm image `J` is input-restricted, and suppose each block value that `I` patches in is the
code of some node value. Then on every input `x` and hidden layer `ℓ`, the activation of the
network under `I` is `cPost ℓ c` for the configuration `c` of the algorithm's run on `x` under `J`.
-/
theorem post_eq_cPost (argmax : (Y → ℝ) → Y) (I : NetIntervention (M.tauMap hV).blockOf)
    (hJ : (M.tauMap hV).mapIntervention argmax I ∈ algInputRestricted A)
    (hsrc : ∀ η b, I (some η) = some b →
      ∃ v, b ⟨M.slot η, M.nodeAt_eq_some.2 rfl⟩ = hV.code η v)
    (x : X) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hL : ℓ ≤ N.L) :
    N.post (M.tauMap hV).phi (M.tauMap hV).blockOf I x ℓ =
      M.cPost ℓ (x, A.runNodes x ((M.tauMap hV).mapIntervention argmax I)) := by
  set J := (M.tauMap hV).mapIntervention argmax I with hJdef
  set c : Config X Val := (x, A.runNodes x J) with hcdef
  have hc : c ∈ A.reach := ⟨J, hJ, rfl⟩
  -- one layer: if the network's pre-intervention activation follows the construction, so does
  -- the post-intervention one
  have hstep : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ N.L →
      N.pre (M.tauMap hV).phi (M.tauMap hV).blockOf I x ℓ = M.cPre ℓ c →
      N.post (M.tauMap hV).phi (M.tauMap hV).blockOf I x ℓ = M.cPost ℓ c := by
    intro ℓ h1 hL hpre
    -- the same run with the fixes of layers `≥ ℓ` dropped
    set c1 : Config X Val := (x, A.runNodes x (M.restrictBelow ℓ J)) with hc1def
    have hc1 : c1 ∈ A.reach := ⟨_, M.restrictBelow_mem hJ, rfl⟩
    have hagree : M.AgreeUpTo (ℓ - 1) c1 c := M.agreeUpTo_restrictBelow x ℓ J
    have hpre1 : M.cPre ℓ c = M.cPost ℓ c1 := by
      rw [M.cPost_of_not_deviates (M.not_deviates_restrictBelow x ℓ J),
        (M.cPre_cPost_congr h1).1 _ _ hagree]
    -- patching the target latent vector of `c1` gives the target latent vector of `c`
    have hpatch : N.patch (M.tauMap hV).blockOf I ℓ (M.enc hV ℓ c1) = M.enc hV ℓ c := by
      funext i
      cases hb : M.nodeAt ⟨ℓ, i⟩ with
      | none =>
        -- an unused neuron: it holds the code of the run below `ℓ`, the same for `c1` and `c`
        rw [N.patch_of_none (M.tauMap hV).blockOf fun η h ↦ by
          change M.nodeAt ⟨ℓ, i⟩ = some η at h; rw [hb] at h; cases h]
        simp only [enc, hb]
        rw [M.normalize_eq_iff.2 hagree]
      | some η =>
        have hslot := M.nodeAt_eq_some.1 hb
        have hl : M.layer η = ℓ := congrArg Sigma.fst hslot
        cases hI : I (some η) with
        | none =>
          -- a node that `I` leaves alone: its mechanism sees the same values in `c1` and `c`
          rw [N.patch_of_none (M.tauMap hV).blockOf fun η' h ↦ by
            change M.nodeAt ⟨ℓ, i⟩ = some η' at h; rw [hb] at h; cases h; exact hI]
          simp only [enc, hb]
          have hJη : J (some η) = none := by simp [hJdef, mapIntervention, hI]
          have h1η : M.restrictBelow ℓ J (some η) = none := by simp [restrictBelow, hl]
          change hV.code η (A.runNodes x (M.restrictBelow ℓ J) η) = hV.code η (A.runNodes x J η)
          rw [A.runNodes_of_none h1η, A.runNodes_of_none hJη]
          exact congrArg _ (M.mech_congr (c := c1) (c' := c) (hagree.mono (by omega)))
        | some b =>
          -- a node that `I` fixes: the patched value is the code of the value that `J` fixes
          rw [N.patch_of_some (M.tauMap hV).blockOf hb hI]
          simp only [enc, hb]
          obtain ⟨v, hv⟩ := hsrc η b hI
          have hbv : b ⟨⟨ℓ, i⟩, hb⟩ = hV.code η v :=
            (congrArg b (Subtype.ext hslot.symm)).trans hv
          have hJη : J (some η) = some v := by
            simp only [hJdef, mapIntervention, hI, Option.map_some]
            exact congrArg some ((congrArg (Function.invFun (hV.code η)) hv).trans
              (Function.leftInverse_invFun (hV.code η).injective v))
          change b ⟨⟨ℓ, i⟩, hb⟩ = hV.code η (A.runNodes x J η)
          rw [hbv, A.runNodes_of_some hJη]
    -- the activation after layer `ℓ` is `ϕ_ℓ⁻¹ (patch (ϕ_ℓ (activation before layer ℓ)))`
    change (M.phiC hV ℓ).symm (N.patch (M.tauMap hV).blockOf I ℓ
      (M.phiC hV ℓ (N.pre (M.tauMap hV).phi (M.tauMap hV).blockOf I x ℓ))) = _
    rw [hpre, hpre1, M.phiC_spec hV hInj hS h1 hL c1 hc1, hpatch, Equiv.symm_apply_eq,
      M.phiC_spec hV hInj hS h1 hL c hc]
  induction ℓ, h1 using Nat.le_induction with
  | base => exact hstep 1 le_rfl hL rfl
  | succ ℓ h1 ih =>
    refine hstep (ℓ + 1) (by omega) hL ?_
    rw [N.pre_succ _ _ _ _ h1, ih (by omega), M.cPre_succ h1]

include hInj hS in
/-- **Reading the network through `τ` gives the algorithm.** If the network's activations under
`I` follow the construction, then on every input the state read off by `τ` is the algorithm's
state under `J = ω_τ(I)`. This is Equation (6). -/
theorem tau_netRun_of_post {argmax : (Y → ℝ) → Y} {T : X → Y} (hArg : IsArgmax argmax)
    (hT : SolvesTask N argmax T) (hA : A.Computes T) (I : NetIntervention (M.tauMap hV).blockOf)
    (hJ : (M.tauMap hV).mapIntervention argmax I ∈ algInputRestricted A)
    (hpost : ∀ x ℓ, 1 ≤ ℓ → ℓ ≤ N.L →
      N.post (M.tauMap hV).phi (M.tauMap hV).blockOf I x ℓ =
        M.cPost ℓ (x, A.runNodes x ((M.tauMap hV).mapIntervention argmax I)))
    (x : X) :
    (M.tauMap hV).tau argmax ((M.tauMap hV).netRun I x) =
      A.state x ((M.tauMap hV).mapIntervention argmax I) := by
  set J := (M.tauMap hV).mapIntervention argmax I with hJdef
  have hc : ((x, A.runNodes x J) : Config X Val) ∈ A.reach := ⟨J, hJ, rfl⟩
  funext o
  cases o with
  | some η =>
    change Function.invFun (hV.code η)
      (N.latent (M.tauMap hV).phi ((M.tauMap hV).netRun I x) (M.slot η)) = A.runNodes x J η
    rw [M.latent_slot hV hInj hS hc η (hpost x _ (M.one_le_layer η) (M.layer_le η))]
    exact Function.leftInverse_invFun (hV.code η).injective _
  | none =>
    change argmax ((I none).getD (N.head (N.post (M.tauMap hV).phi (M.tauMap hV).blockOf I x N.L)))
      = ((I none).map argmax).getD (A.out x (A.runNodes x J))
    cases hI : I none with
    | some p => rfl -- a fixed output `p` is read as `argmax p` on both sides
    | none =>
      -- the network's output is the strict maximiser at the last layer's activation
      simp only [Option.getD_none, Option.map_none]
      rw [hpost x N.L N.one_le_L le_rfl, ← N.rest_L,
        M.argmax_rest_cPost hArg hS hT hA N.one_le_L le_rfl _ hc]
      change A.state x (M.fixUpTo N.L (A.runNodes x J)) none = _
      rw [A.state_none, M.runNodes_fixUpTo_L]
      rfl

include hInj hS in
/-- **Induction over input-restricted interventions.** For every input-restricted network
intervention `I`, its algorithm image `J = ω_τ(I)` is input-restricted, and the network's
activations under `I` follow the construction. With `tau_netRun_of_post` this gives Equation (6). -/
theorem post_eq_cPost_of_mem {argmax : (Y → ℝ) → Y} {T : X → Y} (hArg : IsArgmax argmax)
    (hT : SolvesTask N argmax T) (hA : A.Computes T) (I : NetIntervention (M.tauMap hV).blockOf)
    (hI : I ∈ (M.tauMap hV).netInputRestricted) :
    (M.tauMap hV).mapIntervention argmax I ∈ algInputRestricted A ∧
      ∀ x ℓ, 1 ≤ ℓ → ℓ ≤ N.L → N.post (M.tauMap hV).phi (M.tauMap hV).blockOf I x ℓ =
        M.cPost ℓ (x, A.runNodes x ((M.tauMap hV).mapIntervention argmax I)) := by
  refine InputRestricted.induct (fun I ↦ (M.tauMap hV).mapIntervention argmax I ∈
      algInputRestricted A ∧ ∀ x ℓ, 1 ≤ ℓ → ℓ ≤ N.L →
        N.post (M.tauMap hV).phi (M.tauMap hV).blockOf I x ℓ =
          M.cPost ℓ (x, A.runNodes x ((M.tauMap hV).mapIntervention argmax I)))
    (fun I ih ↦ ?_) hI
  -- the image of `I` is input-restricted: its values come from runs that follow the construction
  have hJ : (M.tauMap hV).mapIntervention argmax I ∈ algInputRestricted A := by
    refine InputRestricted.of_sources fun o a ha ↦ ?_
    simp only [mapIntervention, Option.map_eq_some_iff] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    obtain ⟨x', I', -, ⟨hJ', hpost'⟩, hrun⟩ := ih o b hb
    refine ⟨x', _, hJ', ?_⟩
    rw [← hrun, ← tau_apply, M.tau_netRun_of_post hV hInj hS hArg hT hA I' hJ' hpost' x']
  -- the block values that `I` patches in are codes of node values
  have hsrc : ∀ η b, I (some η) = some b →
      ∃ v, b ⟨M.slot η, M.nodeAt_eq_some.2 rfl⟩ = hV.code η v := by
    intro η b hb
    obtain ⟨x', I', -, ⟨hJ', hpost'⟩, hrun⟩ := ih (some η) b hb
    refine ⟨A.runNodes x' ((M.tauMap hV).mapIntervention argmax I') η, ?_⟩
    rw [← hrun]
    exact M.latent_slot hV hInj hS ⟨_, hJ', rfl⟩ η
      (hpost' x' _ (M.one_le_layer η) (M.layer_le η))
  exact ⟨hJ, fun x ℓ h1 hL ↦ M.post_eq_cPost hV hInj hS argmax I hJ hsrc x h1 hL⟩

end MatchableOrdering

/-- **Theorem 1** (Section 4) with `FreshRoom` as a hypothesis. Let `X` be countable
(Assumption 1), let the network be injective on inputs (Assumption 2), let the nodes of `A` match
neurons of `N` (Assumption 4), and let the network solve the task `T` that the algorithm computes
(Assumption 5). Let `argmax` return strict maximisers and let node values be bounded
(`ValueBound`). Let there be at most one input, or room for fresh activations (`FreshRoom`). Then
`A` is an input-restricted distributed abstraction of `N` (Definition 7), where network
interventions fix only whole node blocks and possibly the output. This form does not assume
Assumption 3,
continuity or finitely many classes.

The paper's Alternative Definition 1 also allows interventions on any subset of the latent
variables, including the unused block `ψ^ϕ_⊥` and parts of node blocks. This theorem does not
cover them. Theorem 1 in that literal form is open (see `STATUS.md`). -/
theorem theorem1_of_freshRoom [Countable X] {argmax : (Y → ℝ) → Y} {T : X → Y}
    (hArg : IsArgmax argmax) (hInj : InputInjective N) (M : MatchableOrdering A N)
    (hT : SolvesTask N argmax T) (hA : A.Computes T) (hV : ValueBound Val)
    (hS : Subsingleton X ∨ FreshRoom N) : IsInputRestrictedDistributedAbstraction A N argmax := by
  -- the reduction to Equation (6) needs a value at every site; the output gets `argmax 0`
  have : ∀ η, Nonempty (Val η) := fun η ↦ (hV η).1
  have : ∀ o, Nonempty (IntVal Y Val o) := fun o ↦ by
    cases o with
    | none => exact ⟨argmax 0⟩
    | some η => exact (hV η).1
  refine ⟨M.tauMap hV, isInputRestrictedTauAbstraction_of_correspond _ argmax A
    (M.tauMap_tauNode_surjective hV) hArg.surjective fun I hI x ↦ ?_⟩
  obtain ⟨hJ, hpost⟩ := M.post_eq_cPost_of_mem hV hInj hS hArg hT hA I hI
  exact M.tau_netRun_of_post hV hInj hS hArg hT hA I hJ hpost x

/-- **Theorem 1** (Section 4). Let `X` be countable (Assumption 1), let the network be injective on
inputs (Assumption 2) and strictly output-surjective from every hidden layer (Assumption 3), let the
nodes of `A` match neurons of `N` (Assumption 4), and let the network solve the task `T` that the
algorithm computes (Assumption 5). Let `argmax` return strict maximisers, let there be finitely
many classes, let every layer be continuous (used in the paper's proof of Lemma 6), and let node
values be bounded (`ValueBound`). Then `A` is an input-restricted distributed abstraction of `N`
(Definition 7), where network interventions fix only whole node blocks and possibly the output.

The paper's Alternative Definition 1 also allows interventions on any subset of the latent
variables, including the unused block `ψ^ϕ_⊥` and parts of node blocks. This theorem does not
cover them. Theorem 1 in that literal form is open (see `STATUS.md`). -/
theorem theorem1 [Countable X] [Finite Y] {argmax : (Y → ℝ) → Y} {T : X → Y}
    (hArg : IsArgmax argmax) (hInj : InputInjective N) (hSurj : StrictOutputSurjective N)
    (M : MatchableOrdering A N) (hT : SolvesTask N argmax T) (hA : A.Computes T)
    (hCont : LayersContinuous N) (hV : ValueBound Val) :
    IsInputRestrictedDistributedAbstraction A N argmax :=
  theorem1_of_freshRoom hArg hInj M hT hA hV (freshRoom_of_continuous hCont hInj hSurj)

end NonLinearRepresentation
