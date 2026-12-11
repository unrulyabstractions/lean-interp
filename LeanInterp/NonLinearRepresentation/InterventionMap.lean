import LeanInterp.NonLinearRepresentation.Abstraction

/-!
# Computing the intervention map `ω_τ` (Sutter et al., Equation 4)

Equation (4) defines `ω_τ` through sets of states, which is hard to use directly. For a distributed
abstraction map whose node maps `τ_η` and `argmax` are surjective, we compute it: `ω_τ` sends a
network intervention that sets block `η` to `c` to the algorithm intervention that sets node `η` to
`τ_η(c)` (`omegaRel_mapIntervention`). Any other algorithm intervention related to the same network
intervention gives the same runs of the algorithm (`state_eq_of_omegaRel`): the two can differ only
on nodes with a single possible value.

With this computation, Definition 7 reduces to one condition: Equation (6) for
`mapIntervention` on every input-restricted network intervention
(`isInputRestrictedTauAbstraction_of_correspond`). Theorem 1 is proved this way.

## Main declarations

* `DistributedMap.exists_blockVal`: every assignment of values to the blocks is realised by a
  network state, because the blocks are disjoint and `ϕ_ℓ` is a bijection.
* `DistributedMap.tau_surjective`: `τ` is surjective when every `τ_η` and `argmax` are.
* `DistributedMap.mapIntervention`, `DistributedMap.omegaRel_mapIntervention`: `ω_τ` computed.
* `DistributedMap.state_eq_of_omegaRel`: `ω_τ` is unique up to the runs it produces.
* `DistributedMap.isInputRestrictedTauAbstraction_of_correspond`: the reduction of Definition 7.
-/

namespace NonLinearRepresentation

variable {X Y Node : Type} {Val : Node → Type}

namespace DistributedMap

variable {N : Network X Y} (τ : DistributedMap N Val) (argmax : (Y → ℝ) → Y)

/-- The map that reads block `o`: `τ_η` for an inner node and `argmax` for the output node. -/
def tauAt : (o : Option Node) → BVal τ.blockOf o → IntVal Y Val o
  | none => argmax
  | some η => τ.tauNode η

/-- The abstraction map reads every node off its block. -/
theorem tau_apply (s : N.NetState) (o : Option Node) :
    τ.tau argmax s o = τ.tauAt argmax o (τ.blockVal s o) := by
  cases o <;> rfl

/-- **Every assignment of block values is realised.** For any choice of a value on each block,
some network state has exactly these block values. The blocks are disjoint, and each `ϕ_ℓ` is a
bijection, so we choose the latent variables freely and map back. -/
theorem exists_blockVal (b : (o : Option Node) → BVal τ.blockOf o) :
    ∃ s : N.NetState, ∀ o, τ.blockVal s o = b o := by
  -- the latent vector of layer `ℓ`: block values where a node owns the coordinate, `0` elsewhere
  let z : (ℓ : ℕ) → N.Hid ℓ := fun ℓ i ↦
    match h : τ.blockOf ⟨ℓ, i⟩ with
    | none => 0
    | some η => b (some η) ⟨⟨ℓ, i⟩, h⟩
  refine ⟨(fun ℓ ↦ (τ.phi ℓ).symm (z ℓ), b none), fun o ↦ ?_⟩
  cases o with
  | none => rfl
  | some η =>
    funext v
    obtain ⟨⟨ℓ, i⟩, hv⟩ := v
    change τ.phi ℓ ((τ.phi ℓ).symm (z ℓ)) i = _
    rw [Equiv.apply_symm_apply]
    simp only [z]
    split
    · simp_all
    · rename_i η' h'
      obtain rfl : η' = η := by simp_all
      rfl

/-- **`τ` is surjective** when every node map `τ_η` and `argmax` are surjective. -/
theorem tau_surjective (hnode : ∀ η, Function.Surjective (τ.tauNode η))
    (hargmax : Function.Surjective argmax) : Function.Surjective (τ.tau argmax) := by
  intro n
  have hb : ∀ o, ∃ b : BVal τ.blockOf o, τ.tauAt argmax o b = n o := by
    intro o
    cases o with
    | none => exact hargmax (n none)
    | some η => exact hnode η (n (some η))
  choose b hb using hb
  obtain ⟨s, hs⟩ := τ.exists_blockVal b
  exact ⟨s, funext fun o ↦ by rw [tau_apply, hs, hb]⟩

/-- **`ω_τ` computed.** The algorithm intervention that fixes node `o` to `τ_o(c)` whenever the
network intervention fixes block `o` to `c`. -/
def mapIntervention (I : NetIntervention τ.blockOf) : AlgIntervention Y Val :=
  fun o ↦ (I o).map (τ.tauAt argmax o)

/-- **Equation (4) computed.** When every `τ_η` and `argmax` are surjective, `ω_τ` of a network
intervention is `mapIntervention`: the algorithm states that satisfy it are exactly the images of
the network states that satisfy the network intervention. -/
theorem omegaRel_mapIntervention (hnode : ∀ η, Function.Surjective (τ.tauNode η))
    (hargmax : Function.Surjective argmax) (I : NetIntervention τ.blockOf) :
    τ.OmegaRel argmax I (τ.mapIntervention argmax I) := by
  have hsurj : ∀ o, Function.Surjective (τ.tauAt argmax o) := by
    intro o
    cases o with
    | none => exact hargmax
    | some η => exact hnode η
  ext n
  constructor
  · intro hn
    -- choose block values: the intervened value, or a preimage of `n o`
    have hb : ∀ o, ∃ b : BVal τ.blockOf o, (∀ c, I o = some c → b = c) ∧
        τ.tauAt argmax o b = n o := by
      intro o
      cases hIo : I o with
      | none =>
        obtain ⟨b, hb⟩ := hsurj o (n o)
        exact ⟨b, fun c hc ↦ (by cases hc), hb⟩
      | some c =>
        refine ⟨c, fun c' hc' ↦ by cases hc'; rfl, (hn o _ ?_).symm⟩
        simp [mapIntervention, hIo]
    choose b hbI hbn using hb
    obtain ⟨s, hs⟩ := τ.exists_blockVal b
    refine ⟨s, fun o c hc ↦ by rw [hs, hbI o c hc], funext fun o ↦ ?_⟩
    rw [tau_apply, hs, hbn]
  · rintro ⟨s, hs, rfl⟩ o c hc
    simp only [mapIntervention, Option.map_eq_some_iff] at hc
    obtain ⟨b, hb, rfl⟩ := hc
    rw [tau_apply, hs o b hb]

/-- If two algorithm interventions have the same satisfying states, then on every node they agree
or the node has at most one value. -/
theorem eq_or_subsingleton_of_algSat {J J' : AlgIntervention Y Val}
    [hne : ∀ o, Nonempty (IntVal Y Val o)]
    (h : {n | AlgSat (Y := Y) (Val := Val) J n} = {n | AlgSat J' n}) (o : Option Node) :
    J o = J' o ∨ Subsingleton (IntVal Y Val o) := by
  classical
  -- a state that satisfies `K` and takes the value `v` at `o`, if `K` leaves `o` free
  let realise (K : AlgIntervention Y Val) (v : IntVal Y Val o) : AlgState Y Val :=
    Function.update (fun o' ↦ (K o').getD (Classical.arbitrary _)) o v
  have hsat : ∀ K v, K o = Option.none → AlgSat K (realise K v) := by
    intro K v hKo o' c hc
    by_cases ho : o' = o
    · subst ho; rw [hKo] at hc; cases hc
    · simp [realise, Function.update_of_ne ho, hc]
  have hval : ∀ K v, realise K v o = v := fun K v ↦ by simp [realise]
  -- a state that satisfies `K`
  have hsat' : ∀ K : AlgIntervention Y Val, AlgSat K fun o' ↦ (K o').getD (Classical.arbitrary _) :=
    fun K o' c hc ↦ by simp [hc]
  have hmem : ∀ n, AlgSat J n ↔ AlgSat J' n := fun n ↦ Set.ext_iff.1 h n
  cases hJ : J o with
  | none =>
    cases hJ' : J' o with
    | none => exact Or.inl rfl
    | some c' =>
      refine Or.inr ⟨fun v w ↦ ?_⟩
      have hv := (hmem _).1 (hsat J v hJ) o c' hJ'
      have hw := (hmem _).1 (hsat J w hJ) o c' hJ'
      rw [hval] at hv hw
      rw [hv, hw]
  | some c =>
    cases hJ' : J' o with
    | none =>
      refine Or.inr ⟨fun v w ↦ ?_⟩
      have hv := (hmem _).2 (hsat J' v hJ') o c hJ
      have hw := (hmem _).2 (hsat J' w hJ') o c hJ
      rw [hval] at hv hw
      rw [hv, hw]
    | some c' =>
      left
      have h1 := (hmem _).2 (hsat' J') o c hJ
      simp only [hJ', Option.getD_some] at h1
      rw [h1]

/-- Two interventions that agree on every node with at least two values give the same run. -/
theorem state_eq_of_eq_or_subsingleton (A : Algorithm X Y Node Val) {J J' : AlgIntervention Y Val}
    (h : ∀ o, J o = J' o ∨ Subsingleton (IntVal Y Val o)) (x : X) : A.state x J = A.state x J' := by
  have hnodes : A.runNodes x J = A.runNodes x J' := by
    funext η
    induction η using A.wf.induction with
    | _ η ih =>
      rcases h (some η) with hη | hη
      · have hmech : (fun η' (_ : A.prec η' η) ↦ A.runNodes x J η') =
            fun η' _ ↦ A.runNodes x J' η' := by
          funext η' hη'
          exact ih η' hη'
        rw [A.runNodes_eq, hη, hmech, ← A.runNodes_eq]
      · exact hη.elim _ _
  funext o
  cases o with
  | some η => exact congrFun hnodes η
  | none =>
    rcases h none with hn | hn
    · simp only [Algorithm.state_none, hn, hnodes]
    · exact hn.elim _ _

/-- **`ω_τ` is unique up to the runs it produces.** Two algorithm interventions related by `ω_τ` to
the same network intervention give the same run of the algorithm on every input. -/
theorem state_eq_of_omegaRel (A : Algorithm X Y Node Val) [∀ o, Nonempty (IntVal Y Val o)]
    {I : NetIntervention τ.blockOf} {J J' : AlgIntervention Y Val} (hJ : τ.OmegaRel argmax I J)
    (hJ' : τ.OmegaRel argmax I J') (x : X) : A.state x J = A.state x J' :=
  state_eq_of_eq_or_subsingleton A (eq_or_subsingleton_of_algSat (hJ.trans hJ'.symm)) x

/-- **Reduction of Definition 7.** Suppose every `τ_η` and `argmax` are surjective, every node has
a value, and Equation (6) holds for `mapIntervention` on every input-restricted network
intervention. Then `A` is an input-restricted `τ`-abstraction of `N`. -/
theorem isInputRestrictedTauAbstraction_of_correspond (A : Algorithm X Y Node Val)
    [∀ o, Nonempty (IntVal Y Val o)] (hnode : ∀ η, Function.Surjective (τ.tauNode η))
    (hargmax : Function.Surjective argmax)
    (hcorr : ∀ I ∈ τ.netInputRestricted, ∀ x,
      τ.tau argmax (τ.netRun I x) = A.state x (τ.mapIntervention argmax I)) :
    IsInputRestrictedTauAbstraction A τ argmax := by
  -- the image of an input-restricted network intervention is input-restricted
  have hmaps : ∀ I ∈ τ.netInputRestricted,
      τ.mapIntervention argmax I ∈ algInputRestricted A := by
    intro I hI
    refine InputRestricted.induct (fun I ↦ I ∈ τ.netInputRestricted →
      τ.mapIntervention argmax I ∈ algInputRestricted A) (fun I ih hI ↦ ?_) hI hI
    refine InputRestricted.of_sources fun o c hc ↦ ?_
    simp only [mapIntervention, Option.map_eq_some_iff] at hc
    obtain ⟨b, hb, rfl⟩ := hc
    obtain ⟨x', I', hI', hI'map, hrun⟩ := ih o b hb
    refine ⟨x', _, hI'map hI', ?_⟩
    rw [← hrun, ← tau_apply, hcorr I' hI' x']
  refine ⟨τ.tau_surjective argmax hnode hargmax,
    fun I hI ↦ ⟨_, hmaps I hI, τ.omegaRel_mapIntervention argmax hnode hargmax I⟩,
    fun J hJ ↦ ?_, fun x I hI J hJ ↦ ?_⟩
  · -- every input-restricted algorithm intervention is hit, by induction on its sources
    refine InputRestricted.induct (fun J ↦ ∃ I ∈ τ.netInputRestricted, τ.OmegaRel argmax I J)
      (fun J ih ↦ ?_) hJ
    have hpick : ∀ o, ∃ b : Option (BVal τ.blockOf o),
        (∀ c, b = some c → ∃ x' I', I' ∈ τ.netInputRestricted ∧
          τ.blockVal (τ.netRun I' x') o = c) ∧ b.map (τ.tauAt argmax o) = J o := by
      intro o
      cases hJo : J o with
      | none => exact ⟨Option.none, fun c hc ↦ (by cases hc), rfl⟩
      | some c =>
        obtain ⟨x', J', -, ⟨I', hI', hrel⟩, hstate⟩ := ih o c hJo
        refine ⟨some (τ.blockVal (τ.netRun I' x') o), fun c' hc' ↦ ⟨x', I', hI', ?_⟩, ?_⟩
        · cases hc'; rfl
        · rw [Option.map_some, ← tau_apply, hcorr I' hI' x', ← hstate,
            state_eq_of_omegaRel τ argmax A (τ.omegaRel_mapIntervention argmax hnode hargmax I')
              hrel x']
    choose b hbsrc hbmap using hpick
    refine ⟨b, InputRestricted.of_sources fun o c hc ↦ hbsrc o c hc, ?_⟩
    have : τ.mapIntervention argmax b = J := funext hbmap
    rw [← this]
    exact τ.omegaRel_mapIntervention argmax hnode hargmax b
  · rw [hcorr I hI x]
    exact state_eq_of_omegaRel τ argmax A (τ.omegaRel_mapIntervention argmax hnode hargmax I) hJ x

end DistributedMap

end NonLinearRepresentation
