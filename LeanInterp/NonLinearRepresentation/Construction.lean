import LeanInterp.NonLinearRepresentation.Assumptions

/-!
# The construction behind Theorem 1 (Sutter et al., Appendix F)

Theorem 1 builds an alignment map `ϕ` under which the network behaves like the algorithm. This file
defines the pieces. We follow the paper's plan, with one change of bookkeeping: we describe the
hidden activations by the **configurations** of the algorithm that they stand for.

A configuration `c = (x, s)` is an input `x` and a value `s η` for every inner node. The
configurations that matter are the **reachable** ones: those produced by the algorithm on some input
under some input-restricted intervention (`reach`). There are countably many (Lemma 3).

The construction proceeds layer by layer.
* **Codes.** Each node value and each configuration gets an injective real code (`code`,
  `ctxEmb`). This needs node values of at most continuum cardinality.
* **Target latents.** `enc ℓ c` is the latent vector that layer `ℓ` should show for configuration
  `c`. The neuron of a node `η` in layer `ℓ` holds the code of `η`'s value. Every unused neuron
  holds the code of the configuration below layer `ℓ`. Overwriting the neuron of `η` with the code
  of a new value gives the latent vector of the intervened configuration. This is why interventions
  act on the network as they act on the algorithm.
* **Activations.** `cPre ℓ c` and `cPost ℓ c` are the activations of layer `ℓ` before and after the
  intervention. When `c` takes the values the mechanisms give at layer `ℓ`, nothing changes. When
  `c` **deviates** at layer `ℓ` (an intervention changed a node there), we pick a fresh activation
  (`fresh`) that the rest of the network classifies as the algorithm's output for `c`, and that no
  other configuration uses. The paper picks these in Definition 9.
* **Alignment map.** `phiC ℓ` is a bijection of layer `ℓ` that sends `cPost ℓ c` to `enc ℓ c`.

The proofs that these choices work are in `Invariants.lean` and `Theorem1.lean`.

## Main declarations

* `Algorithm.reach`, `MatchableOrdering.AgreeUpTo`, `MatchableOrdering.Deviates`,
  `MatchableOrdering.target`: configurations and what they predict.
* `MatchableOrdering.cPre`, `MatchableOrdering.cPost`, `MatchableOrdering.fresh`: activations.
* `MatchableOrdering.code`, `MatchableOrdering.ctxEmb`, `MatchableOrdering.enc`: codes and latents.
* `MatchableOrdering.phiC`, `MatchableOrdering.tauMap`: the distributed abstraction map.
-/

namespace NonLinearRepresentation

open Cardinal

variable {X Y Node : Type} {Val : Node → Type} {A : Algorithm X Y Node Val} {N : Network X Y}

/-- A **configuration** of the algorithm: an input and a value for every inner node. -/
abbrev Config (X : Type) (Val : Node → Type) := X × ((η : Node) → Val η)

/-- The **reachable configurations**: the input and node values of a run of the algorithm under an
input-restricted intervention. -/
def Algorithm.reach (A : Algorithm X Y Node Val) : Set (Config X Val) :=
  {c | ∃ J ∈ DistributedMap.algInputRestricted A, c.2 = A.runNodes c.1 J}

/-- **There are countably many reachable configurations** (Lemmas 4 and 5, through Lemma 3):
countably many inputs and, with finitely many nodes, countably many input-restricted
interventions. -/
theorem Algorithm.reach_countable (A : Algorithm X Y Node Val) [Countable X] [Finite Node] :
    A.reach.Countable := by
  have hIR := (InputRestricted.countable A.state).to_subtype
  refine (Set.countable_range fun p : X × {J | InputRestricted A.state J} ↦
    ((p.1, A.runNodes p.1 p.2.val) : Config X Val)).mono ?_
  rintro ⟨x, s⟩ ⟨J, hJ, hs⟩
  exact ⟨(x, ⟨J, hJ⟩), by simp only at hs; rw [hs]⟩

/-- An injective real **code** for the values of node `η`. It exists because `Val η` has at most
continuum many elements. -/
noncomputable def ValueBound.code {Val : Node → Type} (hV : ValueBound Val) (η : Node) :
    Val η ↪ ℝ :=
  Classical.choice ((Cardinal.le_def _ _).1 (by rw [mk_real]; exact (hV η).2))

namespace MatchableOrdering

variable (M : MatchableOrdering A N)

/-! ## Layers and configurations -/

/-- The hidden layer of the neuron assigned to node `η`. -/
def layer (η : Node) : ℕ := (M.slot η).1

/-- Every node sits in a hidden layer `1, …, L`. -/
theorem one_le_layer (η : Node) : 1 ≤ M.layer η := (M.slot_layer η).1

/-- Every node sits in a hidden layer `1, …, L`. -/
theorem layer_le (η : Node) : M.layer η ≤ N.L := (M.slot_layer η).2

include M in
/-- Assumption 4 forces finitely many inner nodes: they occupy distinct neurons of finitely many
finite layers. -/
theorem finite_node : Finite Node := by
  refine Finite.of_injective (fun η ↦ (⟨⟨M.layer η, Nat.lt_succ_of_le (M.layer_le η)⟩,
    (M.slot η).2⟩ : Σ ℓ : Fin (N.L + 1), Fin (N.width ℓ))) fun η η' h ↦ M.slot_injective ?_
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  exact Sigma.ext (congrArg Fin.val h1) h2

/-- Two configurations **agree up to layer `ℓ`**: same input, and the same value on every node of
layers `1, …, ℓ`. -/
def AgreeUpTo (ℓ : ℕ) (c c' : Config X Val) : Prop :=
  c.1 = c'.1 ∧ ∀ η, M.layer η ≤ ℓ → c.2 η = c'.2 η

variable {M} in
/-- Agreement up to a layer implies agreement up to every earlier layer. -/
theorem AgreeUpTo.mono {ℓ ℓ' : ℕ} {c c' : Config X Val} (h : M.AgreeUpTo ℓ c c') (hℓ : ℓ' ≤ ℓ) :
    M.AgreeUpTo ℓ' c c' :=
  ⟨h.1, fun η hη ↦ h.2 η (hη.trans hℓ)⟩

variable {M} in
/-- Agreement up to a layer is symmetric. -/
theorem AgreeUpTo.symm {ℓ : ℕ} {c c' : Config X Val} (h : M.AgreeUpTo ℓ c c') :
    M.AgreeUpTo ℓ c' c :=
  ⟨h.1.symm, fun η hη ↦ (h.2 η hη).symm⟩

/-- Mechanisms read only earlier nodes, which sit in earlier layers: two configurations that agree
below the layer of `η` give the same mechanism value at `η`. -/
theorem mech_congr {η : Node} {c c' : Config X Val} (h : M.AgreeUpTo (M.layer η - 1) c c') :
    A.mech η c.1 (fun η' _ ↦ c.2 η') = A.mech η c'.1 (fun η' _ ↦ c'.2 η') := by
  have hfun : (fun η' (_ : A.prec η' η) ↦ c.2 η') = fun η' _ ↦ c'.2 η' := by
    funext η' hη'
    exact h.2 η' (by have := M.respects η' η hη'; simp only [layer] at *; omega)
  rw [h.1, hfun]

/-- A configuration **deviates at layer `ℓ`** when some node of layer `ℓ` does not hold the value
its mechanism gives. This happens exactly when an intervention changed that node. -/
def Deviates (ℓ : ℕ) (c : Config X Val) : Prop :=
  ∃ η, M.layer η = ℓ ∧ c.2 η ≠ A.mech η c.1 fun η' _ ↦ c.2 η'

/-- Whether a configuration deviates at layer `ℓ` depends only on its values up to layer `ℓ`. -/
theorem deviates_congr {ℓ : ℕ} {c c' : Config X Val} (h : M.AgreeUpTo ℓ c c') :
    M.Deviates ℓ c ↔ M.Deviates ℓ c' := by
  have key : ∀ η, M.layer η = ℓ → (c.2 η = A.mech η c.1 (fun η' _ ↦ c.2 η') ↔
      c'.2 η = A.mech η c'.1 (fun η' _ ↦ c'.2 η')) := by
    intro η hη
    rw [h.2 η hη.le, M.mech_congr (h.mono (by omega))]
  simp only [Deviates]
  exact exists_congr fun η ↦ and_congr_right fun hη ↦ not_congr (key η hη)

/-- The intervention that fixes every node of layers `1, …, ℓ` to its value in `s`. -/
def fixUpTo (ℓ : ℕ) (s : (η : Node) → Val η) : AlgIntervention Y Val
  | none => none
  | some η => if M.layer η ≤ ℓ then some (s η) else none

/-- The **target class** of a configuration at layer `ℓ`: the output of the algorithm when the
nodes of layers `1, …, ℓ` keep the values of the configuration and later nodes run freely. -/
noncomputable def target (ℓ : ℕ) (c : Config X Val) : Y := A.output c.1 (M.fixUpTo ℓ c.2)

/-- The target class depends only on the values up to layer `ℓ`. -/
theorem target_congr {ℓ : ℕ} {c c' : Config X Val} (h : M.AgreeUpTo ℓ c c') :
    M.target ℓ c = M.target ℓ c' := by
  have hfix : M.fixUpTo (Y := Y) ℓ c.2 = M.fixUpTo ℓ c'.2 := by
    funext o
    cases o with
    | none => rfl
    | some η =>
      simp only [fixUpTo]
      split_ifs with hη
      · rw [h.2 η hη]
      · rfl
  rw [target, target, hfix, h.1]

/-! ## Normal forms -/

variable [∀ η, Nonempty (Val η)]

/-- The **normal form** of a configuration at layer `ℓ`: keep the input and the values up to layer
`ℓ`, and replace later values by fixed defaults. Two configurations have the same normal form
exactly when they agree up to layer `ℓ`. -/
noncomputable def normalize (ℓ : ℕ) (c : Config X Val) : Config X Val :=
  open Classical in (c.1, fun η ↦ if M.layer η ≤ ℓ then c.2 η else Classical.arbitrary _)

/-- A configuration agrees with its normal form up to layer `ℓ`. -/
theorem agreeUpTo_normalize (ℓ : ℕ) (c : Config X Val) : M.AgreeUpTo ℓ (M.normalize ℓ c) c :=
  ⟨rfl, fun η hη ↦ by simp [normalize, hη]⟩

/-- Two configurations have the same normal form at layer `ℓ` exactly when they agree up to `ℓ`. -/
theorem normalize_eq_iff {ℓ : ℕ} {c c' : Config X Val} :
    M.normalize ℓ c = M.normalize ℓ c' ↔ M.AgreeUpTo ℓ c c' := by
  constructor
  · intro h
    have h1 := M.agreeUpTo_normalize ℓ c
    have h2 := M.agreeUpTo_normalize ℓ c'
    rw [h] at h1
    exact ⟨h1.1.symm.trans h2.1, fun η hη ↦ (h1.2 η hη).symm.trans (h2.2 η hη)⟩
  · intro h
    refine Prod.ext h.1 (funext fun η ↦ ?_)
    by_cases hη : M.layer η ≤ ℓ
    · simp [normalize, hη, h.2 η hη]
    · simp [normalize, hη]

/-! ## Activations -/

/-- The configurations that deviate at layer `ℓ`, in normal form. These need fresh activations. -/
noncomputable def devSet (ℓ : ℕ) : Set (Config X Val) :=
  M.normalize ℓ '' {c | c ∈ A.reach ∧ M.Deviates ℓ c}

/-- What a choice `F` of fresh activations at layer `ℓ` must satisfy, given the pre-intervention
activations `p` (Definition 9 of the paper). Each deviating configuration gets an activation that
the rest of the network classifies as its target. Its image in the last hidden layer differs from
the image of every pre-intervention activation and from the image of every other deviating
configuration's activation. Comparing images in the last hidden layer keeps later layers from
merging two configurations. -/
def FreshSpec (ℓ : ℕ) (p : Config X Val → N.Hid ℓ) (F : Config X Val → N.Hid ℓ) : Prop :=
  (∀ d ∈ M.devSet ℓ, F d ∈ N.strictSet ℓ (M.target ℓ d) ∧
      N.fwd ℓ (F d) ∉ N.fwd ℓ '' (p '' A.reach)) ∧
    Set.InjOn (N.fwd ℓ ∘ F) (M.devSet ℓ)

/-- A choice of fresh activations, when one exists (`fresh_spec`). -/
noncomputable def fresh (ℓ : ℕ) (p : Config X Val → N.Hid ℓ) : Config X Val → N.Hid ℓ :=
  Classical.epsilon (M.FreshSpec ℓ p)

/-- The post-intervention activation, given the pre-intervention activations `p`: keep `p c` when
`c` does not deviate at layer `ℓ`, and use the fresh activation of its normal form otherwise. -/
noncomputable def postOf (ℓ : ℕ) (p : Config X Val → N.Hid ℓ) (c : Config X Val) : N.Hid ℓ :=
  open Classical in if M.Deviates ℓ c then M.fresh ℓ p (M.normalize ℓ c) else p c

/-- The **pre-intervention activations** of layer `ℓ` for configuration `c`: the embedding of the
input at layer `1`, and the layer map applied to the previous post-intervention activation later. -/
noncomputable def cPre : (ℓ : ℕ) → Config X Val → N.Hid ℓ
  | 0 => fun _ ↦ 0
  | 1 => fun c ↦ N.embed c.1
  | ℓ + 2 => fun c ↦ N.step (ℓ + 1) (M.postOf (ℓ + 1) (cPre (ℓ + 1)) c)

/-- The **post-intervention activations** of layer `ℓ` for configuration `c`. -/
noncomputable def cPost (ℓ : ℕ) : Config X Val → N.Hid ℓ := M.postOf ℓ (M.cPre ℓ)

/-- The first layer holds the embedding of the input. -/
theorem cPre_one (c : Config X Val) : M.cPre 1 c = N.embed c.1 := rfl

/-- Each later layer applies the layer map to the previous post-intervention activation. -/
theorem cPre_succ {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (c : Config X Val) :
    M.cPre (ℓ + 1) c = N.step ℓ (M.cPost ℓ c) := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  rfl

/-- Without a deviation at layer `ℓ`, the post-intervention activation is the pre-intervention
one. -/
theorem cPost_of_not_deviates {ℓ : ℕ} {c : Config X Val} (h : ¬ M.Deviates ℓ c) :
    M.cPost ℓ c = M.cPre ℓ c := by
  simp [cPost, postOf, h]

/-- With a deviation at layer `ℓ`, the post-intervention activation is the fresh one. -/
theorem cPost_of_deviates {ℓ : ℕ} {c : Config X Val} (h : M.Deviates ℓ c) :
    M.cPost ℓ c = M.fresh ℓ (M.cPre ℓ) (M.normalize ℓ c) := by
  simp [cPost, postOf, h]

/-- The activations of a layer depend only on the configuration up to that layer: `cPre ℓ` reads
the values below `ℓ`, and `cPost ℓ` the values up to `ℓ`. -/
theorem cPre_cPost_congr {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (∀ c c', M.AgreeUpTo (ℓ - 1) c c' → M.cPre ℓ c = M.cPre ℓ c') ∧
      (∀ c c', M.AgreeUpTo ℓ c c' → M.cPost ℓ c = M.cPost ℓ c') := by
  -- the post-intervention part follows from the pre-intervention part at the same layer
  have post_of_pre : ∀ ℓ, (∀ c c', M.AgreeUpTo (ℓ - 1) c c' → M.cPre ℓ c = M.cPre ℓ c') →
      ∀ c c', M.AgreeUpTo ℓ c c' → M.cPost ℓ c = M.cPost ℓ c' := by
    intro ℓ hpre c c' h
    by_cases hd : M.Deviates ℓ c
    · rw [M.cPost_of_deviates hd, M.cPost_of_deviates ((M.deviates_congr h).1 hd),
        M.normalize_eq_iff.2 h]
    · rw [M.cPost_of_not_deviates hd,
        M.cPost_of_not_deviates (fun hd' ↦ hd ((M.deviates_congr h).2 hd')),
        hpre c c' (h.mono (by omega))]
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    have hpre : ∀ c c', M.AgreeUpTo (1 - 1) c c' → M.cPre 1 c = M.cPre 1 c' :=
      fun c c' h ↦ by rw [cPre_one, cPre_one, h.1]
    exact ⟨hpre, post_of_pre 1 hpre⟩
  | succ ℓ hℓ ih =>
    have hpre : ∀ c c', M.AgreeUpTo (ℓ + 1 - 1) c c' → M.cPre (ℓ + 1) c = M.cPre (ℓ + 1) c' :=
      fun c c' h ↦ by rw [M.cPre_succ hℓ, M.cPre_succ hℓ, ih.2 c c' (by simpa using h)]
    exact ⟨hpre, post_of_pre (ℓ + 1) hpre⟩

/-! ## Codes and latent vectors -/

/-- The node, if any, whose neuron is the latent variable `v`. This is the partition of the
construction: `η` owns exactly its own neuron, and every other latent variable is unused. -/
noncomputable def nodeAt (v : N.Latent) : Option Node :=
  open Classical in if h : ∃ η, M.slot η = v then some h.choose else none

omit [∀ η, Nonempty (Val η)] in
/-- A latent variable belongs to node `η` exactly when it is `η`'s neuron. -/
theorem nodeAt_eq_some {v : N.Latent} {η : Node} : M.nodeAt v = some η ↔ M.slot η = v := by
  unfold nodeAt
  split
  · rename_i h
    constructor
    · intro h'
      cases h'
      exact h.choose_spec
    · intro h'
      exact congrArg some (M.slot_injective (h.choose_spec.trans h'.symm))
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun h' ↦ h ⟨η, h'⟩

omit [∀ η, Nonempty (Val η)] in
/-- A latent variable that is no node's neuron belongs to the unused block. -/
theorem nodeAt_eq_none {v : N.Latent} : M.nodeAt v = none ↔ ∀ η, M.slot η ≠ v := by
  constructor
  · intro h η hη
    rw [(M.nodeAt_eq_some).2 hη] at h
    cases h
  · intro h
    cases hv : M.nodeAt v with
    | none => rfl
    | some η => exact absurd ((M.nodeAt_eq_some).1 hv) (h η)

omit [∀ η, Nonempty (Val η)] in
/-- The neurons of the nodes form a partition of the latent variables: one neuron per node, all in
hidden layers, the rest unused. -/
theorem isPartition_nodeAt : IsPartition N M.nodeAt where
  inner_layers v η h := by
    rw [M.nodeAt_eq_some] at h
    subst h
    exact M.slot_layer η
  nonempty η := ⟨M.slot η, M.nodeAt_eq_some.2 rfl⟩

variable (hV : ValueBound Val)

/-- An injective real code for the configurations. It exists because there are countably many
inputs and finitely many nodes, each with at most continuum many values. -/
noncomputable def ctxEmb [Countable X] : Config X Val ↪ ℝ := by
  have := M.finite_node
  -- first code a configuration as a finite real vector
  let xcode := Classical.choose (exists_injective_nat X)
  have hxcode : Function.Injective xcode := Classical.choose_spec (exists_injective_nat X)
  let toVec : Config X Val → (Option Node → ℝ) := fun c o ↦
    match o with
    | none => (xcode c.1 : ℝ)
    | some η => hV.code η (c.2 η)
  have hvec : Function.Injective toVec := by
    intro c c' h
    refine Prod.ext (hxcode (Nat.cast_injective (congrFun h none))) (funext fun η ↦ ?_)
    exact (hV.code η).injective (congrFun h (some η))
  -- then code the finite real vectors as reals
  have hcard : #(Option Node → ℝ) ≤ #ℝ := by
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_real]
    calc 𝔠 ^ #(Option Node) ≤ 𝔠 ^ ℵ₀ :=
          Cardinal.power_le_power_left continuum_ne_zero Cardinal.mk_le_aleph0
      _ = 𝔠 := Cardinal.continuum_power_aleph0
  exact (⟨toVec, hvec⟩ : Config X Val ↪ (Option Node → ℝ)).trans
    (Classical.choice ((Cardinal.le_def _ _).1 hcard))

/-- The **target latent vector** of layer `ℓ` for configuration `c`. The neuron of each node `η`
holds the code of `η`'s value, and every unused neuron holds the code of `c` below layer `ℓ`. -/
noncomputable def enc [Countable X] (ℓ : ℕ) (c : Config X Val) : N.Hid ℓ := fun i ↦
  match M.nodeAt ⟨ℓ, i⟩ with
  | some η => hV.code η (c.2 η)
  | none => M.ctxEmb hV (M.normalize (ℓ - 1) c)

/-- At the neuron of node `η`, the target latent vector holds the code of `η`'s value. -/
theorem enc_slot [Countable X] (η : Node) (c : Config X Val) :
    M.enc hV (M.layer η) c (M.slot η).2 = hV.code η (c.2 η) := by
  have h : M.nodeAt ⟨M.layer η, (M.slot η).2⟩ = some η := M.nodeAt_eq_some.2 rfl
  simp only [enc, h]

/-- **Target latent vectors separate configurations.** For a hidden layer `ℓ`, two configurations
have the same target latent vector exactly when they agree up to layer `ℓ`. The unused neuron of
Assumption 4 carries the configuration below `ℓ`, and the node neurons carry layer `ℓ`. -/
theorem enc_eq_iff [Countable X] {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hL : ℓ ≤ N.L) {c c' : Config X Val} :
    M.enc hV ℓ c = M.enc hV ℓ c' ↔ M.AgreeUpTo ℓ c c' := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := M.unused ℓ h1 hL
    have hnone : M.nodeAt ⟨ℓ, i⟩ = none := M.nodeAt_eq_none.2 hi
    have hctx := congrFun h i
    simp only [enc, hnone] at hctx
    have hlow := M.normalize_eq_iff.1 ((M.ctxEmb hV).injective hctx)
    refine ⟨hlow.1, fun η hη ↦ ?_⟩
    rcases Nat.lt_or_ge (M.layer η) ℓ with hlt | hge
    · exact hlow.2 η (by omega)
    · obtain rfl : M.layer η = ℓ := le_antisymm hη hge
      have := congrFun h (M.slot η).2
      rw [M.enc_slot, M.enc_slot] at this
      exact (hV.code η).injective this
  · intro h
    funext i
    simp only [enc]
    split
    · rename_i η hη
      have hslot := M.nodeAt_eq_some.1 hη
      have hl : M.layer η = ℓ := by rw [layer, hslot]
      rw [h.2 η hl.le]
    · rw [M.normalize_eq_iff.2 (h.mono (by omega))]

/-! ## The distributed abstraction map -/

/-- The **alignment map** of layer `ℓ`: a bijection that sends the post-intervention activation of
every reachable configuration to its target latent vector, when one exists (`phiC_spec`). -/
noncomputable def phiC [Countable X] (ℓ : ℕ) : N.Hid ℓ ≃ N.Hid ℓ :=
  Classical.epsilon fun g : N.Hid ℓ ≃ N.Hid ℓ ↦ ∀ c ∈ A.reach, g (M.cPost ℓ c) = M.enc hV ℓ c

/-- The **distributed abstraction map** of Theorem 1: the alignment map `phiC`, one neuron per node,
and node maps that decode the code held in the node's neuron. -/
noncomputable def tauMap [Countable X] : DistributedMap N Val where
  phi := M.phiC hV
  blockOf := M.nodeAt
  isPartition := M.isPartition_nodeAt
  tauNode η b := Function.invFun (hV.code η) (b ⟨M.slot η, M.nodeAt_eq_some.2 rfl⟩)

/-- Every node map of the construction is surjective: it inverts an injective code. -/
theorem tauMap_tauNode_surjective [Countable X] (η : Node) :
    Function.Surjective ((M.tauMap hV).tauNode η) := by
  intro v
  obtain ⟨r, hr⟩ := Function.invFun_surjective (hV.code η).injective v
  exact ⟨fun _ ↦ r, hr⟩

end MatchableOrdering

end NonLinearRepresentation
