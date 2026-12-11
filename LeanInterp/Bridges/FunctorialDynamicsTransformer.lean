import LeanInterp.Common.LanguageModel
import LeanInterp.FunctorialDynamics.TypeNbhd

/-!
# Bridge: a transformer is a non-autonomous dynamical system whose time is the layer index

`Common.LanguageModel` defines `ResidualLM`, a residual-stream language model. Its forward pass
adds the write of layer `0`, then of layer `1`, and so on. Wang's framework
(arXiv 2607.17455, Example 2.7) reads this as a **non-autonomous system**: a functor
`(ℕ, ≤) ⥤ Type` with state space `ℕ → H` (one vector per position) at every time `l`, and one
transition `s ↦ s + write` for each layer. The shape is the layer index. It is not autonomous,
because layer `l` and layer `l + 1` apply different maps.

* `layerStep`: layer `l` as a map on streams.
* `transformerSystem`: the functor on `(ℕ, ≤)`.
* `transformerSystem_map_zero`: the transition from time `0` to time `l` is `ResidualLM.stage`.
* `logits_eq_readout`: the logits of a prompt are the readout of the evolved input stream.
* `transformerSystem_map_of_depth_le`: past the depth the system is constant. Every layer after
  `depth` is the identity, so the system is eventually autonomous with the identity step.
* `trajectory`, `transformerSystem_absorbed`: every input stream has an invariant state, its
  trajectory, and it absorbs the input.
* `positionSystem`, `restrictPosition`: causal masking as a morphism of dynamical systems.
  Forgetting every position after `i` is a natural transformation to the system of streams
  modulo agreement up to `i`. That the target is again a functor is `layerStep_congr`.
* `stage_congr_of_restrict`: `ResidualLM.stage_congr` follows from naturality.

What the bridge does not prove: any statement about attention or normalization, because
`ResidualLM` leaves the layer computation abstract.
-/

namespace LeanInterp.Bridges.FunctorialDynamicsTransformer

open CategoryTheory LeanInterp FunctorialDynamics TypeSubobject

universe u

variable {A : Type*} [Fintype A] {H : Type u} [AddCommMonoid H] (m : ResidualLM A H)

/-- **One layer as a map on streams.** Layer `l` adds its write at every position. Layers at or
past `depth` write nothing. -/
def layerStep (l : ℕ) (s : ℕ → H) : ℕ → H := fun i =>
  s i + if h : l < m.depth then m.layer ⟨l, h⟩ (ResidualLM.streamPrefix s i) else 0

/-- Running layer `l` on the stream after `l` layers gives the stream after `l + 1` layers. -/
theorem layerStep_stage (s : ℕ → H) (l : ℕ) :
    layerStep m l (m.stage s l) = m.stage s (l + 1) := rfl

/-- **The transformer as a non-autonomous system.** The state at time `l` is the residual stream
after `l` layers, and the step from `l` to `l + 1` is layer `l`. -/
def transformerSystem : ℕ ⥤ Type u :=
  nonAutonomous (fun _ => ℕ → H) (fun l => TypeCat.ofHom (layerStep m l))

/-- **The transition from time `0` is the residual stream.** Running the system from the input
stream `s` to time `l` gives `ResidualLM.stage`. -/
theorem transformerSystem_map_zero (s : ℕ → H) (l : ℕ) :
    (transformerSystem m).map (homOfLE (Nat.zero_le l)) s = m.stage s l := by
  induction l with
  | zero => exact ConcreteCategory.congr_hom ((transformerSystem m).map_id 0) s
  | succ l ih =>
    have hc : (transformerSystem m).map (homOfLE (Nat.zero_le (l + 1))) =
        (transformerSystem m).map (homOfLE (Nat.zero_le l)) ≫
          (transformerSystem m).map (homOfLE (Nat.le_add_right l 1)) := by
      rw [← Functor.map_comp]
      rfl
    have hs : (transformerSystem m).map (homOfLE (Nat.le_add_right l 1)) =
        TypeCat.ofHom (layerStep m l) := nonAutonomous_map_succ _ _ l
    rw [hc, hs]
    exact congrArg (layerStep m l) ih

/-- **The readout of a prompt**: the unembedding of the stream at the last prompt position. -/
def readout (prompt : List A) (s : ℕ → H) : Option A → ℝ :=
  m.unembed (s (ResidualLM.lastPosition prompt))

/-- **The logits are the readout of the evolved input stream.** Running the system from time `0`
to time `depth` on the input stream of a prompt and reading out the last position gives
`ResidualLM.logits`. -/
theorem logits_eq_readout (prompt : List A) :
    m.logits prompt = readout m prompt
      ((transformerSystem m).map (homOfLE (Nat.zero_le m.depth)) (m.inputStream prompt)) := by
  rw [transformerSystem_map_zero]
  rfl

/-- Layers at or past the depth do nothing. -/
theorem layerStep_of_depth_le {l : ℕ} (h : m.depth ≤ l) (s : ℕ → H) : layerStep m l s = s := by
  funext i
  simp [layerStep, not_lt.2 h]

/-- **Past the depth the system is constant.** From time `depth` on, every transition is the
identity. The transformer is an autonomous system with the identity step after its last layer. -/
theorem transformerSystem_map_depth_add (k : ℕ) (x : ℕ → H) :
    (transformerSystem m).map (homOfLE (Nat.le_add_right m.depth k)) x = x := by
  induction k with
  | zero => exact ConcreteCategory.congr_hom ((transformerSystem m).map_id m.depth) x
  | succ k ih =>
    have h : (transformerSystem m).map (homOfLE (Nat.le_add_right m.depth (k + 1))) =
        (transformerSystem m).map (homOfLE (Nat.le_add_right m.depth k)) ≫
          TypeCat.ofHom (layerStep m (m.depth + k)) :=
      nonAutonomous_map_add (fun _ => ℕ → H) (fun l => TypeCat.ofHom (layerStep m l)) m.depth k
    rw [h]
    exact (layerStep_of_depth_le m (Nat.le_add_right _ _) _).trans ih

/-- **The residual stream stops changing after the last layer.** For `l ≥ depth`, the stream
after `l` layers is the stream after `depth` layers. -/
theorem stage_eq_of_depth_le (s : ℕ → H) {l : ℕ} (hl : m.depth ≤ l) :
    m.stage s l = m.stage s m.depth := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  have h1 := transformerSystem_map_zero m s (m.depth + k)
  have h2 : (transformerSystem m).map (homOfLE (Nat.zero_le (m.depth + k))) s =
      (transformerSystem m).map (homOfLE (Nat.zero_le m.depth)) s := by
    have hc : (transformerSystem m).map (homOfLE (Nat.zero_le (m.depth + k))) =
        (transformerSystem m).map (homOfLE (Nat.zero_le m.depth)) ≫
          (transformerSystem m).map (homOfLE (Nat.le_add_right m.depth k)) := by
      rw [← Functor.map_comp]
      rfl
    rw [hc]
    exact transformerSystem_map_depth_add m k _
  rw [← h1, h2, transformerSystem_map_zero]

/-! ## Trajectories -/

/-- **The trajectory of an input stream** is an invariant state of the system (Example 3.4 of
Wang, for a shape with an initial object): the stream after `l` layers, for every `l`. -/
def trajectory (s : ℕ → H) : InvariantSubsystem (transformerSystem m) :=
  pointInvariant (fun l => m.stage s l) fun {i j} α => by
    have hj := transformerSystem_map_zero m s j
    have hi := transformerSystem_map_zero m s i
    have hc : (transformerSystem m).map (homOfLE (Nat.zero_le j)) =
        (transformerSystem m).map (homOfLE (Nat.zero_le i)) ≫ (transformerSystem m).map α := by
      rw [← Functor.map_comp]
      rfl
    rw [← hj, ← hi, hc]
    rfl

/-- **Every input stream is absorbed by its trajectory.** For the tail filter on `(ℕ, ≤)`, the
input at time `0` is eventually absorbed by its own trajectory, because the state at time `0`
determines the whole trajectory. -/
theorem transformerSystem_absorbed (s : ℕ → H) :
    EventuallyAbsorbed tailFilterNat (trajectory m s)
      (pt s : PUnit ⟶ (transformerSystem m).obj 0) :=
  Eventually.of_forall fun {t} α => ⟨𝟙 _, by
    exact ((trajectory m s).incl_app_map α).symm⟩

/-! ## Causal masking as a morphism of systems -/

/-- Two streams **agree up to position `i`** when they have the same vector at every position
`j ≤ i`. -/
def agreeUpTo (i : ℕ) : Setoid (ℕ → H) where
  r s t := ∀ j ≤ i, s j = t j
  iseqv :=
    ⟨fun _ _ _ => rfl, fun h j hj => (h j hj).symm, fun h h' j hj => (h j hj).trans (h' j hj)⟩

/-- **Causal masking for one layer.** If two streams agree up to position `i`, so do their images
under any layer, because a layer at position `j` reads only positions `≤ j`. -/
theorem layerStep_congr {i : ℕ} {s t : ℕ → H} (h : ∀ j ≤ i, s j = t j) (l : ℕ) :
    ∀ j ≤ i, layerStep m l s j = layerStep m l t j := by
  intro j hj
  have hprefix : ResidualLM.streamPrefix s j = ResidualLM.streamPrefix t j := by
    refine List.map_congr_left fun k hk => h k ?_
    have := List.mem_range.1 hk
    omega
  simp only [layerStep, h j hj, hprefix]

/-- **The system of streams modulo agreement up to position `i`.** Its state at time `l` is the
class of a stream. That its transitions are well defined is `layerStep_congr`. -/
def positionSystem (i : ℕ) : ℕ ⥤ Type u :=
  nonAutonomous (fun _ => Quotient (agreeUpTo (H := H) i))
    (fun l => TypeCat.ofHom (Quotient.map (layerStep m l) fun _ _ h => layerStep_congr m h l))

/-- **Causal masking is a morphism of dynamical systems.** Forgetting every position after `i`
is a natural transformation from the transformer system to `positionSystem m i`. Naturality says
that the stream up to position `i` after a layer depends only on the stream up to position `i`
before it. -/
def restrictPosition (i : ℕ) : transformerSystem m ⟶ positionSystem m i :=
  NatTrans.ofSequence (fun _ => TypeCat.ofHom fun s => Quotient.mk (agreeUpTo i) s)
    fun n => by
      ext s
      simp only [transformerSystem, positionSystem, nonAutonomous_map_succ]
      rfl

/-- **`ResidualLM.stage_congr` from naturality.** If two input streams agree up to position `i`,
the streams after `l` layers agree up to position `i`. The proof applies naturality of
`restrictPosition` along `0 ≤ l`. -/
theorem stage_congr_of_restrict {i : ℕ} {s t : ℕ → H} (h : ∀ j ≤ i, s j = t j) (l : ℕ) :
    m.stage s l i = m.stage t l i := by
  have hst : (restrictPosition m i).app 0 s = (restrictPosition m i).app 0 t :=
    Quotient.sound h
  have hnat := fun u : ℕ → H => ConcreteCategory.congr_hom
    ((restrictPosition m i).naturality (homOfLE (Nat.zero_le l))) u
  have key : (restrictPosition m i).app l (m.stage s l) =
      (restrictPosition m i).app l (m.stage t l) := by
    rw [← transformerSystem_map_zero, ← transformerSystem_map_zero]
    exact (hnat s).trans ((congrArg ((positionSystem m i).map (homOfLE (Nat.zero_le l))) hst).trans
      (hnat t).symm)
  exact Quotient.exact key i le_rfl

/-! ## A concrete instance -/

/-- **A two-layer toy transformer** on the alphabet `Bool` with integer vectors. Each layer
writes the sum of the stream prefix, so every layer reads the earlier positions. -/
def toyLM : ResidualLM Bool ℤ where
  depth := 2
  bos := 1
  embed b := if b then 1 else 0
  layer _ v := v.sum
  unembed := AddMonoidHom.mk' (fun z _ => (z : ℝ)) (by intros; ext; simp)

/-- **The toy system is not trivial.** On the prompt `[true]` the stream at the last position is
`1` at time `0` and `8` at time `2`: layer `0` writes `1 + 1`, so the stream becomes `(2, 3)`, and
layer `1` writes `2 + 3`. The two times differ, so the transition is not the identity. -/
theorem toyLM_transition :
    (transformerSystem toyLM).map (homOfLE (Nat.zero_le 2)) (toyLM.inputStream [true]) 1 = 8 ∧
      toyLM.inputStream [true] 1 = 1 := by
  constructor <;> decide

/-- **The toy system is constant after its depth.** At time `3` the stream equals the stream at
time `2`, as `transformerSystem_map_depth_add` says. -/
theorem toyLM_constant_after_depth (s : ℕ → ℤ) : toyLM.stage s 3 = toyLM.stage s 2 :=
  stage_eq_of_depth_le toyLM s (by decide)

end LeanInterp.Bridges.FunctorialDynamicsTransformer
