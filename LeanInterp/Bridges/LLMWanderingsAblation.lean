import LeanInterp.Bridges.LLMWanderings

/-!
# Bridge: ablating a layer of a transformer (*Wanderings* Figure 10)

Figure 10 measures the influence of a component by ablating it in the target and not in the proxy.
With the identity study interpretation, the defect residual is the largest distance an ablation
moves a reached state (`Wanderings.CircuitTracing.ablation_defect_eq`). This file instantiates
that statement for a transformer.

* The state of a prompt is the pair of the prompt and its logits. The distance of two states is
  the total variation between the softmaxes of their logits.
* The **direct ablation** of layer `l` removes the contribution of `l` from the logits
  (`directAblation`). Attribution graphs do this (Equation 7.13).
* `directAblation_defect`: the defect residual of the direct ablation is the largest
  total-variation distance it moves a next-token distribution.
* The **causal ablation** of layer `l` replaces its mechanism by zero (`ablatedModel`), the soft
  intervention of Geiger et al. on the internals. For the last layer the two ablations agree
  (`logits_ablatedModel_last`). For an earlier layer they do not
  (`directAblation_ne_causalAblation`), because later layers read what the ablated layer wrote.
-/

noncomputable section

namespace Bridges.LLMWanderings

open CategoryTheory Finset LeanInterp

variable {A : Type*} [Fintype A] {H : Type*} [AddCommMonoid H] (m : ResidualLM A H)

/-! ### The defect residual of the direct ablation -/

/-- **The distance on states.** A state is a prompt with its logits. Two states are as far apart
as the next-token distributions they give, in total variation. -/
def stateMetric : Wanderings.LawvereMetric (Codiscrete (List A × (Option A → ℝ))) :=
  ((Wanderings.totalVariation (Option A)).comap
    (fun s : List A × (Option A → ℝ) ↦ softmax s.2)).comap Codiscrete.as

/-- **The target states**: the prompt and the logits the transformer computes for it. -/
def runState : Discrete (List A) ⥤ Codiscrete (List A × (Option A → ℝ)) :=
  Discrete.functor fun a ↦ Codiscrete.mk (a, m.logits a)

/-- **The direct ablation of layer `l`**: remove its contribution from the logits. -/
def directAblation (l : Fin m.depth) :
    Codiscrete (List A × (Option A → ℝ)) ⥤ Codiscrete (List A × (Option A → ℝ)) :=
  Codiscrete.functorOfFun fun s ↦ (s.1, s.2 - contribution m s.1 (some l))

/-- **Figure 10 for a transformer.** With the identity interpretation, the defect residual of the
direct ablation of layer `l` is the largest total-variation distance it moves a next-token
distribution. -/
theorem directAblation_defect (l : Fin m.depth) :
    Wanderings.defectResidual (stateMetric (A := A)) (𝟭 (Discrete (List A))) (runState m)
        (𝟭 _) (𝟭 _) ⟨directAblation m l, 𝟭 _⟩ =
      ⨆ a : Discrete (List A), ENNReal.ofReal (totalVariationDist
        (softmax (m.logits a.as - contribution m a.as (some l))) (softmax (m.logits a.as))) :=
  Wanderings.CircuitTracing.ablation_defect_eq _ _ _ _

/-! ### Causal ablation -/

/-- **The causal ablation of layer `l`**: the model with the mechanism of layer `l` replaced by
the zero mechanism. -/
def ablatedModel (l : Fin m.depth) : ResidualLM A H :=
  { m with layer := fun k ↦ if k = l then fun _ ↦ 0 else m.layer k }

/-- Below the ablated layer, the ablated model has the same stream. -/
theorem stage_ablatedModel_of_le (l : Fin m.depth) (s : ℕ → H) :
    ∀ k, k ≤ l.val → ∀ i, (ablatedModel m l).stage s k i = m.stage s k i := by
  intro k
  induction k with
  | zero => intro _ i; rfl
  | succ k ih =>
    intro hk i
    have hl : (ablatedModel m l).stage s k = m.stage s k := funext (ih (by omega))
    have hne : (⟨k, by omega⟩ : Fin m.depth) ≠ l := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    change (ablatedModel m l).stage s k i + (if h : k < m.depth then
      (if (⟨k, h⟩ : Fin m.depth) = l then (fun _ ↦ 0) else m.layer ⟨k, h⟩)
        (ResidualLM.streamPrefix ((ablatedModel m l).stage s k) i) else 0) = _
    rw [hl]
    simp [hne, ResidualLM.stage]

/-- **For the last layer the two ablations agree.** Ablating the last layer of a transformer
removes exactly its contribution from the logits: nothing reads it afterwards. -/
theorem logits_ablatedModel_last (l : Fin m.depth) (hl : l.val + 1 = m.depth)
    (prompt : List A) :
    (ablatedModel m l).logits prompt = m.logits prompt - contribution m prompt (some l) := by
  have hin : (ablatedModel m l).inputStream prompt = m.inputStream prompt := by
    funext j; cases j <;> rfl
  have hd : ∀ f : ℕ → H, f m.depth = f (l.val + 1) := fun f ↦ by rw [hl]
  have hlast : ∀ s i, (ablatedModel m l).stage s (l.val + 1) i = m.stage s l.val i := by
    intro s i
    have hzero : (ablatedModel m l).stage s (l.val + 1) i =
        (ablatedModel m l).stage s l.val i + 0 := by
      change (ablatedModel m l).stage s l.val i + (if h : l.val < m.depth then
        (if (⟨l.val, h⟩ : Fin m.depth) = l then (fun _ ↦ 0) else m.layer ⟨l.val, h⟩)
          (ResidualLM.streamPrefix ((ablatedModel m l).stage s l.val) i) else 0) = _
      simp
    rw [hzero, add_zero]
    exact stage_ablatedModel_of_le m l s l.val le_rfl i
  have hA : (ablatedModel m l).stage ((ablatedModel m l).inputStream prompt) m.depth
      (ResidualLM.lastPosition prompt) =
      m.stage (m.inputStream prompt) l.val (ResidualLM.lastPosition prompt) := by
    rw [hin]
    exact (hd fun d ↦ (ablatedModel m l).stage (m.inputStream prompt) d
      (ResidualLM.lastPosition prompt)).trans (hlast _ _)
  have hM : m.stage (m.inputStream prompt) m.depth (ResidualLM.lastPosition prompt) =
      m.stage (m.inputStream prompt) l.val (ResidualLM.lastPosition prompt) +
        m.write (m.inputStream prompt) l.val (ResidualLM.lastPosition prompt) :=
    (hd fun d ↦ m.stage (m.inputStream prompt) d (ResidualLM.lastPosition prompt)).trans
      (m.stage_succ _ _ _)
  funext c
  have h1 : (ablatedModel m l).logits prompt c =
      m.unembed (m.stage (m.inputStream prompt) l.val (ResidualLM.lastPosition prompt)) c := by
    unfold ResidualLM.logits
    change m.unembed ((ablatedModel m l).stage ((ablatedModel m l).inputStream prompt) m.depth
      (ResidualLM.lastPosition prompt)) c = _
    rw [hA]
  have h2 : m.logits prompt c =
      m.unembed (m.stage (m.inputStream prompt) l.val (ResidualLM.lastPosition prompt)) c +
        contribution m prompt (some l) c := by
    unfold ResidualLM.logits
    rw [hM, map_add]
    rfl
  rw [Pi.sub_apply, h1, h2]
  ring

/-! ### An earlier layer: the two ablations differ -/

/-- **A two-layer model in which layer `1` reads what layer `0` wrote.** One token, stream `ℝ`.
Layer `0` writes `1`. Layer `1` writes the last vector of the stream it reads. The unembedding
scores the token by the stream value and the end symbol by `0`. -/
def chainModel : ResidualLM Unit ℝ where
  depth := 2
  bos := 0
  embed := fun _ ↦ 1
  layer := fun k seen ↦ if k.val = 0 then 1 else seen.getLastD 0
  unembed :=
    { toFun := fun h c ↦ c.elim 0 fun _ ↦ h
      map_zero' := by funext c; cases c <;> rfl
      map_add' := fun _ _ ↦ by funext c; cases c <;> simp }

/-- On the empty prompt, the model scores the token by `2`: layer `0` writes `1`, and layer `1`
reads it and writes `1` more. -/
theorem chainModel_logits : chainModel.logits [] (some ()) = 2 := by
  simp [ResidualLM.logits, ResidualLM.stage, ResidualLM.streamPrefix, ResidualLM.inputStream,
    chainModel, ResidualLM.lastPosition]
  norm_num

/-- Layer `0` contributes `1` directly to the logit of the token. -/
theorem chainModel_contribution :
    contribution chainModel [] (some ⟨0, by decide⟩) (some ()) = 1 := by
  simp [contribution, ResidualLM.write, ResidualLM.stage, ResidualLM.streamPrefix,
    ResidualLM.inputStream, chainModel, ResidualLM.lastPosition]

/-- With layer `0` ablated, layer `1` reads `0` and the token scores `0`. -/
theorem chainModel_ablated_logits :
    (ablatedModel chainModel ⟨0, by decide⟩).logits [] (some ()) = 0 := by
  simp [ResidualLM.logits, ResidualLM.stage, ResidualLM.streamPrefix, ResidualLM.inputStream,
    ablatedModel, chainModel, ResidualLM.lastPosition]

/-- **The direct ablation is not the causal ablation for an earlier layer.** Removing the
contribution of layer `0` from the logits leaves `2 - 1 = 1`. Ablating layer `0` in the model
leaves `0`, because layer `1` read what layer `0` wrote. The defect of Figure 10 depends on which
ablation is meant. -/
theorem directAblation_ne_causalAblation :
    (ablatedModel chainModel ⟨0, by decide⟩).logits [] (some ()) ≠
      chainModel.logits [] (some ()) -
        contribution chainModel [] (some ⟨0, by decide⟩) (some ()) := by
  rw [chainModel_ablated_logits, chainModel_logits, chainModel_contribution]
  norm_num

end Bridges.LLMWanderings
