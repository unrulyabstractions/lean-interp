import LeanInterp.Bridges.LLMGeigerModel
import LeanInterp.Bridges.LLMTextMagnitude
import LeanInterp.CausalAbstraction.Methods.Steering
import LeanInterp.CausalAbstraction.Methods.Patching

/-!
# Bridge: patching and steering a transformer, read in text

Geiger et al. (Sections 3.4 and 3.7) describe two ways to act on the activations of a model.
**Activation patching** runs a base input and overwrites some activations with the values they
take on a source input. **Steering** adds a vector to the output of a mechanism. This file applies
both to the internals of a transformer (`LLMGeigerModel.lean`) and reads the effect as a change
of the next-symbol distribution of Bradley and Vigneaux.

* `patch_layer_logits`: patching the whole residual stream at one layer, from a source prompt,
  gives exactly the logits of the source prompt. The residual stream at any layer is a
  **bottleneck**: the layers above read nothing else. So the next-symbol distribution after the
  patch is the distribution of the source prompt (`patch_layer_nextProb`).
* `steer_last_logits`: steering the last stream vector by `v` adds `unembed v` to the logits, and
  to nothing else. The odds of a symbol `c` over a symbol `c'` change by the factor
  `exp (u c - u c')` for `u = unembed v` (`steer_last_odds`).

Both are theorems about the Geiger model of the internals.
-/

namespace Bridges.LLMGeiger

open CausalAbstraction LeanInterp

universe u

variable {A H : Type u} [Fintype A] [AddCommMonoid H] (m : ResidualLM A H) (n : ℕ)

/-! ### Activation patching a whole layer -/

/-- The variables of the residual stream at layer `l`, at every position. -/
def layerVars (l : Fin (m.depth + 1)) : Set (Var m.depth n) := {X | ∃ i, X = .resid l i}

/-- **The mixed stream** of a patch at layer `l`: the base run below layer `l`, the source run
from layer `l` up. -/
def mixStage (a b : Fin n → A) (l : ℕ) (k : ℕ) : ℕ → H :=
  if k < l then m.stage (m.inputStream (List.ofFn a)) k else m.stage (m.inputStream (List.ofFn b)) k

/-- The total setting of the patched run. -/
def patchedRun (a b : Fin n → A) (l : Fin (m.depth + 1)) : TotalSetting (Val m n)
  | .token i => a i
  | .resid k i => mixStage m n a b l k i
  | .logits => m.logits (List.ofFn b)

/-- The mixed stream satisfies the residual recursion away from the patched layer. -/
theorem mixStage_succ (a b : Fin n → A) (l k : ℕ) (hk : k < m.depth) (hne : k + 1 ≠ l)
    (i : ℕ) :
    mixStage m n a b l (k + 1) i = mixStage m n a b l k i +
      m.layer ⟨k, hk⟩ (ResidualLM.streamPrefix (mixStage m n a b l k) i) := by
  unfold mixStage
  by_cases h1 : k + 1 < l
  · have h2 : k < l := by omega
    simp [h1, h2, ResidualLM.stage, hk]
  · have h2 : ¬ k + 1 < l := h1
    have h3 : ¬ k < l := by omega
    simp [h2, h3, ResidualLM.stage, hk]

/-- **Patching a whole layer.** The patched run solves the internals under the activation patch of
layer `l`, with the base prompt `a` and the source prompt `b`. -/
theorem patchedRun_mem_solutions [Inhabited A] (a b : Fin n → A) (l : Fin (m.depth + 1)) :
    patchedRun m n a b l ∈ ((causalModel m n).intervene (hard
      (activationPatch (causalModel m n) (promptSetting m n a) (promptSetting m n b)
        (layerVars m n l)))).solutions := by
  classical
  rw [mem_solutions_hard]
  have hsrc := solve_intervene_prompt m n b
  constructor
  · intro X x hX
    rcases X with i | ⟨k, i⟩ | _
    · simp [activationPatch, sourceValues, promptSetting, layerVars,
        PartialSetting.mul_apply] at hX
      simp [patchedRun, ← hX]
    · by_cases hk : k = l
      · subst hk
        simp [activationPatch, sourceValues, layerVars, PartialSetting.mul_apply,
          promptSetting, hsrc, runSetting] at hX
        simp [patchedRun, mixStage, ← hX]
      · simp [activationPatch, sourceValues, layerVars, PartialSetting.mul_apply, promptSetting,
          hk] at hX
    · simp [activationPatch, sourceValues, layerVars, PartialSetting.mul_apply,
        promptSetting] at hX
  · intro X hX
    rcases X with i | ⟨k, i⟩ | _
    · simp [activationPatch, sourceValues, layerVars, PartialSetting.mul_apply,
        promptSetting] at hX
    · have hk : k ≠ l := by
        rintro rfl
        simp [activationPatch, sourceValues, layerVars, PartialSetting.mul_apply,
          promptSetting, hsrc, runSetting] at hX
      obtain ⟨k, hkd⟩ := k
      rcases k with _ | k
      · have hl : 0 < l.val := by
          have : (0 : ℕ) ≠ l.val := fun h ↦ hk (Fin.ext h)
          omega
        rcases i with ⟨_ | j, hj⟩
        · change mixStage m n a b l 0 0 = m.bos
          simp [mixStage, ResidualLM.stage, ResidualLM.inputStream, hl]
        · have hj' : j < n := by omega
          change mixStage m n a b l 0 (j + 1) = if h : j < n then m.embed (a ⟨j, h⟩) else 0
          simp [mixStage, ResidualLM.stage, ResidualLM.inputStream, hl, hj']
      · have hkm : k < m.depth := by omega
        have hne : k + 1 ≠ l.val := fun h ↦ hk (Fin.ext h)
        have hstream := streamPrefix_streamAt m n (v := patchedRun m n a b l)
          (l := ⟨k, by omega⟩) (s := mixStage m n a b l k) (fun j hj ↦ rfl) i.isLt
        have := mixStage_succ m n a b l k hkm hne i
        simp only [patchedRun, causalModel, mech, hstream]
        exact this
    · have hle : ¬ m.depth < l.val := by omega
      simp [patchedRun, causalModel, mech, mixStage, hle, ResidualLM.logits,
        ResidualLM.lastPosition]

/-- **Patching a whole layer gives the logits of the source.** Run the base prompt `a`, but
overwrite the residual stream at layer `l`, at every position, with the values it takes on the
source prompt `b`. The logits are those of `b`. -/
theorem patch_layer_logits [Inhabited A] (a b : Fin n → A) (l : Fin (m.depth + 1)) :
    ((causalModel m n).intervene (hard
      (activationPatch (causalModel m n) (promptSetting m n a) (promptSetting m n b)
        (layerVars m n l)))).solve .logits = m.logits (List.ofFn b) := by
  have hmem := patchedRun_mem_solutions m n a b l
  have hrec := (isRecursiveFor_causalModel m n).hard (causalModel m n)
    (activationPatch (causalModel m n) (promptSetting m n a) (promptSetting m n b)
      (layerVars m n l))
  have hunique : ∃! v, v ∈ ((causalModel m n).intervene (hard
      (activationPatch (causalModel m n) (promptSetting m n a) (promptSetting m n b)
        (layerVars m n l)))).solutions :=
    ⟨_, hmem, fun _ hw ↦ CausalModel.eq_of_mem_solutions _ hrec hw hmem⟩
  rw [CausalModel.solve_eq _ hunique hmem]
  rfl

/-- **After a whole-layer patch, the model speaks the source's distribution.** The next-symbol
probability of Bradley and Vigneaux after patching layer `l` of the base run with the source
run is the model's own next-symbol probability on the source prompt. -/
theorem patch_layer_nextProb [Inhabited A] (a b : Fin n → A) (l : Fin (m.depth + 1)) :
    softmax (((causalModel m n).intervene (hard
      (activationPatch (causalModel m n) (promptSetting m n a) (promptSetting m n b)
        (layerVars m n l)))).solve .logits) = m.nextProb (List.ofFn b) := by
  rw [patch_layer_logits]; rfl

/-! ### Steering the last stream vector -/

/-- **A steering vector on the last stream vector.** It adds `v` at the last position of the
last layer and nothing anywhere else. -/
def lastSteer [Inhabited A] (v : H) : TotalSetting (Val m n)
  | .token _ => default
  | .resid l i => if l = Fin.last _ ∧ i = Fin.last n then v else 0
  | .logits => 0

/-- The total setting of the steered run. -/
def steeredRun [Inhabited A] (a : Fin n → A) (v : H) : TotalSetting (Val m n)
  | .token i => a i
  | .resid l i => runSetting m n a (.resid l i) + lastSteer m n v (.resid l i)
  | .logits => m.logits (List.ofFn a) + m.unembed v

/-- Steering adds a constant to each mechanism, so it does not change what a mechanism reads. -/
theorem _root_.CausalAbstraction.CausalModel.IsRecursiveFor.steer {V : Type*} {Val : V → Type*}
    [∀ X, Add (Val X)] {M : CausalModel Val} {r : V → V → Prop} (h : M.IsRecursiveFor r)
    (δ : TotalSetting Val) : (M.intervene (steer δ)).IsRecursiveFor r := by
  refine ⟨h.1, fun X v w hvw ↦ ?_⟩
  change M.mech X v + δ X = M.mech X w + δ X
  rw [h.2 X v w hvw]

/-- **Steering the last stream vector by `v` adds `unembed v` to the logits.** The internals
run on the prompt `a`, with the mechanism of the last stream vector steered by `v`. -/
theorem steer_last_logits [Inhabited A] (a : Fin n → A) (v : H) :
    ((causalModel m n).intervene (hard (promptSetting m n a) * steer (lastSteer m n v))).solve
      .logits = m.logits (List.ofFn a) + m.unembed v := by
  have hrec := ((isRecursiveFor_causalModel m n).hard (causalModel m n) (promptSetting m n a)).steer
    (lastSteer m n v)
  have hlow : ∀ Y, rank m n Y < m.depth + 1 → steeredRun m n a v Y = runSetting m n a Y := by
    intro Y hY
    rcases Y with i | ⟨l, i⟩ | _
    · rfl
    · have : l ≠ Fin.last _ := fun h ↦ by simp [rank, h] at hY
      simp [steeredRun, lastSteer, this]
    · simp [rank] at hY
  have hmem : steeredRun m n a v ∈
      ((causalModel m n).intervene
        (hard (promptSetting m n a) * steer (lastSteer m n v))).solutions := by
    intro X
    change steeredRun m n a v X =
      (hard (promptSetting m n a)).apply (causalModel m n).mech X (steeredRun m n a v) +
        lastSteer m n v X
    rcases X with i | ⟨l, i⟩ | _
    · rw [hard_apply_of_some (x := a i) rfl]
      rfl
    · have hnone : promptSetting m n a (.resid l i) = none := rfl
      rw [hard_apply_of_none hnone]
      have hread := (isRecursiveFor_causalModel m n).2 (.resid l i) (steeredRun m n a v)
        (runSetting m n a) fun Y hY ↦ hlow Y (by
          have hr : rank m n (.resid l i) = l.val + 1 := rfl
          have := l.isLt
          omega)
      have hrun := runSetting_mech m n a (.resid l i) hnone
      change _ = (causalModel m n).mech _ _ + _
      rw [show (causalModel m n).mech (.resid l i) (steeredRun m n a v) =
        runSetting m n a (.resid l i) from hread.trans hrun.symm]
      rfl
    · have hnone : promptSetting m n a .logits = none := rfl
      rw [hard_apply_of_none hnone]
      change m.logits (List.ofFn a) + m.unembed v =
        m.unembed (steeredRun m n a v (.resid (Fin.last _) (Fin.last n))) + 0
      simp [steeredRun, lastSteer, runSetting, ResidualLM.logits, ResidualLM.lastPosition]
  have hunique : ∃! w, w ∈ ((causalModel m n).intervene
      (hard (promptSetting m n a) * steer (lastSteer m n v))).solutions :=
    ⟨_, hmem, fun _ hw ↦ CausalModel.eq_of_mem_solutions _ hrec hw hmem⟩
  rw [CausalModel.solve_eq _ hunique hmem]
  rfl

/-- **Steering changes the next-symbol odds by a fixed factor.** After steering the last stream
vector by `v`, the odds of the symbol `c` over the symbol `c'` are multiplied by
`exp (u c - u c')`, where `u = unembed v` is what the vector adds to the logits. The steered
probabilities are those of `softmax (logits + u)`. -/
theorem steer_last_odds [Inhabited A] (a : Fin n → A) (v : H) (c c' : Option A) :
    softmax (((causalModel m n).intervene
        (hard (promptSetting m n a) * steer (lastSteer m n v))).solve .logits) c *
      m.nextProb (List.ofFn a) c' =
    softmax (((causalModel m n).intervene
        (hard (promptSetting m n a) * steer (lastSteer m n v))).solve .logits) c' *
      m.nextProb (List.ofFn a) c * Real.exp (m.unembed v c - m.unembed v c') := by
  rw [steer_last_logits]
  exact softmax_add_mul _ _ c c'

end Bridges.LLMGeiger
