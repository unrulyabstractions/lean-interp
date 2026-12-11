import LeanInterp.Common.LanguageModel
import LeanInterp.CausalAbstraction.Recursive
import LeanInterp.CausalAbstraction.Intervention

/-!
# Bridge: the internals of a transformer are a Geiger causal model

Geiger et al. (*Causal abstraction*, Definitions 2 and 5) describe a system by a **signature**
(variables and their values) and one **mechanism** per variable, a function of the whole total
setting. A neural network is such a model whose variables are neurons or activations. This file
writes a residual-stream model `LeanInterp.ResidualLM` as one, for prompts of a fixed length `n`.

* **Variables.** One input variable per prompt token, one residual-stream variable per layer and
  position, and one output variable for the logits (`Var`). Layer `0` of the stream is what the
  embedding writes. Layer `l + 1` is what layer `l` writes (`Var.resid`).
* **Mechanisms.** The mechanism of a stream variable is the layer: it reads the stream at the
  previous level, at all positions up to the current one (`mech`). The output variable reads
  the last stream vector through the unembedding. A token variable has the constant mechanism
  `default`, as in Geiger's networks: the prompt enters by a hard intervention
  (`promptSetting`).
* **The run on a prompt.** The model under the hard intervention that sets the prompt has exactly
  one solution, and it is the residual stream `ResidualLM.stage` together with the logits
  (`runSetting_mem_solutions`, `solve_intervene_prompt`). So the Geiger run of the internals is the
  computation of the transformer.

This is a theorem: both sides compute the same function. It adds nothing to the model, and
`causalModel` is acyclic by construction (`isRecursive_causalModel`).
-/

namespace Bridges.LLMGeiger

open CausalAbstraction LeanInterp

universe u

variable {A H : Type u} [Fintype A] [AddCommMonoid H]

/-- **The variables of the internals** for a model with `depth` layers and prompts of `n`
tokens. -/
inductive Var (depth n : ℕ) : Type
  /-- The `i`-th prompt token. -/
  | token (i : Fin n)
  /-- The residual stream after `l` layers at position `i`. Position `0` is the start symbol. -/
  | resid (l : Fin (depth + 1)) (i : Fin (n + 1))
  /-- The logits read from the last position. -/
  | logits
  deriving DecidableEq, Fintype

/-- **The values of the variables.** A token variable holds a token, a stream variable holds a
stream vector, and the output variable holds a score for every next symbol. -/
abbrev Val (m : ResidualLM A H) (n : ℕ) : Var m.depth n → Type u
  | .token _ => A
  | .resid _ _ => H
  | .logits => Option A → ℝ

/-- Steering adds a vector to the output of a mechanism (`CausalAbstraction.steer`). Stream
vectors and logits add as usual. A token cannot be nudged, so steering a token variable leaves
it as it is. -/
instance instAddVal (m : ResidualLM A H) (n : ℕ) (X : Var m.depth n) : Add (Val m n X) :=
  match X with
  | .token _ => ⟨fun a _ ↦ a⟩
  | .resid _ _ => inferInstanceAs (Add H)
  | .logits => inferInstanceAs (Add (Option A → ℝ))

variable (m : ResidualLM A H) (n : ℕ)

/-- Every variable has at least one value, so `Solve` is defined. -/
instance instNonemptyVal [Inhabited A] (X : Var m.depth n) : Nonempty (Val m n X) :=
  match X with
  | .token _ => inferInstanceAs (Nonempty A)
  | .resid _ _ => inferInstanceAs (Nonempty H)
  | .logits => inferInstanceAs (Nonempty (Option A → ℝ))

/-- Read the stream of layer `l` from a total setting, at position `j`. Positions past the
prompt read `0`. -/
def streamAt (v : TotalSetting (Val m n)) (l : Fin (m.depth + 1)) (j : ℕ) : H :=
  if h : j < n + 1 then v (.resid l ⟨j, h⟩) else 0

/-- **The mechanisms of the internals** (Definition 5). Token variables have the constant
mechanism `default`. At layer `0`, the stream holds the embeddings. At layer `k + 1`, the
mechanism of a stream variable is the residual connection plus the layer `k`. The logits are
the unembedding of the last stream vector. -/
def mech [Inhabited A] : ∀ X, TotalSetting (Val m n) → Val m n X
  | .token _, _ => default
  | .resid ⟨0, _⟩ i, v => match i.val with
    | 0 => m.bos
    | j + 1 => if h : j < n then m.embed (v (.token ⟨j, h⟩)) else 0
  | .resid ⟨k + 1, hk⟩ i, v =>
    v (.resid ⟨k, by omega⟩ i) +
      m.layer ⟨k, by omega⟩ (ResidualLM.streamPrefix (streamAt m n v ⟨k, by omega⟩) i)
  | .logits, v => m.unembed (v (.resid (Fin.last _) (Fin.last n)))

/-- **The internals as a Geiger causal model** for prompts of `n` tokens. -/
def causalModel [Inhabited A] : CausalModel (Val m n) := ⟨mech m n⟩

/-- **The hard intervention that sets the prompt**: every token variable gets its token. -/
def promptSetting (a : Fin n → A) : PartialSetting (Val m n) :=
  fun | .token i => some (a i) | _ => none

/-- **The run of the transformer on a prompt** as a total setting: the tokens, the residual
stream after each layer, and the logits. -/
def runSetting (a : Fin n → A) : TotalSetting (Val m n)
  | .token i => a i
  | .resid l i => m.stage (m.inputStream (List.ofFn a)) l i
  | .logits => m.logits (List.ofFn a)

/-- Reading a stream back from a total setting gives the stream it was built from, as far as the
mechanisms look. -/
theorem streamPrefix_streamAt {v : TotalSetting (Val m n)} {l : Fin (m.depth + 1)}
    {s : ℕ → H} (hv : ∀ j (hj : j < n + 1), v (.resid l ⟨j, hj⟩) = s j) {i : ℕ}
    (hi : i < n + 1) :
    ResidualLM.streamPrefix (streamAt m n v l) i = ResidualLM.streamPrefix s i := by
  refine List.map_congr_left fun j hj ↦ ?_
  have hj' : j < n + 1 := by have := List.mem_range.1 hj; omega
  simp [streamAt, hj', hv j hj']

/-- **Every non-token variable of the run satisfies its mechanism.** -/
theorem runSetting_mech [Inhabited A] (a : Fin n → A) (X : Var m.depth n)
    (hX : promptSetting m n a X = none) :
    runSetting m n a X = mech m n X (runSetting m n a) := by
  rcases X with i | ⟨⟨l, hl⟩, i⟩ | _
  · simp [promptSetting] at hX
  · rcases l with _ | k
    · rcases i with ⟨_ | j, hj⟩
      · simp [mech, runSetting, ResidualLM.stage, ResidualLM.inputStream]
      · have hj' : j < n := by omega
        simp [mech, runSetting, ResidualLM.stage, ResidualLM.inputStream, hj']
    · have hk : k < m.depth := by omega
      have := streamPrefix_streamAt m n (v := runSetting m n a) (l := ⟨k, by omega⟩)
        (s := m.stage (m.inputStream (List.ofFn a)) k) (fun j hj ↦ rfl) i.isLt
      simp only [mech, runSetting, ResidualLM.stage, hk, dite_true, this]
  · simp [mech, runSetting, ResidualLM.logits, ResidualLM.lastPosition]

/-- **The run of the transformer solves the internals** under the intervention that sets the
prompt. -/
theorem runSetting_mem_solutions [Inhabited A] (a : Fin n → A) :
    runSetting m n a ∈ ((causalModel m n).intervene (hard (promptSetting m n a))).solutions := by
  rw [mem_solutions_hard]
  refine ⟨fun X x hX ↦ ?_, fun X hX ↦ runSetting_mech m n a X hX⟩
  rcases X with i | _ | _ <;> simp_all [promptSetting, runSetting]

/-- The depth of a variable: tokens first, then the layers in order, then the logits. -/
def rank : Var m.depth n → ℕ
  | .token _ => 0
  | .resid l _ => l.val + 1
  | .logits => m.depth + 2

/-- **The internals are recursive.** Each mechanism reads only variables of smaller rank, so
there is exactly one solution under any hard intervention. -/
theorem isRecursiveFor_causalModel [Inhabited A] :
    (causalModel m n).IsRecursiveFor (fun Y X ↦ rank m n Y < rank m n X) := by
  refine ⟨(measure (rank m n)).wf, fun X v w hvw ↦ ?_⟩
  rcases X with i | ⟨⟨l, hl⟩, i⟩ | _
  · rfl
  · rcases l with _ | k
    · rcases i with ⟨_ | j, hj⟩
      · rfl
      · have hj' : j < n := by omega
        have := hvw (.token ⟨j, hj'⟩) (by simp [rank])
        change (if h : j < n then m.embed (v (.token ⟨j, h⟩)) else 0) =
          if h : j < n then m.embed (w (.token ⟨j, h⟩)) else 0
        simp [hj', this]
    · have h1 := hvw (.resid ⟨k, by omega⟩ i) (by simp [rank])
      have h2 : streamAt m n v ⟨k, by omega⟩ = streamAt m n w ⟨k, by omega⟩ := by
        funext j
        unfold streamAt
        split_ifs with hj
        · exact hvw (.resid ⟨k, by omega⟩ ⟨j, hj⟩) (by simp [rank])
        · rfl
      simp only [causalModel, mech, h1, h2]
  · have := hvw (.resid (Fin.last _) (Fin.last n)) (by simp [rank])
    simp only [causalModel, mech, this]

/-- **The internals form a recursive model**, hence an acyclic one with a unique solution under
every hard intervention. -/
theorem isRecursive_causalModel [Inhabited A] : (causalModel m n).IsRecursive :=
  ⟨_, isRecursiveFor_causalModel m n⟩

/-- **The Geiger run is the transformer's run.** Under the hard intervention that sets the
prompt, the internals have exactly one solution, and it is `runSetting`. -/
theorem existsUnique_solution_intervene_prompt [Inhabited A] (a : Fin n → A) :
    ∃! v, v ∈ ((causalModel m n).intervene (hard (promptSetting m n a))).solutions :=
  ⟨runSetting m n a, runSetting_mem_solutions m n a, fun _ hw ↦
    CausalModel.eq_of_mem_solutions _
      ((isRecursiveFor_causalModel m n).hard _ (promptSetting m n a)) hw
      (runSetting_mem_solutions m n a)⟩

/-- **`Solve` of the prompted internals is the run of the transformer**, and its output variable
is the logits. -/
theorem solve_intervene_prompt [Inhabited A] (a : Fin n → A) :
    ((causalModel m n).intervene (hard (promptSetting m n a))).solve = runSetting m n a :=
  CausalModel.solve_eq _ (existsUnique_solution_intervene_prompt m n a)
    (runSetting_mem_solutions m n a)

/-- The output variable of the solution is the logit vector of the prompt. -/
theorem solve_logits [Inhabited A] (a : Fin n → A) :
    ((causalModel m n).intervene (hard (promptSetting m n a))).solve .logits =
      m.logits (List.ofFn a) := by
  rw [solve_intervene_prompt]; rfl

end Bridges.LLMGeiger
