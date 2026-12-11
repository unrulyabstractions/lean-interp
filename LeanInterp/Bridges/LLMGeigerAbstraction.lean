import LeanInterp.Bridges.LLMGeigerModel
import LeanInterp.Bridges.LLMTextMagnitude
import LeanInterp.CausalAbstraction.Approximate
import LeanInterp.CausalAbstraction.ConstructiveAbstraction

/-!
# Bridge: an exact causal abstraction of a transformer fixes its text metric

Geiger et al. call a high-level causal model `H` an **exact abstraction** of a low-level model
`L` when translating the solutions of `L` under an intervention gives the solutions of `H` under
the translated intervention (Definition 25, Equation 3). Bradley and Vigneaux's text metric
`d(x, y) = -ln π(y | x)` is built from the next-symbol distributions of the model. This file asks
what an exact abstraction of the internals of a transformer says about that metric.

* `Algorithm`: a high-level causal model with a designated output variable, and a way to read
  the logits off an output value.
* `Algorithm.Explains`: an alignment of the internals of a transformer onto the algorithm whose
  translation of settings preserves the output (`decode_tau`).
* `Algorithm.ExactAt`: the diagram of Equation 3 commutes for the intervention that sets one
  prompt. The prompt is sent to a high-level input `xH`.
* `logits_eq_decode_of_exactAt`: if the abstraction is exact at a prompt, the logits of the
  transformer on that prompt are the algorithm's output on the translated input. So the
  next-symbol distribution is a function of the algorithm and its input alone.
* `nextProb_eq_of_exactAt`: two transformers with exact abstractions onto the **same** algorithm
  and the same input at a prompt give the same next-symbol distribution there, whatever their
  internals (depth, width, layer computations).
* `dist_eq_of_exactAt`: if both abstractions are exact at every prompt between `x` and `y` in
  the prefix order, the two transformers give the same text distance `d(x, y)`.
* `exactAt_self`: a sanity instance. Every transformer is an exact abstraction of itself with the
  identity alignment, so the hypotheses are met in a non-degenerate case.

The statement is the strongest one the exactness hypothesis supports. It is local: exactness at
a prompt controls the next-symbol distribution at that prompt. It says nothing at prompts where
the abstraction is not exact. The distance `d(x, y)` multiplies next-symbol probabilities along
the prompts between `x` and `y`, so it needs exactness at each of them.
-/

namespace Bridges.LLMGeiger

open CausalAbstraction LeanInterp TextMagnitude

universe u

/-- **A high-level algorithm** for next-symbol prediction over the alphabet `A`: a causal model
`high`, a designated output variable, and a decoding of an output value to logits. -/
structure Algorithm (A : Type u) where
  /-- The variables of the algorithm. -/
  VH : Type
  /-- The values of the variables of the algorithm. -/
  ValH : VH → Type u
  /-- Every variable of the algorithm has a value, so `Solve` is defined. -/
  nonempty : ∀ X, Nonempty (ValH X)
  /-- The causal model of the algorithm. -/
  high : CausalModel ValH
  /-- The output variable. -/
  output : VH
  /-- How an output value of the algorithm gives a score for every next symbol. -/
  decode : ValH output → Option A → ℝ

attribute [instance] Algorithm.nonempty

variable {A H : Type u} [Fintype A] [AddCommMonoid H] [Inhabited A]

/-- **An alignment of a transformer's internals onto an algorithm** that preserves the output:
whenever the translation of a total setting is defined, decoding the algorithm's output gives the
logits of the transformer in that setting. -/
structure Algorithm.Explains (alg : Algorithm A) (m : ResidualLM A H) (n : ℕ) where
  /-- The alignment of Definition 31. -/
  align : Alignment (Val m n) alg.ValH
  /-- The translation `τ` preserves the output. -/
  decode_tau : ∀ v w, align.tau v = some w → alg.decode (w alg.output) = v .logits

/-- **Exact at a prompt.** The prompt `a` is an aligned intervention that goes to the input `xH`
of the algorithm, and the diagram of Equation 3 commutes for it. -/
def Algorithm.Explains.ExactAt {alg : Algorithm A} {m : ResidualLM A H} {n : ℕ}
    (E : alg.Explains m n) (a : Fin n → A) (xH : PartialSetting alg.ValH) : Prop :=
  E.align.interventionMap (promptSetting m n a) = some xH ∧
    SolutionsCorrespond E.align.tau (causalModel m n) (hard (promptSetting m n a))
      alg.high (hard xH)

/-- The algorithm's output on an input `xH`, decoded to logits. -/
noncomputable def Algorithm.run (alg : Algorithm A) (xH : PartialSetting alg.ValH) :
    Option A → ℝ :=
  alg.decode ((alg.high.intervene (hard xH)).solve alg.output)

variable {alg : Algorithm A} {m : ResidualLM A H} {n : ℕ}

/-- **If the abstraction is exact at a prompt, the logits are the algorithm's output.** The
algorithm must have a unique solution under its input. -/
theorem logits_eq_decode_of_exactAt (E : alg.Explains m n) (a : Fin n → A)
    (xH : PartialSetting alg.ValH) (hex : E.ExactAt a xH)
    (hu : ∃! w, w ∈ (alg.high.intervene (hard xH)).solutions) :
    m.logits (List.ofFn a) = alg.run xH := by
  have hsolve := hex.2.tau_solve (existsUnique_solution_intervene_prompt m n a) hu
  rw [solve_intervene_prompt] at hsolve
  have := E.decode_tau _ _ hsolve
  rw [Algorithm.run, this]
  rfl

/-- **Two transformers with exact abstractions onto the same algorithm and the same input have
the same next-symbol distribution on the prompt.** -/
theorem nextProb_eq_of_exactAt {H' : Type u} [AddCommMonoid H'] {m' : ResidualLM A H'}
    (E : alg.Explains m n) (E' : alg.Explains m' n) (a : Fin n → A)
    (xH : PartialSetting alg.ValH) (hex : E.ExactAt a xH) (hex' : E'.ExactAt a xH)
    (hu : ∃! w, w ∈ (alg.high.intervene (hard xH)).solutions) :
    m.nextProb (List.ofFn a) = m'.nextProb (List.ofFn a) := by
  have h := logits_eq_decode_of_exactAt E a xH hex hu
  have h' := logits_eq_decode_of_exactAt E' a xH hex' hu
  rw [ResidualLM.nextProb, ResidualLM.nextProb, h, h']

/-- **Abstraction-equivalent transformers have the same text distance on the intervals where the
abstraction is exact.** Let `m` and `m'` be explained by the same algorithm for every prompt
length. Suppose that at every prompt `a` between the texts `x` and `y` in the prefix order, both
abstractions are exact for the same algorithm input `input a`, and the algorithm has a unique
solution. Then `d(x, y)` is the same in the two Bradley–Vigneaux models. -/
theorem dist_eq_of_exactAt {H' : Type u} [AddCommMonoid H'] {m' : ResidualLM A H'}
    (E : ∀ n, alg.Explains m n) (E' : ∀ n, alg.Explains m' n)
    (input : List A → PartialSetting alg.ValH) {N : ℕ} (x y : Text A N)
    (hex : ∀ a, x.body <+: a → a <+: y.body → (E a.length).ExactAt a.get (input a))
    (hex' : ∀ a, x.body <+: a → a <+: y.body → (E' a.length).ExactAt a.get (input a))
    (hu : ∀ a, x.body <+: a → a <+: y.body →
      ∃! w, w ∈ (alg.high.intervene (hard (input a))).solutions) :
    (Bridges.LLMTextMagnitude.toLanguageModel m).dist x y =
      (Bridges.LLMTextMagnitude.toLanguageModel m').dist x y := by
  refine Bridges.LLMTextMagnitude.dist_congr _ _ x y fun a hxa hay ↦ ?_
  have h := nextProb_eq_of_exactAt (E a.length) (E' a.length) a.get (input a)
    (hex a hxa hay) (hex' a hxa hay) (hu a hxa hay)
  rw [List.ofFn_get] at h
  exact h

/-! ### A sanity instance: every transformer explains itself -/

section Self

variable (m : ResidualLM A H) (n : ℕ)

/-- **The internals as their own algorithm.** The causal model of the internals, with the
logits as output. -/
abbrev selfAlgorithm : Algorithm A where
  VH := Var m.depth n
  ValH := Val m n
  nonempty := instNonemptyVal m n
  high := causalModel m n
  output := .logits
  decode := id

/-- **The identity alignment** of the internals onto themselves. -/
noncomputable def selfExplains : (selfAlgorithm m n).Explains m n where
  align := Alignment.valueMerge (Val := Val m n) (Val' := Val m n) (fun _ x ↦ some x)
    fun _ y ↦ ⟨y, rfl⟩
  decode_tau v w h := by
    have := (Alignment.tau_eq_some _).1 h .logits
    have hsome : some (v .logits) = some (w .logits) := this
    exact (Option.some.inj hsome).symm

/-- In the identity alignment, the cell of a high-level variable is that variable. -/
theorem selfExplains_cell (XL XH : Var m.depth n) :
    (selfExplains m n).align.cell XL = some XH ↔ XL = XH :=
  Option.some_inj

/-- The prompt is an aligned intervention for the identity alignment, and it goes to itself. -/
theorem selfExplains_interventionMap (a : Fin n → A) :
    (selfExplains m n).align.interventionMap (promptSetting m n a) =
      some (promptSetting m n a) := by
  classical
  have haligned : (selfExplains m n).align.IsAligned (promptSetting m n a) := by
    refine ⟨Set.toFinite _, fun XL h ↦ absurd h (by simp [selfExplains, Alignment.valueMerge]),
      fun XH ↦ ⟨?_, fun _ ↦ rfl⟩⟩
    by_cases h : promptSetting m n a XH = none
    · exact Or.inr fun XL hXL ↦ by rw [(selfExplains_cell m n XL XH).1 hXL]; exact h
    · exact Or.inl fun XL hXL ↦ by rw [(selfExplains_cell m n XL XH).1 hXL]; exact h
  unfold Alignment.interventionMap
  rw [ite_eq_left haligned]
  congr 1
  funext XH
  by_cases h : promptSetting m n a XH = none
  · have : ¬ (selfExplains m n).align.FixesCell (promptSetting m n a) XH :=
      fun hf ↦ hf XH ((selfExplains_cell m n XH XH).2 rfl) h
    rw [ite_eq_right this, h]
  · have hf : (selfExplains m n).align.FixesCell (promptSetting m n a) XH :=
      fun XL hXL ↦ by rw [(selfExplains_cell m n XL XH).1 hXL]; exact h
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h
    rw [ite_eq_left hf, hx]
    simp [selfExplains, Alignment.valueMerge, PartialSetting.overwrite, hx]

/-- **Sanity instance: the hypotheses of the theorems above hold.** A transformer is exactly
abstracted by its own internals at every prompt, with the prompt as the algorithm's input. -/
theorem exactAt_self (a : Fin n → A) :
    (selfExplains m n).ExactAt a (promptSetting m n a) := by
  refine ⟨selfExplains_interventionMap m n a, ?_⟩
  have htau : ∀ v, (selfExplains m n).align.tau v = some v := fun v ↦
    (Alignment.tau_eq_some _).2 fun X ↦ by simp [selfExplains, Alignment.valueMerge]
  unfold SolutionsCorrespond
  ext w
  simp [htau, selfAlgorithm]

end Self

end Bridges.LLMGeiger
