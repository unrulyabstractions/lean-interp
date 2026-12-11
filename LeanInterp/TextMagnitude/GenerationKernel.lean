import LeanInterp.Common.DStoch
import LeanInterp.TextMagnitude.Generation
import LeanInterp.TextMagnitude.Enrichment

/-!
# A language model as a Markov kernel (Sections 2.2 and 2.16, in the category `DStoch`)

A language model reads a prompt and returns a probability distribution on the next symbol. In
the Markov category `DStoch` of discrete channels (`LeanInterp/Common/DStoch.lean`) that is a
morphism from prompts to symbols, the **next-token kernel**. This file shows that the paper's
probabilities on texts are composites of this one kernel.

* One step of generation is a channel `Text A N ⟶ Text A N`, the **step kernel**: copy the
  prompt, feed one copy to the next-token kernel, and append the symbol it returns. A terminal
  text stays where it is. This is the network diagram of a causal model on the chain of tokens,
  in which each token's mechanism reads the whole prefix (`stepKernel_eq_copy_mechanism`).
* Running the step kernel `n` times from `x` puts the chain at `y` with probability `π(y | x)`
  when `y` is reached at step `n`, and `0` otherwise (`iterate_stepKernel_apply`).
* **Proposition 2.9 is Kleisli iteration.** After `N` steps the chain has stopped, and its
  distribution is the paper's distribution `π(- | x)` on the terminating states `T(x)`
  (`iterate_stepKernel_cutoff`).
* **Proposition 2.16 is a property of the kernel.** Every channel `k : X ⟶ X` makes `X` a
  category enriched over `[0, 1]`, with hom `x → y` the probability of reaching `y` from `x`
  (`kernelCategory`). For the step kernel this probability is `π(y | x)`, so the category is the
  paper's `L` (`unitIntervalCategory_eq_kernelCategory`).

## Main declarations

* `LanguageModel.nextKernel`, `LanguageModel.equivKernel`: a language model is the same thing as
  a morphism `List A ⟶ Option A` of `DStoch`.
* `LanguageModel.stepKernel`, `stepKernel_eq_copy_mechanism`: one step of generation.
* `iterate_stepKernel_apply`, `iterate_stepKernel_cutoff`: Proposition 2.9 by iteration.
* `reachProb_stepKernel`, `kernelCategory`, `unitIntervalCategory_eq_kernelCategory`:
  Proposition 2.16 from the kernel.
-/

namespace TextMagnitude

open LeanInterp CategoryTheory MonoidalCategory ComonObj

open scoped ENNReal unitInterval

universe u

namespace Text

variable {A : Type*} {N : ℕ}

/-- Append the symbol `c` to `x` if `x` can still grow, and leave a terminal `x` unchanged.
Here `c = some a` is the token `a` and `c = none` is `†`. -/
def appendSymbol (x : Text A N) (c : Option A) : Text A N :=
  if h : x.finished = false ∧ x.length < N then x.extend c h.1 h.2 else x

/-- A terminal text does not grow. -/
theorem appendSymbol_of_isTerminal {x : Text A N} (hx : x.IsTerminal) (c : Option A) :
    x.appendSymbol c = x :=
  dite_eq_right fun h ↦ not_isTerminal_iff.2 h hx

/-- A text that can grow gets the symbol appended. -/
theorem appendSymbol_of_not_isTerminal {x : Text A N} (hx : x.finished = false)
    (hlen : x.length < N) (c : Option A) : x.appendSymbol c = x.extend c hx hlen :=
  dite_eq_left ⟨hx, hlen⟩

/-- The chain started at `x` is at `y` after `n` steps exactly when `y` extends `x` and either
`y` is `n` symbols longer than `x`, or `y` is terminal and the chain stopped at `y` at most `n`
steps in. -/
def StepCondition (n : ℕ) (x y : Text A N) : Prop :=
  x ≤ y ∧ (y.length = x.length + n ∨ (y.IsTerminal ∧ y.length ≤ x.length + n))

/-- After zero steps the chain is at its start. -/
theorem stepCondition_zero_iff {x y : Text A N} : StepCondition 0 x y ↔ y = x := by
  constructor
  · rintro ⟨hxy, hlen⟩
    have hle : y.length ≤ x.length := by rcases hlen with h | ⟨-, h⟩ <;> omega
    by_contra hne
    exact absurd (length_lt_length (lt_of_le_of_ne hxy (Ne.symm hne))) (by omega)
  · rintro rfl
    exact ⟨le_rfl, Or.inl rfl⟩

/-- From a terminal text the chain never moves. -/
theorem stepCondition_of_isTerminal [Finite A] {x y : Text A N} (hx : x.IsTerminal) (n : ℕ) :
    StepCondition n x y ↔ y = x := by
  constructor
  · rintro ⟨hxy, -⟩
    exact (le_antisymm hxy (isTerminal_iff_isMax.1 hx hxy)).symm
  · rintro rfl
    exact ⟨le_rfl, Or.inr ⟨hx, Nat.le_add_right _ _⟩⟩

/-- `n` steps from a child `xc` are `n + 1` steps from `x` that pass through `xc`. -/
theorem stepCondition_extend {x y : Text A N} (hx : x.finished = false) (hlen : x.length < N)
    (c : Option A) (n : ℕ) :
    StepCondition n (x.extend c hx hlen) y ↔
      x.extend c hx hlen ≤ y ∧ StepCondition (n + 1) x y := by
  have hext := extend_length (hx := hx) (hlen := hlen) c
  -- The child is one symbol longer, so the two length conditions say the same.
  have hlen_iff : (y.length = (x.extend c hx hlen).length + n ∨
      (y.IsTerminal ∧ y.length ≤ (x.extend c hx hlen).length + n)) ↔
      (y.length = x.length + (n + 1) ∨ (y.IsTerminal ∧ y.length ≤ x.length + (n + 1))) := by
    rw [hext, Nat.add_assoc, Nat.add_comm 1 n]
  unfold StepCondition
  rw [hlen_iff]
  exact ⟨fun ⟨hxy, hl⟩ ↦ ⟨hxy, (le_extend c).trans hxy, hl⟩, fun ⟨hxy, _, hl⟩ ↦ ⟨hxy, hl⟩⟩

/-- Two children of `x` below the same text `y` are the same child. -/
theorem extend_eq_of_le {x y : Text A N} {hx : x.finished = false} {hlen : x.length < N}
    {c c' : Option A} (hc : x.extend c hx hlen ≤ y) (hc' : x.extend c' hx hlen ≤ y) : c = c' :=
  ((extend_le_iff.1 hc).2.symm).trans (extend_le_iff.1 hc').2

/-- Once `x` has had enough steps to reach the cutoff, the chain is at `y` exactly when `y` is a
terminating state of `x`. -/
theorem stepCondition_iff_mem_terminatingStates [Finite A] {x y : Text A N} {n : ℕ}
    (hn : N ≤ x.length + n) : StepCondition n x y ↔ y ∈ x.terminatingStates := by
  rw [mem_terminatingStates]
  constructor
  · rintro ⟨hxy, hl | ⟨hy, -⟩⟩
    · exact ⟨hxy, Or.inr (le_antisymm y.length_le_cutoff (by omega))⟩
    · exact ⟨hxy, hy⟩
  · rintro ⟨hxy, hy⟩
    exact ⟨hxy, Or.inr ⟨hy, y.length_le_cutoff.trans hn⟩⟩

end Text

namespace LanguageModel

variable {A : Type u} [Fintype A] (p : LanguageModel A) {N : ℕ}

/-! ## The next-token kernel -/

/-- The next-symbol distribution `p(- | ⊥a)` of the model as a Mathlib `PMF` on `A ∪ {†}`. -/
noncomputable def nextPMF (prompt : List A) : PMF (Option A) :=
  PMF.ofFintype (fun c ↦ ENNReal.ofReal (p.next prompt c)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ p.next_nonneg prompt c, p.sum_next,
      ENNReal.ofReal_one])

/-- The mass of `c` under `nextPMF` is `p(c | ⊥a)`. -/
theorem nextPMF_apply (prompt : List A) (c : Option A) :
    p.nextPMF prompt c = ENNReal.ofReal (p.next prompt c) := rfl

/-- **A language model is a morphism of `DStoch`**: the channel from prompts `⊥a` to next
symbols that returns `p(- | ⊥a)`. -/
noncomputable def nextKernel : DStoch.of (List A) ⟶ DStoch.of (Option A) :=
  DStoch.ofKernel p.nextPMF

/-- A channel from prompts to next symbols, read as a language model. -/
noncomputable def ofKernel (k : DStoch.of (List A) ⟶ DStoch.of (Option A)) : LanguageModel A where
  next prompt c := (k prompt c).toReal
  next_nonneg _ _ := ENNReal.toReal_nonneg
  sum_next prompt := by
    have hsum := (k prompt).tsum_coe
    rw [tsum_fintype] at hsum
    rw [← ENNReal.toReal_sum fun c _ ↦ PMF.apply_ne_top _ c, hsum, ENNReal.toReal_one]

/-- **Language models are exactly the channels from prompts to next symbols.** The paper's
autoregressive model (Section 2.2) and a morphism `List A ⟶ Option A` of `DStoch` carry the same
data. -/
noncomputable def equivKernel : LanguageModel A ≃ (DStoch.of (List A) ⟶ DStoch.of (Option A)) where
  toFun := nextKernel
  invFun := ofKernel
  left_inv p := by
    obtain ⟨next, hnonneg, hsum⟩ := p
    simp only [ofKernel, nextKernel, DStoch.ofKernel_apply, nextPMF_apply,
      ENNReal.toReal_ofReal (hnonneg _ _)]
  right_inv k := by
    ext1 prompt
    ext c
    exact ENNReal.ofReal_toReal (PMF.apply_ne_top _ c)

/-! ## One step of generation -/

/-- **One step of generation** as a channel on texts. A text that can grow gets a symbol drawn
from `p(- | x)` appended. A terminal text stays where it is. -/
noncomputable def stepKernel : DStoch.of (Text A N) ⟶ DStoch.of (Text A N) :=
  fun x ↦ (p.nextPMF x.body).map x.appendSymbol

/-- A terminal text stays where it is. -/
theorem stepKernel_of_isTerminal {x : Text A N} (hx : x.IsTerminal) :
    p.stepKernel x = PMF.pure x := by
  have hconst : x.appendSymbol = Function.const (Option A) x :=
    funext (Text.appendSymbol_of_isTerminal hx)
  change (p.nextPMF x.body).map x.appendSymbol = _
  rw [hconst, PMF.map_const]

/-- A text that can grow moves to the child `xc` with probability `p(c | x)`. -/
theorem stepKernel_of_not_isTerminal {x : Text A N} (hx : x.finished = false)
    (hlen : x.length < N) :
    p.stepKernel x = (p.nextPMF x.body).map fun c ↦ x.extend c hx hlen := by
  change (p.nextPMF x.body).map x.appendSymbol = _
  rw [funext (Text.appendSymbol_of_not_isTerminal hx hlen)]

/-- **One step is a causal mechanism reading the prefix.** The step kernel is the composite of
three channels: copy the text, feed one copy's tokens to the next-token kernel, and append the
symbol to the other copy. In Lorenz and Tull's pictures this is the network diagram of a causal
model on the chain of tokens: the mechanism of each new token reads the whole prefix. -/
theorem stepKernel_eq_copy_mechanism :
    p.stepKernel = Δ[DStoch.of (Text A N)] ≫
      (𝟙 (DStoch.of (Text A N)) ⊗ₘ (DStoch.ofFun Text.body ≫ p.nextKernel)) ≫
        DStoch.ofFun (fun q : Text A N × Option A ↦ q.1.appendSymbol q.2) := by
  ext1 x
  simp only [DStoch.comp_apply, DStoch.copy_apply, PMF.pure_bind, DStoch.tensorHom_apply,
    DStoch.id_apply, PMF.bind_bind, DStoch.ofFun_apply]
  rfl

/-! ## Iterating the step: Proposition 2.9 -/

open Classical in
/-- The inductive step of `iterate_stepKernel_apply` when some child `xc₀` of `x` lies below `y`.
Only that child contributes, and `p(c₀ | x) π(y | xc₀) = π(y | x)` by Equation 6. -/
theorem sum_step_of_exists_extend {x y : Text A N} (hx : x.finished = false)
    (hlen : x.length < N) (hex : ∃ c, x.extend c hx hlen ≤ y) (n : ℕ) :
    ∑ c, p.nextPMF x.body c *
        (if x.extend c hx hlen ≤ y ∧ Text.StepCondition (n + 1) x y then
          ENNReal.ofReal (p.prob y (x.extend c hx hlen)) else 0) =
      if Text.StepCondition (n + 1) x y then ENNReal.ofReal (p.prob y x) else 0 := by
  obtain ⟨c₀, hc₀⟩ := hex
  have hother : ∀ c ∈ Finset.univ, c ≠ c₀ → p.nextPMF x.body c *
      (if x.extend c hx hlen ≤ y ∧ Text.StepCondition (n + 1) x y then
        ENNReal.ofReal (p.prob y (x.extend c hx hlen)) else 0) = 0 := fun c _ hc ↦ by
    rw [ite_eq_right fun h ↦ hc (Text.extend_eq_of_le h.1 hc₀), mul_zero]
  rw [Finset.sum_eq_single c₀ hother fun h ↦ absurd (Finset.mem_univ c₀) h]
  by_cases hcond : Text.StepCondition (n + 1) x y
  · rw [ite_eq_left ⟨hc₀, hcond⟩, ite_eq_left hcond, nextPMF_apply,
      ← ENNReal.ofReal_mul (p.next_nonneg _ _), ← p.prob_extend x c₀ hx hlen,
      p.prob_mul (Text.le_extend c₀) hc₀]
  · rw [ite_eq_right fun h ↦ hcond h.2, ite_eq_right hcond, mul_zero]

open Classical in
/-- **The `n`-step distribution of generation.** Run from `x` for `n` steps, the chain is at `y`
with probability `π(y | x)` if it can reach `y` in that many steps (`Text.StepCondition`), and `0`
otherwise. -/
theorem iterate_stepKernel_apply (n : ℕ) (x y : Text A N) :
    DStoch.iterate p.stepKernel n x y =
      if Text.StepCondition n x y then ENNReal.ofReal (p.prob y x) else 0 := by
  induction n generalizing x with
  | zero =>
    rw [DStoch.iterate_zero, DStoch.id_apply, PMF.pure_apply]
    by_cases hy : y = x
    · subst hy
      simp [Text.stepCondition_zero_iff]
    · simp [Text.stepCondition_zero_iff, hy]
  | succ n ih =>
    rw [DStoch.iterate_succ, DStoch.comp_apply]
    by_cases hterm : x.IsTerminal
    · rw [p.stepKernel_of_isTerminal hterm, PMF.pure_bind, ih,
        Text.stepCondition_of_isTerminal hterm, Text.stepCondition_of_isTerminal hterm]
    obtain ⟨hx, hlen⟩ := Text.not_isTerminal_iff.1 hterm
    rw [p.stepKernel_of_not_isTerminal hx hlen, PMF.bind_map, PMF.bind_apply, tsum_fintype]
    simp only [Function.comp_apply, ih, Text.stepCondition_extend hx hlen]
    by_cases hex : ∃ c, x.extend c hx hlen ≤ y
    · exact p.sum_step_of_exists_extend hx hlen hex n
    · push Not at hex
      rw [Finset.sum_eq_zero fun c _ ↦ by rw [ite_eq_right fun h ↦ hex c h.1, mul_zero],
        ite_eq_right]
      rintro ⟨hxy, hl⟩
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · rcases hl with h | ⟨h, -⟩
        · omega
        · exact hterm h
      · exact hex _ (Text.extend_le_iff.2 ⟨hlt, rfl⟩)

/-- **Proposition 2.9 is Kleisli iteration.** Run the step kernel from `x` for `n` steps, with
`n` at least the room `N - |x|` left before the cutoff. The result is the paper's distribution
`π(- | x)` on the terminating states `T(x)` (`outputPMF`), seen as a distribution on all texts. -/
theorem iterate_stepKernel_eq_outputPMF (x : Text A N) {n : ℕ} (hn : N ≤ x.length + n) :
    DStoch.iterate p.stepKernel n x = (p.outputPMF x).map Subtype.val := by
  ext y
  rw [iterate_stepKernel_apply, PMF.map_apply]
  by_cases hy : y ∈ x.terminatingStates
  · -- Only the term at `y` itself survives in the pushforward.
    rw [ite_eq_left ((Text.stepCondition_iff_mem_terminatingStates hn).2 hy),
      tsum_eq_single ⟨y, hy⟩, ite_eq_left rfl]
    · rfl
    · intro b hb
      exact ite_eq_right fun e ↦ hb (Subtype.ext e.symm)
  · rw [ite_eq_right (mt (Text.stepCondition_iff_mem_terminatingStates hn).1 hy)]
    refine (tsum_eq_zero_iff.2 fun b ↦ ?_).symm
    exact ite_eq_right fun e ↦ hy (by rw [e]; exact b.property)

/-- **Proposition 2.9, the generated text.** `N` steps always suffice: the `N`-fold composite of
the step kernel sends every prompt `x` to its output distribution `π(- | x)`. -/
theorem iterate_stepKernel_cutoff (x : Text A N) :
    DStoch.iterate p.stepKernel N x = (p.outputPMF x).map Subtype.val :=
  p.iterate_stepKernel_eq_outputPMF x (Nat.le_add_left N x.length)

/-! ## Reaching a text: Proposition 2.16 -/

/-- **`π(y | x)` is a reachability probability.** The probability of growing `x` into `y` is the
probability that the generation chain started at `x` ever visits `y`. It can visit `y` only at
step `|y| - |x|`, where the probability is `π(y | x)`. -/
theorem reachProb_stepKernel (x y : Text A N) :
    DStoch.reachProb p.stepKernel x y = ENNReal.ofReal (p.prob y x) := by
  classical
  refine le_antisymm (iSup_le fun n ↦ ?_) ?_
  · rw [iterate_stepKernel_apply]
    split_ifs
    · exact le_rfl
    · exact zero_le
  · by_cases hxy : x ≤ y
    · have hlen := Text.length_le_length hxy
      have hcond : Text.StepCondition (y.length - x.length) x y := ⟨hxy, Or.inl (by omega)⟩
      calc ENNReal.ofReal (p.prob y x)
          = DStoch.iterate p.stepKernel (y.length - x.length) x y := by
            rw [iterate_stepKernel_apply, ite_eq_left hcond]
        _ ≤ DStoch.reachProb p.stepKernel x y := DStoch.iterate_apply_le_reachProb _ _ _ _
    · rw [p.prob_of_not_le hxy, ENNReal.ofReal_zero]
      exact zero_le

end LanguageModel

/-! ## Every kernel is a `[0, 1]`-category -/

/-- **A channel gives a `[0, 1]`-category** (Definition 2.14). For a channel `k : X ⟶ X` of
`DStoch`, the values of `X` with hom `x → y` the reachability probability of `y` from `x` form a
category enriched over `([0, 1], ≤, ·, 1)`. Identities hold because `x` reaches itself in zero
steps. Composition holds because a path through `y` is one way to reach `z`. -/
noncomputable def kernelCategory {X : DStoch.{u}} (k : X ⟶ X) : VCategory I X where
  hom x y := ⟨(DStoch.reachProb k x y).toReal, ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by
      rw [ENNReal.ofReal_one]; exact DStoch.reachProb_le_one k x y)⟩
  one_le_hom_self x := by
    change (1 : ℝ) ≤ (DStoch.reachProb k x x).toReal
    rw [DStoch.reachProb_self, ENNReal.toReal_one]
  hom_mul_hom_le x y z := by
    change (DStoch.reachProb k y z).toReal * (DStoch.reachProb k x y).toReal ≤
      (DStoch.reachProb k x z).toReal
    have hne : DStoch.reachProb k x z ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (DStoch.reachProb_le_one k x z)
    rw [← ENNReal.toReal_mul, mul_comm]
    exact ENNReal.toReal_mono hne (DStoch.reachProb_mul_le k x y z)

/-- Two enriched categories with the same hom-objects are equal: the remaining fields are
proofs. -/
theorem VCategory.ext_hom {V Obj : Type*} [CommMonoid V] [Preorder V] [IsOrderedMonoid V]
    {C D : VCategory V Obj} (h : C.hom = D.hom) : C = D := by
  cases C
  cases D
  cases h
  rfl

/-- **Proposition 2.16 is a property of the kernel.** The paper's `[0, 1]`-category `L` of a
language model, with `L(x, y) = π(y | x)`, is the category of reachability probabilities of its
step kernel. -/
theorem LanguageModel.unitIntervalCategory_eq_kernelCategory {A : Type u} [Fintype A]
    (p : LanguageModel A) {N : ℕ} :
    p.unitIntervalCategory = kernelCategory (X := DStoch.of (Text A N)) p.stepKernel := by
  refine VCategory.ext_hom (funext₂ fun x y ↦ Subtype.ext ?_)
  change p.prob y x = (DStoch.reachProb p.stepKernel x y).toReal
  rw [p.reachProb_stepKernel, ENNReal.toReal_ofReal (p.prob_nonneg y x)]

end TextMagnitude
