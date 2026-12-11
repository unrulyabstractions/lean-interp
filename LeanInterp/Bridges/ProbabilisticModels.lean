import LeanInterp.CompositionalAbstraction.Abstraction.Sharp
import LeanInterp.CompositionalAbstraction.Semantics.FStoch
import LeanInterp.ConstructiveAbstraction.Stochastic
import LeanInterp.TextMagnitude.GenerationKernel
import LeanInterp.TextMagnitude.ModelExamples

/-!
# Bridge: language models are Lorenz–Tull compositional models in `DStoch`

Lorenz and Tull (*Causal and Compositional Abstraction*, Sections 3 and 4) describe a model by
its components and the questions asked of it. Both are diagrams, read in a semantics category
such as the Markov category `DStoch` of discrete channels. Bradley and Vigneaux (*The magnitude
of categories of texts*, Section 2.2) describe a language model by its next-token
probabilities. This file puts the language model into Lorenz and Tull's framework.

* **The model.** The structure is the chain of token positions, with one component per step: the
  mechanism that writes the next token after reading the whole prefix. The language model
  interprets every step as its step kernel (`lmCompositionalModel`). That kernel is the network
  diagram of a causal mechanism: copy the prefix, draw the next token from it, append
  (`lmChainModel_sem_eq_mechanism`).
* **The difference.** Lorenz and Tull's causal models are formalized here in `Type`, where every
  morphism is a function. A language model with real randomness is not a function
  (`uniform_stepKernel_not_ofFun`), so it lives in `DStoch` only.
* **The queries.** "The probability of `y` given the prompt `x`" is the answer of the abstract
  query "continue for `n` steps", read off at `(x, y)` (`lmQueryModel_answer`). The query is the
  diagram of `n` steps, so these are abstract queries in the sense of Definition 9. Continuing to
  the cutoff gives Proposition 2.9's distribution on outputs (`lmQueryModel_generate`).
* **Coarsening.** A surjective coarsening `τ` of texts gives a downward abstraction (Definition
  15) to some high-level chain model with `τ` as abstraction map exactly when the step kernel is
  lumpable along `τ` (`exists_coarseningAbstraction_iff`). Coarsening by length and end flag is
  lumpable for a model whose next-symbol law ignores the prompt (`lengthClass_isLumpable`).
  Coarsening by the end flag alone is not lumpable for the uniform model
  (`uniform_finished_not_isLumpable`).

The last section relates Zhu et al.'s stochastic intervention (Remark 1) to Lorenz and Tull's
interventions.

* Lorenz and Tull answer a concrete Do-query `Do(S = s)` by plugging a sharp state `s` into the
  chosen input of the abstract query `Do(S)`. Plugging any state `σ` replaces the mechanism of `S`
  by `σ`, which their Section 3.2.2 allows (`plugState`, `plugState_sharp`).
* Zhu's micro model with its query `Do(X)` is such a model (`zhuDoModel`). Plugging the state of
  `do(X ∼ ρ_{X | p(X) = x̄})` gives the outcome distribution `σ ≫ Y`
  (`plugState_zhuDoModel`). Read through the aggregation `p`, it answers as the sharp macro
  intervention `do(X̄ := x̄)` (`plugState_zhuDoModel_aggregate`).
* **The difference.** The state is not sharp in general (`zhu_state_not_sharp`), so Zhu's
  stochastic intervention is not one of Lorenz and Tull's concrete Do-queries; it is the
  abstract query `Do(X)` with a random input.
-/

noncomputable section

namespace Bridges.ProbabilisticModels

open CategoryTheory MonoidalCategory ComonObj CompositionalAbstraction TextMagnitude
open scoped ENNReal

universe u

/-! ## The chain of token positions -/

/-- The **chain signature**: the structure of an autoregressive model as a Lorenz–Tull signature
(Definition 5). Its types are the positions `j : ℕ` of the chain. Its only components are the
steps `j → j + 1`: the mechanism that writes the token after position `j`. -/
def chainSignature : QuerySignature.{0, 0} where
  Ty := ℕ
  Query j k := PLift (k = j + 1)

/-- The step from position `j` to position `j + 1`. -/
def chainStep (j : ℕ) : chainSignature.Query j (j + 1) := PLift.up rfl

/-- The diagram of `n` consecutive steps from position `j`, a morphism `j → j + n` of the free
category on the chain signature. -/
def chainPath (j : ℕ) : (n : ℕ) → Quiver.Path (V := chainSignature.Vertices) j (j + n)
  | 0 => Quiver.Path.nil
  | n + 1 => (chainPath j n).cons (chainStep (j + n))

/-- A **stationary chain model** in `DStoch` (Definition 6): every position carries the object
`X`, and every step is the channel `k`. -/
def chainModel {X : LeanInterp.DStoch.{u}} (k : X ⟶ X) :
    QueryModel chainSignature LeanInterp.DStoch.{u} where
  obj _ := X
  sem _ := k

/-- The diagram of `n` steps means the channel run `n` times. -/
theorem chainModel_functor_map_chainPath {X : LeanInterp.DStoch.{u}} (k : X ⟶ X) (j n : ℕ) :
    (chainModel k).functor.map (X := j) (Y := j + n) (chainPath j n) =
      LeanInterp.DStoch.iterate k n := by
  induction n with
  | zero => exact Paths.lift_nil _ _
  | succ n ih =>
    -- The diagram of `n + 1` steps is `n` steps followed by one more (`Paths.lift_cons`).
    change (chainModel k).functor.map (X := j) (Y := j + n) (chainPath j n) ≫ k = _
    rw [ih, LeanInterp.DStoch.iterate_succ']
    rfl

/-! ## A language model as a compositional model -/

variable {A : Type u} [Fintype A] {N : ℕ}

/-- **A language model as a Lorenz–Tull compositional model** (Definition 7) in `DStoch`. The
structure category is the free category on the chain of positions. Every step is interpreted as
the model's generation step on texts. Every position carries all texts: the position counts steps
and does not constrain the length of the text. -/
def lmCompositionalModel (p : LanguageModel A) :
    CompositionalModel.{0, 0} LeanInterp.DStoch.{u} where
  Struct := chainSignature.Free
  interp := (chainModel (X := LeanInterp.DStoch.of (Text A N)) p.stepKernel).functor

/-- **Each step is a causal mechanism that reads the prefix.** The meaning of every step of the
chain is the network diagram "copy the prefix; draw the next symbol from the prefix's tokens;
append it". In Lorenz and Tull's terms the mechanism of each new token has the whole prefix as
its parents. -/
theorem lmChainModel_sem_eq_mechanism (p : LanguageModel A) {j k : ℕ}
    (q : chainSignature.Query j k) :
    (chainModel (X := LeanInterp.DStoch.of (Text A N)) p.stepKernel).sem q =
      Δ[LeanInterp.DStoch.of (Text A N)] ≫
        (𝟙 (LeanInterp.DStoch.of (Text A N)) ⊗ₘ (DStoch.ofFun Text.body ≫ p.nextKernel)) ≫
          DStoch.ofFun (fun r : Text A N × Option A ↦ r.1.appendSymbol r.2) :=
  p.stepKernel_eq_copy_mechanism

/-- **Generation is the diagram of the whole chain.** The compositional model sends the diagram
of `N` steps from the first position to Proposition 2.9's distribution on outputs. -/
theorem lmCompositionalModel_generate (p : LanguageModel A) (x : Text A N) :
    (lmCompositionalModel (N := N) p).interp.map (X := (0 : ℕ)) (Y := 0 + N) (chainPath 0 N) x =
      (p.outputPMF x).map Subtype.val := by
  change (chainModel (X := LeanInterp.DStoch.of (Text A N)) p.stepKernel).functor.map
    (chainPath 0 N) x = _
  rw [chainModel_functor_map_chainPath]
  exact p.iterate_stepKernel_cutoff x

/-! ## The difference: a language model is not a deterministic causal model -/

/-- The first step of the uniform model on `Bool` from the empty text `⊥` can write `true` and
can stop. -/
theorem uniform_stepKernel_root_support :
    (⟨[true], false, by decide⟩ : Text Bool 2) ∈
        ((LanguageModel.uniform Bool).stepKernel (N := 2) (Text.root (by decide))).support ∧
      (⟨[], true, by decide⟩ : Text Bool 2) ∈
        ((LanguageModel.uniform Bool).stepKernel (N := 2) (Text.root (by decide))).support := by
  have hpos (c : Option Bool) : c ∈ ((LanguageModel.uniform Bool).nextPMF []).support := by
    rw [PMF.mem_support_iff, LanguageModel.nextPMF_apply, LanguageModel.uniform_next,
      Fintype.card_bool]
    norm_num
  rw [(LanguageModel.uniform Bool).stepKernel_of_not_isTerminal rfl (by decide)]
  exact ⟨(PMF.mem_support_map_iff _ _ _).2 ⟨some true, hpos _, rfl⟩,
    (PMF.mem_support_map_iff _ _ _).2 ⟨none, hpos _, rfl⟩⟩

/-- **A language model need not be a function.** The step kernel of the uniform model on `Bool`
is not deterministic: from `⊥` it can write `true` and it can stop. So it is not of the form
`ofFun f`, and it is not a morphism of the deterministic semantics `Type` in which this
repository's Lorenz–Tull causal models (`Causal.OpenModel`) live. -/
theorem uniform_stepKernel_not_ofFun :
    ¬ ∃ f : Text Bool 2 → Text Bool 2,
      (LanguageModel.uniform Bool).stepKernel = DStoch.ofFun (X := .of (Text Bool 2)) f := by
  rintro ⟨f, hf⟩
  obtain ⟨htrue, hstop⟩ := uniform_stepKernel_root_support
  rw [hf, DStoch.ofFun_apply, PMF.mem_support_pure_iff] at htrue hstop
  have := htrue.trans hstop.symm
  simp [Text.ext_iff] at this

/-! ## Queries: the probability of a text given a prompt -/

/-- The query "continue for `n` steps": from position `j` to position `j + n`. -/
inductive Continuation : ℕ → ℕ → Type
  /-- Continue for `n` steps from position `j`. -/
  | steps (j n : ℕ) : Continuation j (j + n)

/-- The diagram of a continuation query: `n` consecutive steps. -/
def Continuation.toPath :
    {j k : ℕ} → Continuation j k → Quiver.Path (V := chainSignature.Vertices) j k
  | _, _, .steps j n => chainPath j n

/-- **The generation queries** (Definition 8): types are positions, and the queries are the
continuations. -/
def generationQueries : QuerySignature.{0, 0} where
  Ty := ℕ
  Query := Continuation

/-- **The language model with its generation queries** as an abstract query model (Definitions 8
and 9). Each continuation query is the diagram of its steps, and its answer is the meaning of
that diagram. -/
def lmQueryModel (p : LanguageModel A) : AbstractQueryModel.{0, 0, 0, 0} LeanInterp.DStoch.{u} where
  toCompositionalModel := lmCompositionalModel (N := N) p
  Q := generationQueries
  abs :=
    { obj := id
      map := fun q ↦ Continuation.toPath q }

/-- The answer to "continue for `n` steps" is the step kernel run `n` times. -/
theorem lmQueryModel_sem_steps (p : LanguageModel A) (j n : ℕ) :
    (lmQueryModel (N := N) p).toQueryModel.sem (Continuation.steps j n) =
      LeanInterp.DStoch.iterate p.stepKernel n :=
  chainModel_functor_map_chainPath _ j n

/-- **"The probability of `y` given the prompt `x`" is a Lorenz–Tull query.** Ask the model to
continue for `|y| - |x|` steps and read the answer at `(x, y)`. The result is `π(y | x)` whenever
`x` is a prefix of `y`. -/
theorem lmQueryModel_answer (p : LanguageModel A) (j : ℕ) {x y : Text A N} (hxy : x ≤ y) :
    (lmQueryModel (N := N) p).toQueryModel.sem (Continuation.steps j (y.length - x.length)) x y =
      ENNReal.ofReal (p.prob y x) := by
  classical
  have hlen := Text.length_le_length hxy
  rw [lmQueryModel_sem_steps]
  exact (p.iterate_stepKernel_apply _ x y).trans
    (ite_eq_left (⟨hxy, Or.inl (by omega)⟩ : Text.StepCondition _ x y))

/-- **Proposition 2.9 as a query.** Continuing for `N` steps answers with the distribution
`π(- | x)` on the terminating states of `x`. -/
theorem lmQueryModel_generate (p : LanguageModel A) (j : ℕ) (x : Text A N) :
    (lmQueryModel (N := N) p).toQueryModel.sem (Continuation.steps j N) x =
      (p.outputPMF x).map Subtype.val := by
  rw [lmQueryModel_sem_steps]
  exact p.iterate_stepKernel_cutoff x

/-! ## Coarsening texts -/

/-- **A coarsening as a downward abstraction** (Definition 15). A surjective map `τ` from texts
to a set `B`, and a high-level channel `h` on `B` with `stepKernel ≫ τ = τ ≫ h`, give a downward
abstraction from the language model's chain model to the chain model of `h`: the positions and
the steps are kept, and `τ` reads every text as its coarse value. -/
def coarseningAbstraction (p : LanguageModel A) {B : LeanInterp.DStoch.{u}}
    (τ : Text A N → B) (hτ : Function.Surjective τ) (h : B ⟶ B)
    (hcomm : p.stepKernel ≫ DStoch.ofFun τ = DStoch.ofFun τ ≫ h) :
    DownwardAbstraction (chainModel (X := LeanInterp.DStoch.of (Text A N)) p.stepKernel)
      (chainModel h) where
  typeMap := id
  tau _ := DStoch.ofFun τ
  tau_epi _ := (DStoch.epi_ofFun_iff τ).2 hτ
  tau_deterministic _ := LeanInterp.DStoch.deterministic_ofFun τ
  queryMap q := q
  consistent _ := hcomm

/-- **Coarsening gives an abstraction exactly when it is lumpable.** For a surjective coarsening
`τ` of texts, some high-level chain model admits a downward abstraction from the language model
with `τ` as abstraction map at every position exactly when the step kernel is lumpable along `τ`:
two texts with the same coarse value have the same distribution of next coarse values. The
high-level step is then unique (`LeanInterp.DStoch.coarse_unique`). -/
theorem exists_coarseningAbstraction_iff (p : LanguageModel A) {B : LeanInterp.DStoch.{u}}
    (τ : Text A N → B) (hτ : Function.Surjective τ) :
    (∃ h : B ⟶ B, ∃ D : DownwardAbstraction
        (chainModel (X := LeanInterp.DStoch.of (Text A N)) p.stepKernel) (chainModel h),
        ∀ j, D.tau j = DStoch.ofFun τ) ↔
      DStoch.IsLumpable p.stepKernel τ τ := by
  rw [← DStoch.exists_coarse_iff_isLumpable _ _ hτ]
  constructor
  · rintro ⟨h, D, hD⟩
    refine ⟨h, ?_⟩
    have hcons := D.consistent (chainStep 0)
    unfold TypeAlignment.Consistent at hcons
    have h0 : D.tau (0 : ℕ) = DStoch.ofFun τ := hD (0 : ℕ)
    have h1 : D.tau ((0 : ℕ) + 1) = DStoch.ofFun τ := hD (1 : ℕ)
    rw [h0, h1] at hcons
    exact hcons
  · rintro ⟨h, hcomm⟩
    exact ⟨h, coarseningAbstraction p τ hτ h hcomm, fun _ ↦ rfl⟩

/-- The coarse class of a text: its length and whether it has ended. -/
def lengthClass (x : Text A N) : ℕ × Bool := (x.length, x.finished)

omit [Fintype A] in
/-- Two texts in the same class are both terminal or both not. -/
theorem isTerminal_iff_of_lengthClass_eq {x x' : Text A N} (h : lengthClass x = lengthClass x') :
    x.IsTerminal ↔ x'.IsTerminal := by
  simp only [lengthClass, Prod.mk.injEq] at h
  simp only [Text.IsTerminal, h.1, h.2]

omit [Fintype A] in
/-- The class of a child: one symbol longer, and ended exactly when the new symbol is `†`. -/
theorem lengthClass_extend {x : Text A N} (hx : x.finished = false) (hlen : x.length < N)
    (c : Option A) : lengthClass (x.extend c hx hlen) = (x.length + 1, c.isNone) :=
  Prod.ext (Text.extend_length c) rfl

/-- **A lumpable coarsening.** If the model's next-symbol law does not depend on the prompt, its
step kernel is lumpable along the coarsening of a text to its length and end flag, taken onto the
set of classes that occur. -/
theorem lengthClass_isLumpable {Tok : Type} [Fintype Tok] (p : LanguageModel Tok)
    (hctx : ∀ a b : List Tok, p.next a = p.next b) :
    DStoch.IsLumpable (Y := .of (Text Tok N))
      (X' := .of (Set.range (lengthClass (A := Tok) (N := N))))
      (Y' := .of (Set.range (lengthClass (A := Tok) (N := N)))) p.stepKernel
      (Set.rangeFactorization lengthClass) (Set.rangeFactorization lengthClass) := by
  intro x x' hxx
  have hcls : lengthClass x = lengthClass x' := congrArg Subtype.val hxx
  by_cases hterm : x.IsTerminal
  · have hterm' := (isTerminal_iff_of_lengthClass_eq hcls).1 hterm
    rw [p.stepKernel_of_isTerminal hterm, p.stepKernel_of_isTerminal hterm', PMF.pure_map,
      PMF.pure_map, hxx]
  · have hterm' : ¬ x'.IsTerminal := mt (isTerminal_iff_of_lengthClass_eq hcls).2 hterm
    obtain ⟨hx, hlen⟩ := Text.not_isTerminal_iff.1 hterm
    obtain ⟨hx', hlen'⟩ := Text.not_isTerminal_iff.1 hterm'
    have hlenx : x.length = x'.length := congrArg Prod.fst hcls
    have hnext : p.nextPMF x.body = p.nextPMF x'.body := by
      ext c
      rw [LanguageModel.nextPMF_apply, LanguageModel.nextPMF_apply, hctx x.body x'.body]
    rw [p.stepKernel_of_not_isTerminal hx hlen, p.stepKernel_of_not_isTerminal hx' hlen',
      PMF.map_comp, PMF.map_comp, hnext]
    congr 1
    funext c
    exact Subtype.ext (by
      simp only [Function.comp_apply, Set.subtypeVal_rangeFactorization, lengthClass_extend, hlenx])

/-- **Sanity check, lumpable.** The uniform model ignores its prompt, so the coarsening by length
and end flag gives a downward abstraction. The coarsening is genuine: it merges the two
different texts `⊥ true` and `⊥ false`. -/
theorem uniform_lengthClass_abstraction :
    (∃ h, ∃ D : DownwardAbstraction
        (chainModel (X := LeanInterp.DStoch.of (Text Bool 2))
          (LanguageModel.uniform Bool).stepKernel)
        (chainModel (X := .of (Set.range (lengthClass (A := Bool) (N := 2)))) h),
        ∀ j, D.tau j = DStoch.ofFun (Set.rangeFactorization lengthClass)) ∧
      Set.rangeFactorization lengthClass (⟨[true], false, by decide⟩ : Text Bool 2) =
        Set.rangeFactorization lengthClass (⟨[false], false, by decide⟩ : Text Bool 2) := by
  refine ⟨(exists_coarseningAbstraction_iff _ _ Set.rangeFactorization_surjective).2
    (lengthClass_isLumpable _ fun _ _ ↦ rfl), rfl⟩

/-- **No lumpable coarsening by the end flag.** For the uniform model on `Bool` with cutoff `2`,
coarsening a text to whether it has ended is not lumpable. The texts `⊥` and `⊥ true` have both
not ended, but `⊥` can end at the next step while `⊥ true` has reached the cutoff and stays. So
no high-level chain model admits a downward abstraction with this coarsening. -/
theorem uniform_finished_not_isLumpable :
    ¬ DStoch.IsLumpable (X' := .of Bool) (Y' := .of Bool)
      ((LanguageModel.uniform Bool).stepKernel (N := 2)) Text.finished Text.finished := by
  intro hl
  have heq := hl (Text.root (by decide)) ⟨[true], false, by decide⟩ rfl
  have hroot : true ∈ (((LanguageModel.uniform Bool).stepKernel (N := 2)
      (Text.root (by decide))).map Text.finished).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨_, uniform_stepKernel_root_support.2, rfl⟩
  have hcut : ((LanguageModel.uniform Bool).stepKernel (N := 2)
      ⟨[true], false, by decide⟩).map Text.finished = PMF.pure false := by
    rw [LanguageModel.stepKernel_of_isTerminal _ (Or.inr rfl), PMF.pure_map]
  rw [heq, hcut, PMF.mem_support_pure_iff] at hroot
  exact Bool.noConfusion hroot

/-! ## Zhu et al.'s stochastic intervention as a Lorenz–Tull intervention by a state -/

section Zhu

open ConstructiveAbstraction ConstructiveAbstraction.Stochastic

universe w₁ w₂

/-- **Plugging a state into the chosen input** of a query. Lorenz and Tull answer the concrete
query `Do(S = s)` by plugging a sharp state `s` into the chosen input `S` of the abstract query
`Do(S)`: `⟦Do(S = s)⟧ = ⟦Do(S)⟧ ∘ (id ⊗ s)` (Section 3.2.3). The same diagram with any state `σ`
replaces the mechanism of `S` by the state `σ`. Section 3.2.2 allows such new mechanisms, so this
is an intervention in their sense, with a random value. -/
def plugState {Q : ParamQuerySignature.{w₁, w₂}} (Mq : ParamQueryModel Q LeanInterp.DStoch.{u})
    {X Z Y : Q.Ty} (q : Q.Query X Z Y) (σ : 𝟙_ LeanInterp.DStoch ⟶ Mq.obj Z) :
    Mq.obj X ⟶ Mq.obj Y :=
  (ρ_ _).inv ≫ (_ ◁ σ) ≫ Mq.sem q

/-- With a sharp state, plugging is Lorenz and Tull's concrete query `Do(S = s)`. -/
theorem plugState_sharp {Q : ParamQuerySignature.{w₁, w₂}}
    (Mq : ParamQueryModel Q LeanInterp.DStoch.{u}) {X Z Y : Q.Ty} (q : Q.Query X Z Y)
    (s : SharpState (Mq.obj Z)) :
    plugState Mq q s.state = Mq.sharpModel.sem (X := X) (Y := Y) ⟨Z, q, s⟩ := rfl

/-- **The answer averages over the state.** Plugging `σ` draws `z` from `σ` and answers the query
at `(x, z)`. -/
theorem plugState_apply {Q : ParamQuerySignature.{w₁, w₂}}
    (Mq : ParamQueryModel Q LeanInterp.DStoch.{u}) {X Z Y : Q.Ty} (q : Q.Query X Z Y)
    (σ : 𝟙_ LeanInterp.DStoch ⟶ Mq.obj Z) (x : Mq.obj X) :
    plugState Mq q σ x = (σ PUnit.unit).bind fun z ↦ Mq.sem q (x, z) := by
  simp only [plugState, DStoch.comp_apply, DStoch.rightUnitor_inv_apply, PMF.pure_bind,
    DStoch.whiskerLeft_apply, PMF.bind_bind]

/-- The types of Zhu's do-query: no ordinary input, the micro state as the chosen input, and the
outcome. -/
inductive DoType
  /-- No ordinary input. -/
  | noInput
  /-- The micro state `X`, the chosen input of `Do(X)`. -/
  | micro
  /-- The outcome. -/
  | outcome

/-- The one abstract query `Do(X)`: no ordinary input, chosen input `X`, output the outcome. -/
inductive DoQuery : DoType → DoType → DoType → Type
  /-- The abstract query `Do(X)`. -/
  | doMicro : DoQuery .noInput .micro .outcome

/-- The signature with chosen inputs that holds Zhu's query `Do(X)`. -/
def doSignature : ParamQuerySignature.{0, 0} := ⟨DoType, DoQuery⟩

/-- Under the hard intervention `do(X := x)`, the only solution is `x`, whatever the noise. -/
theorem solution_doIntervention {X N : Type*} [Nonempty X] (M : SCM X N) (x : X) (n : N) :
    (M.intervene (doIntervention x)).solution n = x :=
  (SCM.eq_solution_of_subsingleton (fun _ _ ha hb ↦ ha.trans hb.symm)
    ((M.isSolution_doIntervention x n x).2 rfl)).symm

/-- **Zhu's micro model as a Lorenz–Tull model of `Do(X)`.** For an SCM `M`, a noise value `n`
and an outcome readout `Y`, the query `Do(X)` takes a micro state `x` in its chosen input, solves
the model under the hard intervention `do(X := x)`, and reads the outcome `Y`. -/
def zhuDoModel {X N O : Type u} [Nonempty X] (M : SCM X N) (n : N) (Y : X → O) :
    ParamQueryModel doSignature LeanInterp.DStoch.{u} where
  obj
    | .noInput => 𝟙_ LeanInterp.DStoch
    | .micro => LeanInterp.DStoch.of X
    | .outcome => LeanInterp.DStoch.of O
  sem
    | .doMicro => DStoch.ofFun fun r : PUnit × X ↦ Y ((M.intervene (doIntervention r.2)).solution n)

variable {X Xbar N O : Type u} [Nonempty X] {ρ : PMF X} {p : X → Xbar} {xbar : Xbar}

/-- **Zhu's stochastic intervention is a Lorenz–Tull intervention by a state.** Plug the state of
`do(X ∼ ρ_{X | p(X) = x̄})` into the chosen input of `Do(X)`. The answer is the composite of the
state with the outcome readout: the distribution of `Y` under the stochastic intervention. -/
theorem plugState_zhuDoModel (M : SCM X N) (n : N) (Y : X → O) (h : Reachable ρ p xbar) :
    plugState (zhuDoModel M n Y) DoQuery.doMicro (interventionState h) PUnit.unit =
      (interventionState h ≫ DStoch.ofFun Y) PUnit.unit := by
  refine (plugState_apply _ _ _ _).trans ?_
  change (stochasticIntervention ρ p xbar h).bind
      (fun x ↦ PMF.pure (Y ((M.intervene (doIntervention x)).solution n))) =
    (stochasticIntervention ρ p xbar h).bind fun x ↦ PMF.pure (Y x)
  simp only [solution_doIntervention]

/-- **The macro reading is sharp.** With the aggregation `p` as readout, the stochastic
intervention answers `Do(X)` with the point mass at `x̄`: the answer of the sharp macro
intervention `do(X̄ := x̄)`. -/
theorem plugState_zhuDoModel_aggregate (M : SCM X N) (n : N) (h : Reachable ρ p xbar) :
    plugState (zhuDoModel M n p) DoQuery.doMicro (interventionState h) PUnit.unit =
      PMF.pure xbar := by
  rw [plugState_zhuDoModel, interventionState_comp_aggregate]
  rfl

/-- **Sanity check.** In Zhu's three-state example, the aggregate reading of the stochastic
intervention is the point mass at `true` for every SCM and noise value. -/
theorem plugState_zhuDoModel_sixthThirdHalf {N : Type} (M : SCM (Fin 3) N) (n : N) :
    plugState (zhuDoModel M n notTwo) DoQuery.doMicro (interventionState sixthThirdHalf_reachable)
      PUnit.unit = PMF.pure true :=
  plugState_zhuDoModel_aggregate M n sixthThirdHalf_reachable

/-- **The difference: the state need not be sharp.** In Zhu's three-state example no sharp state
of the micro space is the stochastic intervention. So it is not one of Lorenz and Tull's concrete
Do-queries `Do(X = x)`; it is their abstract query `Do(X)` with a random input. -/
theorem zhu_state_not_sharp :
    ¬ ∃ s : SharpState (LeanInterp.DStoch.of (Fin 3)),
      s.state = interventionState sixthThirdHalf_reachable := by
  rintro ⟨s, hs⟩
  have := s.deterministic
  rw [hs] at this
  exact not_deterministic_interventionState_sixthThirdHalf this

end Zhu

end Bridges.ProbabilisticModels
