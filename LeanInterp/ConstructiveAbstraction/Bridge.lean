import LeanInterp.ConstructiveAbstraction.Examples.Retail
import LeanInterp.CausalAbstraction.Approximate
import LeanInterp.CompositionalAbstraction.Causal.Constructive

/-!
# Bridges to Geiger et al. and to Lorenz and Tull

This file compares the paper's notions with the two formalizations already in the library.

**The objects differ in one main way.** Geiger et al.'s causal models
(`CausalAbstraction.CausalModel`) have no exogenous noise: a model is a family of mechanisms and
its solutions are fixed points. Zhu, Garrido Mejia and Janzing (ZGJ) carry a noise value `n`. We
connect the two by **freezing the noise**: for each `n`, the ZGJ model `M` gives a Geiger model
`M.atNoise n` whose mechanism is `f(·, n)`. The state space must then be a space of total
settings `∀ X, Val X`, as Geiger's are; a product space is exactly what Definition 1 asks for.

**Interventions.** A ZGJ intervention `i` post-composes the mechanism. In Geiger's language it is
the interventional `postCompose i` (their Definition 11 in the general form of Remark 13).

* `hard_eq_postCompose`: Geiger's hard interventions are post-compositions with an overwrite.
* `postCompose_pointwise_eq_ofFamily`: a coordinatewise `i` is one of Geiger's Definition 11
  interventionals, given variable by variable.
* `postCompose_apply_eq_soft`, `postCompose_not_soft`: for one fixed model, post-composition is a
  soft intervention (Definition 10) with replacement mechanism `i ∘ f`, as the paper says after its
  Definition 2. As a map on mechanisms it is not a soft intervention in general, because it reads
  the old mechanism.

**Causal consistency is Equation (3) at every noise value.**

* `consistent_iff_solutionsCorrespond`: for an implementation `i` of `ī`, criterion 2 of
  Definition 5 at the noise `n` holds exactly when Geiger's Equation (3) holds for the frozen
  models, with `τ = p` and `ω(i) = ī`. The macro model is frozen at the macro noise
  `q(s(n), n)`, so the high-level model depends on the low-level noise.
* `solutionsCorrespond_of_factorization`: so Theorem 4 yields Geiger's commuting square for every
  implementation and every noise value.

**Ill-defined macro interventions obstruct exact transformation.** Geiger's `ω` sends a low-level
intervention to one high-level intervention. If two micro interventions realize the same macro
intervention but reach different macro states, no high-level Geiger model can make both squares
commute (`no_common_square_of_ne`). The retail example without macro noise is an instance
(`Retail.no_geiger_square_without_noise`). This is the precise sense in which ZGJ's
well-definedness is a precondition of Geiger's exact transformation.

**Lorenz and Tull.** Their constructive abstraction (Definition 24) fixes the low-level inputs and
reads the high-level inputs as `τ` of the low-level ones. In ZGJ terms the inputs play the noise,
and the high-level noise depends on the low-level noise alone. A macro noise of that kind is
preserved by every intervention (`isImplementation_of_noiseOnly`). L-T constructive abstraction
then forces ZGJ well-definedness of macro Do-interventions: two cell settings with the same
abstraction give the same abstracted outputs (`IsConstructive.macroEffect_wellDefined`), and a
model with ambiguous Do-interventions has no L-T constructive abstraction at all
(`not_isConstructive_of_ambiguous`). ZGJ go further: their macro noise may depend on the micro
state, which L-T's and Geiger's high-level inputs cannot.
-/

namespace ConstructiveAbstraction

namespace Bridge

open CausalAbstraction

universe u v u' v' w w'

/-! ## Interventions as Geiger interventionals -/

section Interventions

variable {V : Type u} {Val : V → Type v}

/-- The ZGJ intervention `i` (Definition 2) as a Geiger interventional: every mechanism is
replaced by the corresponding coordinate of `i` applied to the old update. -/
def postCompose (i : TotalSetting Val → TotalSetting Val) : Interventional Val :=
  ⟨fun F X v ↦ i (fun Y ↦ F Y v) X⟩

/-- Geiger's hard intervention with syntax `x` (their Definition 9) is the ZGJ intervention that
overwrites the fixed variables: a do-intervention on those variables. -/
theorem hard_eq_postCompose (x : PartialSetting Val) : hard x = postCompose x.overwrite := by
  ext F X v
  simp only [hard, postCompose, PartialSetting.overwrite]
  cases x X <;> rfl

/-- A coordinatewise ZGJ intervention `v ↦ (X ↦ iₓ(v X))` is the Geiger interventional given
variable by variable that post-composes each mechanism with `iₓ` (their Definition 11). -/
theorem postCompose_pointwise_eq_ofFamily (i : ∀ X, Val X → Val X) :
    postCompose (fun v X ↦ i X (v X)) = ofFamily (fun X ↦ some fun f w ↦ i X (f w)) := by
  ext F X v
  rfl

/-- For one fixed model, the ZGJ intervention is the soft intervention (Geiger's Definition 10)
whose replacement mechanisms are `i ∘ f`, as the paper says after Definition 2. -/
theorem postCompose_apply_eq_soft (i : TotalSetting Val → TotalSetting Val) (F : Mechanisms Val) :
    (postCompose i).apply F = (soft fun X ↦ some fun v ↦ i (fun Y ↦ F Y v) X).apply F := by
  ext X v
  rfl

/-- As a map on mechanisms, a ZGJ intervention need not be a soft intervention. On one Boolean
variable, post-composing with negation reads the old mechanism, while a soft intervention either
ignores it or keeps it. This is Geiger's Remark 22 example. -/
theorem postCompose_not_soft :
    ∀ I : SoftSyntax (fun _ : Unit ↦ Bool), postCompose (fun v X ↦ !(v X)) ≠ soft I := by
  intro I h
  have key := fun F : Mechanisms (fun _ : Unit ↦ Bool) ↦
    congrFun (congrArg (fun J : Interventional _ ↦ J.apply F ()) h) fun _ ↦ true
  have hT := key fun _ _ ↦ true
  have hF := key fun _ _ ↦ false
  simp only [postCompose, soft] at hT hF
  cases hI : I () with
  | none => rw [hI] at hT; simp at hT
  | some g =>
    rw [hI] at hT hF
    simp only [Bool.not_true, Option.getD_some, Bool.false_eq, Bool.not_false, Bool.true_eq]
      at hT hF
    rw [hT] at hF
    exact Bool.false_ne_true hF

end Interventions

/-! ## Frozen noise -/

section Frozen

variable {V : Type u} {Val : V → Type v} {N : Type w}

/-- The Geiger causal model obtained from a ZGJ model by **freezing the noise** at `n`: the
mechanism of the variable `X` is the `X` coordinate of `f(·, n)`. -/
def atNoise (M : SCM (TotalSetting Val) N) (n : N) : CausalModel Val :=
  ⟨fun X v ↦ M.mechanism v n X⟩

variable (M : SCM (TotalSetting Val) N)

/-- Freezing commutes with intervening: the Geiger intervention `postCompose i` on the frozen model
is the frozen ZGJ intervened model. -/
theorem atNoise_intervene (n : N) (i : TotalSetting Val → TotalSetting Val) :
    (atNoise M n).intervene (postCompose i) = atNoise (M.intervene i) n :=
  rfl

/-- The solutions of the frozen model are the solutions of the ZGJ structural equation. -/
theorem mem_solutions_atNoise (n : N) (v : TotalSetting Val) :
    v ∈ (atNoise M n).solutions ↔ M.IsSolution n v := by
  rw [CausalModel.mem_solutions, SCM.IsSolution, funext_iff]
  rfl

/-- Under Assumption 1, the frozen model has exactly one solution. -/
theorem existsUnique_atNoise (h : M.UniquelySolvable) (n : N) :
    ∃! v, v ∈ (atNoise M n).solutions := by
  simpa only [mem_solutions_atNoise] using h n

/-- Under Assumption 1, Geiger's `Solve` of the frozen model is the ZGJ solution `s(n)`. -/
theorem solve_atNoise [∀ X, Nonempty (Val X)] (h : M.UniquelySolvable) (n : N) :
    (atNoise M n).solve = M.solution n :=
  (atNoise M n).solve_eq (existsUnique_atNoise M h n)
    ((mem_solutions_atNoise M n _).2 (SCM.solution_isSolution h n))

end Frozen

/-! ## Causal consistency is Equation (3) -/

section Consistency

variable {V : Type u} {Val : V → Type v} {V' : Type u'} {Val' : V' → Type v'} {N : Type w}
  {N' : Type w'} [∀ X, Nonempty (Val X)] [∀ X, Nonempty (Val' X)]
  {M : SCM (TotalSetting Val) N} {Mbar : SCM (TotalSetting Val') N'}
  {p : TotalSetting Val → TotalSetting Val'} {q : TotalSetting Val → N → N'}
  {ibar : TotalSetting Val' → TotalSetting Val'} {i : TotalSetting Val → TotalSetting Val}

/-- **Criterion 2 of Definition 5 is Geiger's Equation (3).** Let `i` implement `ī`, and let the
intervened macro equation have exactly one solution at the macro noise `n̄ = q(s(n), n)`. Then
`p(s⁽ⁱ⁾(n)) = s̄⁽ⁱ̄⁾(n̄)` holds exactly when the Geiger square commutes: with `τ = p`, the frozen
micro model under `postCompose i` and the frozen macro model at `n̄` under `postCompose ī` satisfy
`SolutionsCorrespond`. -/
theorem consistent_iff_solutionsCorrespond (hi : IsImplementation M p q ibar i) (n : N)
    (hbar : (Mbar.intervene ibar).UniquelySolvable) :
    p ((M.intervene i).solution n) = (Mbar.intervene ibar).solution (q (M.solution n) n) ↔
      SolutionsCorrespond (fun v ↦ some (p v)) (atNoise M n) (postCompose i)
        (atNoise Mbar (q (M.solution n) n)) (postCompose ibar) := by
  rw [solutionsCorrespond_iff_of_unique, atNoise_intervene, atNoise_intervene,
    solve_atNoise _ hi.solvable, solve_atNoise _ hbar, Option.some_inj]
  · rw [atNoise_intervene]; exact existsUnique_atNoise _ hi.solvable n
  · rw [atNoise_intervene]; exact existsUnique_atNoise _ hbar _

/-- **Theorem 4 gives Geiger's commuting square.** Under Equation (4), if `i` implements `ī` and
the intervened macro equation has exactly one solution at every macro noise, then at every noise
value the frozen models satisfy Geiger's Equation (3) for `τ = p` and `ω(i) = ī`. -/
theorem solutionsCorrespond_of_factorization (hfac : MacroFactorization M p q Mbar)
    (hi : IsImplementation M p q ibar i) (hbar : (Mbar.intervene ibar).UniquelySolvable)
    (n : N) :
    SolutionsCorrespond (fun v ↦ some (p v)) (atNoise M n) (postCompose i)
      (atNoise Mbar (q (M.solution n) n)) (postCompose ibar) :=
  (consistent_iff_solutionsCorrespond hi n hbar).1
    (macroEffect_eq_macroSolution hfac hi n fun _ _ hx hy ↦ (hbar _).unique hx hy)

omit [∀ X, Nonempty (Val X)] [∀ X, Nonempty (Val' X)] in
/-- Two low-level interventionals with unique solutions that commute with the same high-level
interventional, under the same `τ`, have the same translated solution. -/
theorem tau_solve_eq_of_common_square {L : CausalModel Val} {H : CausalModel Val'}
    {τ : TotalSetting Val → Option (TotalSetting Val')} {I₁ I₂ : Interventional Val}
    {I' : Interventional Val'} (h₁ : SolutionsCorrespond τ L I₁ H I')
    (h₂ : SolutionsCorrespond τ L I₂ H I') {v₁ v₂ : TotalSetting Val}
    (hv₁ : (L.intervene I₁).solutions = {v₁}) (hv₂ : (L.intervene I₂).solutions = {v₂}) :
    τ v₁ = τ v₂ := by
  unfold SolutionsCorrespond at h₁ h₂
  rw [hv₁, Set.image_singleton] at h₁
  rw [hv₂, Set.image_singleton, ← h₁] at h₂
  exact (Set.singleton_eq_singleton_iff.1 h₂).symm

omit [∀ X, Nonempty (Val' X)] in
/-- **Ill-defined macro interventions obstruct exact transformation.** Let `i₁` and `i₂` be micro
interventions with unique solutions that reach different macro states at the noise `n`. Then no
high-level Geiger model `H` and no high-level interventional `I'` make both of Geiger's squares
commute with `τ = p`. So any `ω` that sends both to the same macro intervention fails Equation (3),
whatever the high-level model. -/
theorem no_common_square_of_ne {i₁ i₂ : TotalSetting Val → TotalSetting Val}
    (h₁ : (M.intervene i₁).UniquelySolvable) (h₂ : (M.intervene i₂).UniquelySolvable) (n : N)
    (hne : p ((M.intervene i₁).solution n) ≠ p ((M.intervene i₂).solution n))
    (H : CausalModel Val') (I' : Interventional Val') :
    ¬ (SolutionsCorrespond (fun v ↦ some (p v)) (atNoise M n) (postCompose i₁) H I' ∧
      SolutionsCorrespond (fun v ↦ some (p v)) (atNoise M n) (postCompose i₂) H I') := by
  rintro ⟨hc₁, hc₂⟩
  have singleton : ∀ {j : TotalSetting Val → TotalSetting Val},
      (M.intervene j).UniquelySolvable →
        ((atNoise M n).intervene (postCompose j)).solutions = {(M.intervene j).solution n} := by
    intro j hj
    ext v
    rw [atNoise_intervene, mem_solutions_atNoise, Set.mem_singleton_iff]
    exact ⟨SCM.eq_solution hj, fun hv ↦ hv ▸ SCM.solution_isSolution hj n⟩
  exact hne (Option.some_injective _
    (tau_solve_eq_of_common_square hc₁ hc₂ (singleton h₁) (singleton h₂)))

end Consistency

/-! ## The retail example in Geiger's language -/

namespace Retail

open Examples.Retail Linear

/-- **Without macro noise, no Geiger model abstracts the retail example.** Selling one more unit of
product 1 and selling one more unit of product 2 both raise category sales by one. For any
high-level Geiger model `H` over `(X̄, Ȳ)` and any high-level interventional `I'`, Equation (3)
with `τ = P` fails for at least one of them, at every noise value. -/
theorem no_geiger_square_without_noise (n : Micro) (H : CausalModel fun _ : Fin 2 ↦ ℝ)
    (I' : Interventional fun _ : Fin 2 ↦ ℝ) :
    ¬ (SolutionsCorrespond (fun v ↦ some (aggregation v)) (atNoise (linearSCM microMap) n)
          (postCompose (shiftIntervention ![1, 0, 0])) H I' ∧
        SolutionsCorrespond (fun v ↦ some (aggregation v)) (atNoise (linearSCM microMap) n)
          (postCompose (shiftIntervention ![0, 1, 0])) H I') :=
  no_common_square_of_ne (uniquelySolvable_shift micro_bijective _)
    (uniquelySolvable_shift micro_bijective _) n (productOne_productTwo_differ n) H I'

/-- **With the macro noise, every implementation gives a Geiger square.** In the retail example,
every implementation of "raise category sales by one" commutes with the macro shift in Geiger's
sense, at every noise value, for the frozen macro model `x̄ = Ā x̄ + n̄` at `n̄ = q(s(n), n)`. -/
theorem geiger_square_with_noise {i : Micro → Micro}
    (hi : IsImplementation (linearSCM microMap) aggregation
      (macroNoise microMap aggregation macroMap) raiseSales i) (n : Micro) :
    SolutionsCorrespond (fun v ↦ some (aggregation v)) (atNoise (linearSCM microMap) n)
      (postCompose i)
      (atNoise (linearSCM macroMap) (macroNoise microMap aggregation macroMap
        ((linearSCM microMap).solution n) n))
      (postCompose raiseSales) := by
  refine solutionsCorrespond_of_factorization linear_factorization hi ?_ n
  intro nbar
  obtain ⟨x, hx⟩ := (identityMinus_bijective_of_comp_self fun x ↦ by
    rw [macroMap_apply, macroMap_apply]; ext j; fin_cases j <;> simp).2 (nbar + ![1, 0])
  refine ⟨x, ?_, fun y hy ↦ macro_injective ?_⟩
  · change x = macroMap x + nbar + ![1, 0]
    rw [identityMinus_apply] at hx
    rw [add_assoc, ← hx]; abel
  · rw [hx]; exact identityMinus_eq_of_isSolution hy

end Retail

/-! ## Lorenz and Tull -/

section NoiseOnly

variable {X : Type u} {N : Type v} {Xbar : Type u'} {Nbar : Type v'} [Nonempty X]
  {M : SCM X N} {p : X → Xbar} {r : N → Nbar} {ibar : Xbar → Xbar} {i : X → X}

/-- **A macro noise that reads only the micro noise is preserved by every intervention.** This is
the situation of Lorenz and Tull and of Geiger et al., where the high-level inputs are the
abstraction `τ` of the low-level inputs. Then an implementation is any solvable micro
intervention that attains the macro target. ZGJ's macro noise may also read the micro state, and
then noise preservation is a real constraint. -/
theorem isImplementation_of_noiseOnly (hsolv : (M.intervene i).UniquelySolvable)
    (htarget : ∀ x, p (i x) = ibar (p x)) :
    IsImplementation M p (fun _ n ↦ r n) ibar i :=
  ⟨hsolv, htarget, fun _ ↦ rfl⟩

end NoiseOnly

section LorenzTull

open CompositionalAbstraction.Causal

variable {VL : Type u} {ValL : VL → Type v} {VH : Type u'} {ValH : VH → Type v'}
  [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)] {L : OpenModel ValL} {H : OpenModel ValH}
  {A : VariableAlignment L H}

/-- **L-T constructive abstraction makes macro Do-interventions well-defined.** Fix the low-level
inputs `i` (the ZGJ noise) and a set `S` of high-level non-inputs. Two low-level Do-interventions
`Do(π(S) = s)` and `Do(π(S) = s')` with the same abstraction `τ(s) = τ(s')` realize the same
macro Do-intervention. If `H` is an L-T constructive abstraction of `L` (Definition 24), they give
the same abstracted outputs. This is ZGJ's Definition 4 for these implementations. -/
theorem IsConstructive.macroEffect_wellDefined (h : A.IsConstructive) {S : Set VH}
    (hS : S ⊆ H.inputsᶜ) (i : Setting ValL (A.cellSet H.inputs))
    {s s' : Setting ValL (A.cellSet S)} (hss : A.tauSet S s = A.tauSet S s') :
    A.tauSet H.outputs
        (L.doChannel (A.cellSet H.inputs) (A.cellSet S) (A.cellSet H.outputs) (i, s)) =
      A.tauSet H.outputs
        (L.doChannel (A.cellSet H.inputs) (A.cellSet S) (A.cellSet H.outputs) (i, s')) := by
  rw [h.commutes S hS i s, h.commutes S hS i s', hss]

/-- **Ambiguous Do-interventions rule out L-T constructive abstraction.** If two low-level
Do-interventions on the cells of `S` with the same abstraction lead to different abstracted
outputs, then no high-level open model `H` with this alignment is an L-T constructive abstraction
of `L`. This is the L-T form of ZGJ's observation that ill-defined macro interventions block any
consistent macro model. -/
theorem not_isConstructive_of_ambiguous {S : Set VH} (hS : S ⊆ H.inputsᶜ)
    (i : Setting ValL (A.cellSet H.inputs)) {s s' : Setting ValL (A.cellSet S)}
    (hss : A.tauSet S s = A.tauSet S s')
    (hne : A.tauSet H.outputs
        (L.doChannel (A.cellSet H.inputs) (A.cellSet S) (A.cellSet H.outputs) (i, s)) ≠
      A.tauSet H.outputs
        (L.doChannel (A.cellSet H.inputs) (A.cellSet S) (A.cellSet H.outputs) (i, s'))) :
    ¬ A.IsConstructive :=
  fun h ↦ hne (IsConstructive.macroEffect_wellDefined h hS i hss)

end LorenzTull

end Bridge

end ConstructiveAbstraction
