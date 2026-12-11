import LeanInterp.Bridges.CausalModelsCLCASanity
import LeanInterp.ConstructiveAbstraction.Bridge

/-!
# Bridge: Zhu et al.'s SCMs, Geiger et al.'s causal models, and the three linear abstractions

Zhu, Garrido Mejia and Janzing (ZGJ) write a structural causal model as a mechanism
`f : X → N → X` with a noise `N`. Geiger et al. write a causal model as a family of mechanisms
with no noise. `ConstructiveAbstraction/Bridge.lean` froze the noise (`Bridge.atNoise`) and read a
ZGJ intervention as a Geiger interventional (`Bridge.postCompose`). This file completes the
dictionary and then compares the three linear notions of abstraction.

**Objects.** A ZGJ model on a product state space is exactly a family of Geiger models indexed by
the noise (`scmEquivFamily`). A noise-free ZGJ model is exactly a Geiger model
(`scmEquivCausalModel`).

**Interventions.** ZGJ interventions compose by composing maps, Geiger interventionals by the
paper's "first, then" product, and `postCompose` respects both (`postComposeHom`). A ZGJ
do-intervention is a Geiger hard intervention (`postCompose_doIntervention`), and a ZGJ shift is a
Geiger interventional given variable by variable (`postCompose_shiftIntervention`). On the linear
model, ZGJ's frozen model is the shared frozen linear model (`atNoise_linearSCM`), a shift moves
the noise (`atNoise_linearSCM_shift`), and a do on some variables is the shared linear hard
intervention (`atNoise_linearSCM_overwrite`).

**Where the three linear notions coincide.** Take a CLCA `V` from D'Acunto et al. with
`Vᵀ A = Ā Vᵀ`, two acyclic linear models and invertible `I - A`, `I - Ā`. Then
`linear_notions_coincide` proves three things at once:
* Geiger: the high-level model at `Vᵀ n` is a constructive abstraction of the low-level model at
  `n`, for every `n`;
* ZGJ: the canonical macro noise of their Equation (3) is `Vᵀ n`, so it never reads the micro state;
* D'Acunto et al.: the observational laws are related by the CLCA.
Moreover every hard intervention on whole cells is a ZGJ implementation of the high-level
intervention that Geiger's `ω^π` assigns to it (`CLCA.isImplementation_overwrite`), and
implementation reduces to hitting the macro target (`CLCA.isImplementation_iff`).

**Where they differ.** The reversed chain (`reversedChain_notions_differ`) satisfies D'Acunto et
al.'s CLCA on laws. ZGJ still build a macro model for it, with a canonical macro noise that reads
the micro state. Yet it is no Geiger constructive abstraction, for any choice of noises. So:
* D'Acunto et al.'s law-level CLCA does not imply Geiger's constructive abstraction;
* ZGJ's macro model exists for every `Ā` (their Proposition 1), because its noise may read the
  micro state; Geiger's constructive abstraction with the abstracted noise holds exactly when
  `Vᵀ A = Ā Vᵀ` (`CLCA.isConstructiveAbstraction_iff_structurallyCommutes`).

## Main declarations

* `scmEquivFamily`, `scmEquivCausalModel`, `scmEquivFamily_intervene`.
* `postComposeHom`, `postCompose_comp`, `postCompose_doIntervention`,
  `postCompose_shiftIntervention`.
* `atNoise_linearSCM`, `atNoise_linearSCM_shift`, `atNoise_linearSCM_overwrite`.
* `CLCA.isImplementation_iff`, `CLCA.uniquelySolvable_overwrite`, `CLCA.isImplementation_overwrite`.
* `linear_notions_coincide`, `reversedChain_notions_differ`.
-/

namespace Bridges.CausalModels

open CausalAbstraction ConstructiveAbstraction ConstructiveAbstraction.Bridge Matrix

universe u v w

/-! ## ZGJ models are noise-indexed Geiger models -/

section Objects

variable {V : Type u} {Val : V → Type v} {N : Type w}

/-- **A ZGJ model is a noise-indexed family of Geiger models.** A ZGJ structural causal model on
the product space of total settings is the same thing as one Geiger causal model per noise value:
freeze the noise one way (`Bridge.atNoise`), and read the update of each frozen model the other
way. -/
def scmEquivFamily : SCM (TotalSetting Val) N ≃ (N → CausalModel Val) where
  toFun M n := atNoise M n
  invFun F := ⟨fun v n ↦ (F n).step v⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The family of a ZGJ model is its frozen models. -/
@[simp] theorem scmEquivFamily_apply (M : SCM (TotalSetting Val) N) (n : N) :
    scmEquivFamily M n = atNoise M n := rfl

/-- **ZGJ interventions act on every frozen model as Geiger interventionals.** Intervening on the
ZGJ model with `i` and then freezing at `n` is the Geiger interventional `postCompose i` on the
frozen model. -/
theorem scmEquivFamily_intervene (M : SCM (TotalSetting Val) N)
    (i : TotalSetting Val → TotalSetting Val) (n : N) :
    scmEquivFamily (M.intervene i) n = (scmEquivFamily M n).intervene (postCompose i) :=
  (atNoise_intervene M n i).symm

/-- **A noise-free ZGJ model is a Geiger causal model.** With a single noise value, a ZGJ model on
the product space of total settings is exactly a Geiger causal model. -/
def scmEquivCausalModel : SCM (TotalSetting Val) Unit ≃ CausalModel Val :=
  scmEquivFamily.trans (Equiv.funUnique Unit _)

/-- The Geiger model of a noise-free ZGJ model is its model at the unique noise value. -/
@[simp] theorem scmEquivCausalModel_apply (M : SCM (TotalSetting Val) Unit) :
    scmEquivCausalModel M = atNoise M () := rfl

end Objects

/-! ## ZGJ interventions are Geiger interventionals -/

section Interventions

variable {V : Type u} {Val : V → Type v}

/-- ZGJ's `j ∘ i` (first `i`, then `j`) is Geiger's product `postCompose i * postCompose j`,
which also means "first `i`, then `j`". -/
theorem postCompose_comp (i j : TotalSetting Val → TotalSetting Val) :
    postCompose (j ∘ i) = postCompose i * postCompose j := rfl

/-- The identity ZGJ intervention is the unit interventional. -/
@[simp] theorem postCompose_id : postCompose (id : TotalSetting Val → TotalSetting Val) = 1 :=
  rfl

/-- **`postCompose` is a monoid homomorphism.** ZGJ interventions form the monoid of maps of
total settings under composition. Since `j ∘ i` means "first `i`", the homomorphism starts from
the opposite monoid. -/
def postComposeHom : (Function.End (TotalSetting Val))ᵐᵒᵖ →* Interventional Val where
  toFun i := postCompose i.unop
  map_one' := rfl
  map_mul' _ _ := rfl

/-- **A ZGJ do-intervention is a Geiger hard intervention.** Setting the whole state to `c` is
Geiger's hard intervention that fixes every variable to its value in `c`. -/
theorem postCompose_doIntervention (c : TotalSetting Val) :
    postCompose (doIntervention c) = hard c.toPartial := by
  ext F X v
  rfl

/-- **A ZGJ shift is a Geiger interventional given variable by variable.** The shift `x ↦ x + c`
adds `c_X` to the output of each mechanism (Definition 11). -/
theorem postCompose_shiftIntervention [∀ X, Add (Val X)] (c : TotalSetting Val) :
    postCompose (shiftIntervention c) = ofFamily fun X ↦ some fun f v ↦ f v + c X := by
  ext F X v
  rfl

end Interventions

/-! ## ZGJ's linear model -/

section LinearModel

variable {K : Type*} [Field K] {ι : Type*} (A : (ι → K) →ₗ[K] (ι → K)) (n : ι → K)

/-- **ZGJ's linear model, frozen, is the shared frozen linear model.** -/
theorem atNoise_linearSCM :
    atNoise (Linear.linearSCM A) n = toCausalModel (⟨A⟩ : LeanInterp.LinearSCM K (ι → K)) n :=
  rfl

/-- **A ZGJ shift moves the noise.** Freezing the linear model shifted by `δ` at the noise `n` gives
the shared frozen linear model at the noise `n + δ`. -/
theorem atNoise_linearSCM_shift (δ : ι → K) :
    atNoise ((Linear.linearSCM A).intervene (shiftIntervention δ)) n =
      toCausalModel (⟨A⟩ : LeanInterp.LinearSCM K (ι → K)) (n + δ) := by
  ext i x
  simp [atNoise, add_assoc]

/-- **A ZGJ do on some variables is the shared linear hard intervention.** Overwriting the
variables fixed by `s` after the mechanism, then freezing at `n`, gives the linear hard
intervention of `LeanInterp.LinearSCM` at the intervened noise. -/
theorem atNoise_linearSCM_overwrite (s : PartialSetting fun _ : ι ↦ K) :
    atNoise ((Linear.linearSCM A).intervene s.overwrite) n =
      toCausalModel ((⟨A⟩ : LeanInterp.LinearSCM K (ι → K)).hard s)
        (LeanInterp.LinearSCM.hardNoise s n) := by
  rw [← atNoise_intervene, ← hard_eq_postCompose, atNoise_linearSCM,
    toCausalModel_hard]

end LinearModel

end Bridges.CausalModels

/-! ## Where the linear notions coincide -/

namespace AbstractionNetworks.CLCA

open CausalAbstraction ConstructiveAbstraction ConstructiveAbstraction.Bridge Bridges.CausalModels
  Matrix

variable {ℓ h : ℕ} {α : CLCA ℓ h} {A : Matrix (Fin ℓ) (Fin ℓ) ℝ}
  {Abar : Matrix (Fin h) (Fin h) ℝ}

/-- **Under a mechanism-level CLCA, ZGJ implementation is just hitting the target.** If
`Vᵀ A = Ā Vᵀ`, the canonical macro noise is `Vᵀ n`, which no intervention can change. So a
uniquely solvable micro intervention implements a macro intervention exactly when it attains the
macro target. -/
theorem isImplementation_iff (hc : α.StructurallyCommutes A Abar)
    {ibar : (Fin h → ℝ) → Fin h → ℝ} {i : (Fin ℓ → ℝ) → Fin ℓ → ℝ} :
    IsImplementation (Linear.linearSCM (toLin' A)) α.abstractLin
        (Linear.macroNoise (toLin' A) α.abstractLin (toLin' Abar)) ibar i ↔
      ((Linear.linearSCM (toLin' A)).intervene i).UniquelySolvable ∧
        ∀ x, α.abstractLin (i x) = ibar (α.abstractLin x) := by
  refine ⟨fun hi ↦ ⟨hi.solvable, hi.macro_target⟩, fun ⟨hs, ht⟩ ↦ ⟨hs, ht, fun n ↦ ?_⟩⟩
  rw [α.macroNoise_eq_abstract hc, α.macroNoise_eq_abstract hc]

/-- An acyclic linear model is uniquely solvable under every ZGJ do on some variables. -/
theorem uniquelySolvable_overwrite (hL : ∀ n, (matrixModel A n).IsRecursive)
    (s : PartialSetting fun _ : Fin ℓ ↦ ℝ) :
    ((Linear.linearSCM (toLin' A)).intervene s.overwrite).UniquelySolvable := by
  intro n
  have hu := ((hL n).hard s).existsUnique_solution
  have e : (matrixModel A n).intervene (hard s) =
      atNoise ((Linear.linearSCM (toLin' A)).intervene s.overwrite) n := by
    rw [hard_eq_postCompose, ← atNoise_intervene]
    rfl
  rw [e] at hu
  simpa only [mem_solutions_atNoise] using hu

/-- An aligned do on whole cells moves the abstraction exactly as the high-level do that `ω^π`
assigns: `Vᵀ (x_L overwriting x) = ω^π(x_L) overwriting Vᵀ x`. -/
theorem abstract_overwrite {hα : IsStiefel α.embedding} {xL : PartialSetting fun _ : Fin ℓ ↦ ℝ}
    {xH : PartialSetting fun _ : Fin h ↦ ℝ}
    (hx : (α.toAlignment hα).interventionMap xL = some xH) (x : Fin ℓ → ℝ) :
    α.abstract (xL.overwrite x) = xH.overwrite (α.abstract x) := by
  obtain ⟨hal, hxH⟩ := interventionMap_eq_some hx
  funext j
  simp only [PartialSetting.overwrite]
  rw [hxH j]
  split_ifs with hfix
  · exact α.abstract_congr fun i hi ↦ by
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (hfix i (by rw [← hi]; rfl))
      simp [PartialSetting.overwrite, hc]
  · refine α.abstract_congr fun i hi ↦ ?_
    have hnone : xL i = none := (hal.2.2 j).1.resolve_left hfix i (by rw [← hi]; rfl)
    simp [PartialSetting.overwrite, hnone]

/-- **Geiger's `ω^π` pairs ZGJ implementations.** Under a mechanism-level CLCA on an acyclic
linear model, every aligned hard intervention `x_L` on whole cells, read as a ZGJ do, implements
the high-level do `ω^π(x_L)` with the canonical macro noise. -/
theorem isImplementation_overwrite (hc : α.StructurallyCommutes A Abar)
    (hL : ∀ n, (matrixModel A n).IsRecursive) {hα : IsStiefel α.embedding}
    {xL : PartialSetting fun _ : Fin ℓ ↦ ℝ} {xH : PartialSetting fun _ : Fin h ↦ ℝ}
    (hx : (α.toAlignment hα).interventionMap xL = some xH) :
    IsImplementation (Linear.linearSCM (toLin' A)) α.abstractLin
      (Linear.macroNoise (toLin' A) α.abstractLin (toLin' Abar)) xH.overwrite xL.overwrite :=
  (isImplementation_iff hc).2 ⟨uniquelySolvable_overwrite hL xL, abstract_overwrite hx⟩

end AbstractionNetworks.CLCA

namespace Bridges.CausalModels

open CausalAbstraction ConstructiveAbstraction AbstractionNetworks Matrix

/-- **The three linear notions coincide under a mechanism-level CLCA.** Let `V` be a Stiefel CLCA
with `Vᵀ A = Ā Vᵀ`, between linear models that are acyclic (recursive) and have invertible `I - A`,
`I - Ā`. Then:
1. (Geiger) at every noise `n`, the high-level model at `Vᵀ n` is a constructive abstraction of the
   low-level model at `n`;
2. (ZGJ) the canonical macro noise of Equation (3) is `Vᵀ n`, whatever the micro state;
3. (D'Acunto et al.) for every Gaussian mixture of noises, the observational laws are related by
   the CLCA. -/
theorem linear_notions_coincide {ℓ h : ℕ} {α : AbstractionNetworks.CLCA ℓ h}
    (hα : IsStiefel α.embedding) {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} {Abar : Matrix (Fin h) (Fin h) ℝ}
    (hc : α.StructurallyCommutes A Abar) (hL : ∀ n, (matrixModel A n).IsRecursive)
    (hH : ∀ m, (matrixModel Abar m).IsRecursive) (hA : IsUnit (1 - A).det)
    (hAbar : IsUnit (1 - Abar).det) :
    (∀ n, IsConstructiveAbstraction (matrixModel A n) (matrixModel Abar (α.abstract n))
        (α.toAlignment hα)) ∧
      (∀ x n, Linear.macroNoise (toLin' A) α.abstractLin (toLin' Abar) x n = α.abstract n) ∧
      ∀ {S : ℕ} (χn : AbstractionNetworks.GaussianMixture ℓ S),
        α.AbstractsMixture (χn.map (1 - A)⁻¹) ((χn.map α.embeddingᵀ).map (1 - Abar)⁻¹) :=
  ⟨(CLCA.isConstructiveAbstraction_iff_structurallyCommutes hL hH).2 hc,
    α.macroNoise_eq_abstract hc, fun χn ↦ α.abstractsMixture_solution hc hA hAbar χn⟩

/-! ## Where they differ: the reversed chain -/

open AbstractionNetworks.ReversedChain in
/-- **The three linear notions differ on the reversed chain.** For the chain `X₀ → X₁` and the
reversed chain `Y₀ ← Y₁` with the identity CLCA:
1. (D'Acunto et al.) the CLCA relates their observational laws;
2. (ZGJ) the canonical macro noise turns the chain into the reversed chain's macro model, as
   their Proposition 1 promises for any `Ā` (Equation 4 holds);
3. (ZGJ) that macro noise reads the micro state: at the noise `0` it differs between the states
   `(1, 0)` and `0`;
4. (Geiger) for no low-level noise `n` and high-level noise `m` is the reversed chain a constructive
   abstraction of the chain;
5. the CLCA does not commute with the mechanisms. -/
theorem reversedChain_notions_differ :
    identity.AbstractsMixture (noiseLow.map solLow) (noiseHigh.map solHigh) ∧
      MacroFactorization (Linear.linearSCM (toLin' aLow)) identity.abstractLin
        (Linear.macroNoise (toLin' aLow) identity.abstractLin (toLin' aHigh))
        (Linear.linearSCM (toLin' aHigh)) ∧
      Linear.macroNoise (toLin' aLow) identity.abstractLin (toLin' aHigh) ![1, 0] 0 ≠
        Linear.macroNoise (toLin' aLow) identity.abstractLin (toLin' aHigh) 0 0 ∧
      (∀ n m, ¬ IsConstructiveAbstraction (matrixModel aLow n) (matrixModel aHigh m)
        (identity.toAlignment Bridges.CausalModels.ReversedChain.identity_isStiefel)) ∧
      ¬ identity.StructurallyCommutes aLow aHigh := by
  refine ⟨abstractsMixture, Linear.linear_factorization, fun h ↦ ?_,
    Bridges.CausalModels.ReversedChain.not_isConstructiveAbstraction, not_structurallyCommutes⟩
  have h1 := congrFun h 1
  simp [Linear.macroNoise_apply, identity, aLow, aHigh, AbstractionNetworks.CLCA.abstract] at h1

/-! ## Sanity checks: every hypothesis holds on the three-to-two CLCA -/

namespace ZhuSanity

open CLCASanity

/-- The intervention `do(X₂ = c)` on the three low-level variables. -/
def fixLast (c : ℝ) : PartialSetting fun _ : Fin 3 ↦ ℝ := ![none, none, some c]

/-- The intervention `do(Y₁ = c)` on the two high-level variables. -/
def fixSecond (c : ℝ) : PartialSetting fun _ : Fin 2 ↦ ℝ := ![none, some c]

/-- The CLCA alignment sends `do(X₂ = c)` to `do(Y₁ = c)`. -/
theorem interventionMap_fixLast (c : ℝ) :
    (clca.toAlignment clca_isStiefel).interventionMap (fixLast c) = some (fixSecond c) := by
  have hcell : ∀ i j, (clca.toAlignment clca_isStiefel).cell i = some j ↔ clca.cell i = j := by
    intro i j; simp [CLCA.toAlignment]
  have hfix0 : ¬ (clca.toAlignment clca_isStiefel).FixesCell (fixLast c) 0 :=
    fun h ↦ h 0 ((hcell 0 0).2 rfl) (by simp [fixLast])
  have hfix1 : (clca.toAlignment clca_isStiefel).FixesCell (fixLast c) 1 := by
    intro i hi
    have := (hcell i 1).1 hi
    fin_cases i <;> simp_all [clca, fixLast]
  have hal : (clca.toAlignment clca_isStiefel).IsAligned (fixLast c) := by
    refine ⟨Set.toFinite _, fun i hi ↦ by simp [CLCA.toAlignment] at hi, fun j ↦ ?_⟩
    refine ⟨?_, fun _ ↦ rfl⟩
    fin_cases j
    · refine Or.inr fun i hi ↦ ?_
      have := (hcell i 0).1 hi
      fin_cases i <;> simp_all [clca, fixLast]
    · exact Or.inl hfix1
  have hfix : ∀ j, (clca.toAlignment clca_isStiefel).FixesCell (fixLast c) j ↔ j = 1 := by
    intro j
    fin_cases j
    · exact ⟨fun h ↦ absurd h hfix0, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hfix1⟩
  unfold Alignment.interventionMap
  rw [ite_eq_left hal]
  congr 1
  funext j
  simp only [hfix]
  fin_cases j
  · rfl
  · simp [CLCA.toAlignment, fixLast, fixSecond, AbstractionNetworks.CLCA.abstract, clca,
      PartialSetting.overwrite, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `I - A` is invertible for the low-level model: its determinant is `1`. -/
theorem isUnit_det_low : IsUnit (1 - aLow).det := by
  simp [Matrix.det_fin_three, aLow]

/-- `I - Ā` is invertible for the high-level model: its determinant is `1`. -/
theorem isUnit_det_high : IsUnit (1 - aHigh).det := by
  simp [Matrix.det_fin_two, aHigh]

/-- **Sanity for `linear_notions_coincide`.** The three-to-two CLCA meets every hypothesis, so
the three linear notions hold together on it. -/
theorem linear_notions_coincide_sanity :
    (∀ n, IsConstructiveAbstraction (matrixModel aLow n) (matrixModel aHigh (clca.abstract n))
        (clca.toAlignment clca_isStiefel)) ∧
      (∀ x n, Linear.macroNoise (toLin' aLow) clca.abstractLin (toLin' aHigh) x n =
        clca.abstract n) ∧
      ∀ {S : ℕ} (χn : AbstractionNetworks.GaussianMixture 3 S),
        clca.AbstractsMixture (χn.map (1 - aLow)⁻¹)
          ((χn.map clca.embeddingᵀ).map (1 - aHigh)⁻¹) :=
  linear_notions_coincide clca_isStiefel clca_commutes recursive_low recursive_high
    isUnit_det_low isUnit_det_high

/-- **Sanity for `CLCA.isImplementation_overwrite`.** The ZGJ do `do(X₂ = c)` implements the
macro do `do(Y₁ = c)` with the canonical macro noise. -/
theorem isImplementation_fixLast (c : ℝ) :
    IsImplementation (Linear.linearSCM (toLin' aLow)) clca.abstractLin
      (Linear.macroNoise (toLin' aLow) clca.abstractLin (toLin' aHigh)) (fixSecond c).overwrite
      (fixLast c).overwrite :=
  CLCA.isImplementation_overwrite clca_commutes recursive_low (interventionMap_fixLast c)

end ZhuSanity

end Bridges.CausalModels
