import LeanInterp.Common.LinearSCM
import LeanInterp.CausalAbstraction.Recursive

/-!
# Bridge: linear structural causal models are Geiger causal models with affine mechanisms

Geiger et al. (Section 2.1, Definition 5) define a causal model as a family of mechanisms, one per
variable, with no exogenous noise. A linear structural causal model `x = A x + n`
(`LeanInterp.LinearSCM`) carries a noise. We connect the two by **freezing the noise**: for each
noise value `n`, the linear model gives the Geiger model whose mechanism of the variable `i` is
`v ↦ (A v)_i + n_i` (`toCausalModel`).

* **Same solutions.** The solutions of the frozen Geiger model are the solutions of `x = A x + n`
  (`mem_solutions_toCausalModel`). When `I - A` is invertible, Geiger's `Solve` is `(I - A)⁻¹ n`
  (`solve_toCausalModel`).
* **Affine mechanisms, and only those.** Every mechanism of a frozen linear model is an affine map
  (`toCausalModel_mech_eq`). Conversely, a Geiger model over variables with values in `K` whose
  mechanisms are all affine is a frozen linear model, for exactly one coefficient map and one
  noise (`hasAffineMechanisms_iff`, `toCausalModel_injective`).
* **Interventions.** A Geiger hard intervention (Definition 9) on a frozen linear model is the
  linear hard intervention of `LeanInterp.LinearSCM`, frozen at the intervened noise
  (`toCausalModel_hard`). A Geiger soft intervention (Definition 10) whose new mechanisms are
  linear plus the old noise is the linear soft intervention (`toCausalModel_soft`).
* **Recursion.** If the coefficients respect a well-founded order, as in an acyclic causal graph,
  the frozen model is recursive in Geiger's sense (`isRecursiveFor_toCausalModel`), so it and all
  its hard interventions have exactly one solution.

## Main declarations

* `toCausalModel`, `mem_solutions_toCausalModel`, `solve_toCausalModel`.
* `mechAffine`, `toCausalModel_mech_eq`, `HasAffineMechanisms`, `hasAffineMechanisms_iff`,
  `toCausalModel_injective`.
* `toCausalModel_hard`, `toCausalModel_soft`.
* `isRecursiveFor_toCausalModel`, `mulVec_apply_congr`, `isRecursiveFor_ofMatrix`.
* `LinearSanity.chain_sanity`: a two-variable chain that meets every hypothesis.
-/

namespace Bridges.CausalModels

open CausalAbstraction LeanInterp Matrix

variable {K : Type*} [Ring K] {ι : Type*}

/-! ## Frozen linear models -/

/-- The **Geiger causal model of a linear SCM with the noise frozen at `n`**. Its variables are
the coordinates `ι`, each with values in `K`. The mechanism of the variable `i` reads the whole
state `v` and returns `(A v)_i + n_i`. -/
def toCausalModel (M : LeanInterp.LinearSCM K (ι → K)) (n : ι → K) :
    CausalModel fun _ : ι ↦ K :=
  ⟨fun i v ↦ M.mechanism v n i⟩

variable (M : LeanInterp.LinearSCM K (ι → K)) (n : ι → K)

/-- The mechanism of the variable `i` is `v ↦ (A v)_i + n_i`. -/
@[simp] theorem toCausalModel_mech (i : ι) (v : ι → K) :
    (toCausalModel M n).mech i v = M.coeff v i + n i := rfl

/-- **Same solutions.** A setting solves the frozen Geiger model exactly when it solves the linear
equation `x = A x + n`. -/
theorem mem_solutions_toCausalModel (v : ι → K) :
    v ∈ (toCausalModel M n).solutions ↔ M.IsSolution n v := by
  rw [CausalModel.mem_solutions, LeanInterp.LinearSCM.IsSolution, funext_iff]
  rfl

/-- **Geiger's `Solve` is `(I - A)⁻¹ n`.** If `I - A` is a bijection, the frozen model has exactly
one solution, and it is the solution map of the linear model applied to `n`. -/
theorem solve_toCausalModel (h : Function.Bijective M.identityMinus) :
    (toCausalModel M n).solve = M.solutionMap h n := by
  have hmem : M.solutionMap h n ∈ (toCausalModel M n).solutions :=
    (mem_solutions_toCausalModel M n _).2 (M.isSolution_solutionMap h n)
  refine (toCausalModel M n).solve_eq ⟨_, hmem, fun w hw ↦ ?_⟩ hmem
  exact M.eq_solutionMap h ((mem_solutions_toCausalModel M n w).1 hw)

/-! ## Affine mechanisms -/

/-- The mechanism of the variable `i` as an **affine map** `(ι → K) →ᵃ[K] K`: its linear part is
the row `i` of `A`, and its constant is the noise `n_i`. -/
def mechAffine (i : ι) : (ι → K) →ᵃ[K] K :=
  (LinearMap.proj i ∘ₗ M.coeff).toAffineMap + AffineMap.const K (ι → K) (n i)

/-- **The mechanisms of a frozen linear model are affine.** -/
theorem toCausalModel_mech_eq (i : ι) : (toCausalModel M n).mech i = mechAffine M n i := by
  funext v
  simp [mechAffine]

/-- A Geiger causal model whose variables take values in `K` **has affine mechanisms** when the
mechanism of every variable is an affine map of the whole setting. -/
def HasAffineMechanisms (C : CausalModel fun _ : ι ↦ K) : Prop :=
  ∀ i, ∃ f : (ι → K) →ᵃ[K] K, ⇑f = C.mech i

/-- **Linear SCMs are exactly the Geiger models with affine mechanisms.** A Geiger model over
variables with values in `K` has affine mechanisms exactly when it is a linear SCM with a frozen
noise. The coefficient row of `i` is the linear part of the mechanism of `i`, and the noise of `i`
is the value of that mechanism at the zero setting. -/
theorem hasAffineMechanisms_iff (C : CausalModel fun _ : ι ↦ K) :
    HasAffineMechanisms C ↔
      ∃ (M : LeanInterp.LinearSCM K (ι → K)) (n : ι → K), C = toCausalModel M n := by
  constructor
  · intro h
    choose f hf using h
    refine ⟨⟨LinearMap.pi fun i ↦ (f i).linear⟩, fun i ↦ f i 0, ?_⟩
    ext i v
    have hdecomp : f i v = (f i).linear v + f i 0 := by
      simpa only [vadd_eq_add, add_zero] using (f i).map_vadd 0 v
    rw [← hf i, toCausalModel_mech, hdecomp]
    rfl
  · rintro ⟨M, n, rfl⟩ i
    exact ⟨mechAffine M n i, (toCausalModel_mech_eq M n i).symm⟩

/-- **The frozen model determines the linear model and the noise.** The noise of `i` is the
mechanism of `i` at the zero setting, and the coefficients are what remains. -/
theorem toCausalModel_injective {M M' : LeanInterp.LinearSCM K (ι → K)} {n n' : ι → K}
    (h : toCausalModel M n = toCausalModel M' n') : M = M' ∧ n = n' := by
  have hmech : ∀ i v, M.coeff v i + n i = M'.coeff v i + n' i := fun i v ↦
    congrFun (congrFun (congrArg CausalModel.mech h) i) v
  have hn : n = n' := funext fun i ↦ by simpa using hmech i 0
  subst hn
  refine ⟨LeanInterp.LinearSCM.ext (LinearMap.ext fun v ↦ funext fun i ↦ ?_), rfl⟩
  exact add_right_cancel (hmech i v)

/-! ## Interventions -/

variable (M : LeanInterp.LinearSCM K (ι → K)) (n : ι → K)

/-- **Hard interventions agree.** Geiger's hard intervention with syntax `s` (Definition 9) on the
frozen linear model is the linear hard intervention `M.hard s`, frozen at the intervened noise
`hardNoise s n`: the fixed variables get constant mechanisms and the others keep theirs. -/
theorem toCausalModel_hard (s : PartialSetting fun _ : ι ↦ K) :
    (toCausalModel M n).intervene (hard s) =
      toCausalModel (M.hard s) (LeanInterp.LinearSCM.hardNoise s n) := by
  ext i v
  rw [CausalModel.intervene_mech]
  change _ = (M.hard s).mechanism v (LeanInterp.LinearSCM.hardNoise s n) i
  rw [LeanInterp.LinearSCM.hard_mechanism M s v n i]
  cases hs : s i with
  | none => rw [hard_apply_of_none hs]; rfl
  | some c => rw [hard_apply_of_some hs]; rfl

/-- **Linear soft interventions are Geiger soft interventions.** Giving each targeted variable `i`
the new linear mechanism `r i`, plus its old noise, is Geiger's soft intervention (Definition 10)
with the new mechanisms `v ↦ (r i) v + n_i`. -/
theorem toCausalModel_soft (r : ι → Option ((ι → K) →ₗ[K] K)) :
    (toCausalModel M n).intervene (soft fun i ↦ (r i).map fun f v ↦ f v + n i) =
      toCausalModel (M.soft r) n := by
  ext i v
  rw [CausalModel.intervene_mech]
  change _ = (M.soft r).mechanism v n i
  rw [LeanInterp.LinearSCM.soft_mechanism M r v n i]
  simp only [soft]
  cases r i <;> rfl

/-! ## Recursion along an acyclic graph -/

/-- **An acyclic linear model is recursive.** If `r` is well-founded and the row `i` of `A` reads
only the variables `j` with `r j i`, then the frozen model is recursive for `r` in Geiger's sense,
at every noise value. -/
theorem isRecursiveFor_toCausalModel {r : ι → ι → Prop} (hwf : WellFounded r)
    (hA : ∀ i (v w : ι → K), (∀ j, r j i → v j = w j) → M.coeff v i = M.coeff w i) :
    (toCausalModel M n).IsRecursiveFor r :=
  ⟨hwf, fun i v w hvw ↦ by
    simp only [toCausalModel_mech]
    rw [hA i v w hvw]⟩

/-- A row of a matrix that is zero outside the `r`-predecessors of `i` reads only those
predecessors. -/
theorem mulVec_apply_congr {R : Type*} [CommRing R] [Fintype ι] {A : Matrix ι ι R}
    {r : ι → ι → Prop} (hA : ∀ i j, A i j ≠ 0 → r j i) (i : ι) {v w : ι → R}
    (hvw : ∀ j, r j i → v j = w j) : (A *ᵥ v) i = (A *ᵥ w) i := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : A i j = 0
  · simp [hij]
  · rw [hvw j (hA i j hij)]

/-- **A matrix model along an acyclic graph is recursive.** If `A i j ≠ 0` only when `r j i`, for
a well-founded `r` (for example `j < i`, a strictly lower-triangular matrix), the frozen model is
recursive for `r`. -/
theorem isRecursiveFor_ofMatrix {R : Type*} [CommRing R] [Fintype ι] {A : Matrix ι ι R}
    {r : ι → ι → Prop} (hwf : WellFounded r) (hA : ∀ i j, A i j ≠ 0 → r j i) (n : ι → R) :
    (toCausalModel (LeanInterp.LinearSCM.ofMatrix A) n).IsRecursiveFor r :=
  isRecursiveFor_toCausalModel _ n hwf fun i _ _ hvw ↦ mulVec_apply_congr hA i hvw

/-! ## Sanity check -/

namespace LinearSanity

/-- The chain `X₀ := N₀`, `X₁ := 2 X₀ + N₁` on two real variables. -/
def chain : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 2, 0]

/-- The hard intervention `X₀ := 1`. -/
def fixFirst : PartialSetting fun _ : Fin 2 ↦ ℝ := ![some 1, none]

/-- **Sanity for `hasAffineMechanisms_iff`, `toCausalModel_hard` and
`isRecursiveFor_ofMatrix`.** The frozen chain has affine mechanisms, is recursive for `<`, and
under the hard intervention `X₀ := 1` its unique solution at the noise `(5, 3)` is `(1, 5)`. -/
theorem chain_sanity :
    HasAffineMechanisms (toCausalModel (LeanInterp.LinearSCM.ofMatrix chain) ![5, 3]) ∧
      (toCausalModel (LeanInterp.LinearSCM.ofMatrix chain) ![5, 3]).IsRecursiveFor (· < ·) ∧
      ![1, 5] ∈ ((toCausalModel (LeanInterp.LinearSCM.ofMatrix chain) ![5, 3]).intervene
        (hard fixFirst)).solutions := by
  refine ⟨(hasAffineMechanisms_iff _).2 ⟨_, _, rfl⟩,
    isRecursiveFor_ofMatrix wellFounded_lt (fun i j h ↦ ?_) _, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [chain]
  · rw [toCausalModel_hard _ _ fixFirst, mem_solutions_toCausalModel,
      LeanInterp.LinearSCM.isSolution_hard_iff _ fixFirst]
    intro i
    fin_cases i <;> simp [fixFirst, chain]
    norm_num

end LinearSanity

end Bridges.CausalModels
