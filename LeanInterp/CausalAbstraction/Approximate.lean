import LeanInterp.CausalAbstraction.ExactTransformation
import LeanInterp.CausalAbstraction.Recursive

/-!
# Approximate transformation (Geiger et al., Section 2.4, Definition 41)

Exact transformation is all or nothing. Interpretability needs a graded notion: how faithful is a
high-level explanation? Definition 41 turns the commuting diagram of Equation (3) into a number.
It has three free parameters.

* A **similarity** `Sim` compares a translated low-level solution with a high-level solution.
* A **distribution** `P` says which interventions we care about.
* A **statistic** `S` summarizes the random similarity score, for example its expected value.

The result is `S_{I∼P}[Sim(τ(Solve(M_I)), Solve(M*_{ω(I)}))]` (Equation 6). If it is at least a
cutoff `η`, then `M*` is an `η`-approximate abstraction of `M`.

We describe the domain of `ω` by names, as in `syntaxMap`: a type `ι` of names with a source
interventional `realize i` and a target interventional `target i`. A translated solution may be
undefined (`τ` is partial), so `Sim` receives an `Option` as its first argument.

We prove that the metric really grades Equation (3): when the diagram commutes on the support of
`P` and every solution is unique, the expected exact-match similarity is `1`
(`expectedScore_eq_one_of_correspond`).

## Main declarations

* `expectation`: the statistic "expected value".
* `uniformPMF`, `expectation_uniformPMF`: the uniform distribution on a finite set and its average.
* `approximationScore`: Equation (6).
* `IsApproximateTransformation`: Definition 41's `η`-approximate abstraction.
* `exactMatch`: the similarity that is `1` on equal settings and `0` otherwise.
* `expectedScore_eq_one_of_correspond`: exact transformations score `1`.
-/

namespace CausalAbstraction

open scoped ENNReal

universe u v u' v'

variable {V : Type u} {Val : V → Type v} {V' : Type u'} {Val' : V' → Type v'}
  [∀ X, Nonempty (Val X)] [∀ X, Nonempty (Val' X)]

/-- The statistic "expected value" of a real random variable `f` under the distribution `P`. -/
noncomputable def expectation {ι : Type*} (P : PMF ι) (f : ι → ℝ) : ℝ :=
  ∑' i, (P i).toReal * f i

/-- The uniform distribution on a nonempty finite set. -/
noncomputable def uniformPMF {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty) : PMF ι :=
  PMF.ofFinset (fun i ↦ if i ∈ s then (s.card : ENNReal)⁻¹ else 0) s
    (by
      rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by simpa using hs.ne_empty) (by simp))
    (fun i hi ↦ ite_eq_right hi)

/-- The expectation under the uniform distribution on a finite set is the average. -/
theorem expectation_uniformPMF {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) :
    expectation (uniformPMF s hs) f = (∑ i ∈ s, f i) / s.card := by
  unfold expectation
  rw [tsum_eq_sum (s := s) fun i hi ↦ by simp [uniformPMF, PMF.ofFinset_apply, hi],
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [uniformPMF, PMF.ofFinset_apply, ite_eq_left hi, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  field_simp

/-- **Equation (6).** The degree to which `M'` approximates `M`. For each intervention name `i`,
solve `M` under `realize i`, translate the solution with `τ`, and compare it with the solution of
`M'` under `target i` using `sim`. Then summarize these scores with the statistic `S` under the
distribution `P`. -/
noncomputable def approximationScore {ι : Type*} (S : PMF ι → (ι → ℝ) → ℝ) (P : PMF ι)
    (sim : Option (TotalSetting Val') → TotalSetting Val' → ℝ)
    (τ : TotalSetting Val → Option (TotalSetting Val'))
    (M : CausalModel Val) (M' : CausalModel Val')
    (realize : ι → Interventional Val) (target : ι → Interventional Val') : ℝ :=
  S P fun i ↦ sim (τ (M.intervene (realize i)).solve) (M'.intervene (target i)).solve

/-- **Definition 41.** `M'` is an `η`-approximate transformation of `M` when the score of
Equation (6) is at least the cutoff `η`. -/
def IsApproximateTransformation {ι : Type*} (η : ℝ) (S : PMF ι → (ι → ℝ) → ℝ) (P : PMF ι)
    (sim : Option (TotalSetting Val') → TotalSetting Val' → ℝ)
    (τ : TotalSetting Val → Option (TotalSetting Val'))
    (M : CausalModel Val) (M' : CausalModel Val')
    (realize : ι → Interventional Val) (target : ι → Interventional Val') : Prop :=
  η ≤ approximationScore S P sim τ M M' realize target

open Classical in
/-- The exact-match similarity: `1` when the translated setting is defined and equals the target
setting, `0` otherwise. -/
noncomputable def exactMatch (a : Option (TotalSetting Val')) (b : TotalSetting Val') : ℝ :=
  if a = some b then 1 else 0

/-- The expectation of a random variable that is `1` on the support of `P` is `1`. -/
theorem expectation_eq_one {ι : Type*} (P : PMF ι) (f : ι → ℝ) (hf : ∀ i ∈ P.support, f i = 1) :
    expectation P f = 1 := by
  have hterm : ∀ i, (P i).toReal * f i = (P i).toReal := by
    intro i
    by_cases hi : i ∈ P.support
    · rw [hf i hi, mul_one]
    · rw [(P.apply_eq_zero_iff i).2 hi]; simp
  unfold expectation
  simp_rw [hterm]
  rw [← ENNReal.tsum_toReal_eq P.apply_ne_top, P.tsum_coe, ENNReal.toReal_one]

/-- With unique solutions on both sides, Equation (3) says that `τ` sends the solution of `M_I` to
the solution of `M'_{I'}`. -/
theorem SolutionsCorrespond.tau_solve {τ : TotalSetting Val → Option (TotalSetting Val')}
    {M : CausalModel Val} {M' : CausalModel Val'} {I : Interventional Val}
    {I' : Interventional Val'} (h : SolutionsCorrespond τ M I M' I')
    (hu : ∃! v, v ∈ (M.intervene I).solutions) (hu' : ∃! v, v ∈ (M'.intervene I').solutions) :
    τ (M.intervene I).solve = some (M'.intervene I').solve := by
  have hmem : τ (M.intervene I).solve ∈ τ '' (M.intervene I).solutions :=
    Set.mem_image_of_mem τ ((M.intervene I).solve_mem hu.exists)
  rw [h] at hmem
  obtain ⟨w, hw, hτ⟩ := hmem
  rw [← hτ, (M'.intervene I').solve_eq hu' hw]

/-- With unique solutions on both sides, Equation (3) holds exactly when `τ` sends the solution
of `M_I` to the solution of `M'_{I'}`. This turns Equation (3) into a computation. -/
theorem solutionsCorrespond_iff_of_unique {τ : TotalSetting Val → Option (TotalSetting Val')}
    {M : CausalModel Val} {M' : CausalModel Val'} {I : Interventional Val}
    {I' : Interventional Val'}
    (hu : ∃! v, v ∈ (M.intervene I).solutions) (hu' : ∃! v, v ∈ (M'.intervene I').solutions) :
    SolutionsCorrespond τ M I M' I' ↔
      τ (M.intervene I).solve = some (M'.intervene I').solve := by
  refine ⟨fun h ↦ h.tau_solve hu hu', fun h ↦ ?_⟩
  have hS : (M.intervene I).solutions = {(M.intervene I).solve} := by
    ext w
    exact ⟨fun hw ↦ hu.unique hw ((M.intervene I).solve_mem hu.exists),
      fun hw ↦ hw ▸ (M.intervene I).solve_mem hu.exists⟩
  have hT : (M'.intervene I').solutions = {(M'.intervene I').solve} := by
    ext w
    exact ⟨fun hw ↦ hu'.unique hw ((M'.intervene I').solve_mem hu'.exists),
      fun hw ↦ hw ▸ (M'.intervene I').solve_mem hu'.exists⟩
  rw [SolutionsCorrespond, hS, hT, Set.image_singleton, Set.image_singleton, h]

/-- **Approximate transformation grades exact transformation.** Suppose the diagram of Equation (3)
commutes for every name in the support of `P`, and every intervened model on both sides has a
unique solution. Then the expected exact-match score is `1`. -/
theorem expectedScore_eq_one_of_correspond {ι : Type*} (P : PMF ι)
    (τ : TotalSetting Val → Option (TotalSetting Val'))
    (M : CausalModel Val) (M' : CausalModel Val')
    (realize : ι → Interventional Val) (target : ι → Interventional Val')
    (hunique : ∀ i, ∃! v, v ∈ (M.intervene (realize i)).solutions)
    (hunique' : ∀ i, ∃! v, v ∈ (M'.intervene (target i)).solutions)
    (hcomm : ∀ i ∈ P.support, SolutionsCorrespond τ M (realize i) M' (target i)) :
    approximationScore expectation P exactMatch τ M M' realize target = 1 := by
  apply expectation_eq_one
  intro i hi
  simp [exactMatch, (hcomm i hi).tau_solve (hunique i) (hunique' i)]

end CausalAbstraction
