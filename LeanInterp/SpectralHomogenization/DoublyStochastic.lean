import LeanInterp.SpectralHomogenization.LearnedKernel
import LeanInterp.Homogenization.PopulationsVariance

/-!
# Linear smoothing never lowers diversity, and contracts toward the stationary law

We prove parts of target S2 (d) and (e) of the spectral design, for a law `ν` on prompts moved by
a kernel `S` (the row vector `ν S`).

* **Doubly stochastic kernels raise diversity.** If every row and every column of `S` sums to
  one, the Gini-Simpson index and the Shannon entropy of `ν S` are at least those of `ν`
  (`giniSimpson_vecMul_ge`, `shannonEntropy_vecMul_ge`). Each entry of `ν S` is an average of the
  entries of `ν`, and both indices are sums of a concave function of the entries.
* **Data processing toward the stationary law.** For a kernel reversible for a positive law `π`,
  the KL divergence to `π` never rises (`klDiv_vecMul_le`). The `χ²` divergence shrinks by `c²`
  per step, where `c` bounds the quadratic form of the centered symmetrization, so `c = λ_*`
  works (`chiSq_vecMul_pow_le`).

The general statement for every symmetric quasi-concave diversity (Rényi entropies and Hill
numbers of every order) goes through Birkhoff's theorem and is left open
(`DoublyStochasticDiversityNoGo`). The KL contraction for a non-reversible stationary kernel is
also left open (`StationaryKLContraction`).

## Main declarations

* `IsDoublyStochastic`, `giniSimpson_vecMul_ge`, `shannonEntropy_vecMul_ge`.
* `chiSq`, `klDiv_vecMul_le`, `chiSq_vecMul_pow_le`.
* `DoublyStochasticDiversityNoGo`, `StationaryKLContraction`: open statements.
-/

namespace LeanInterp.SpectralHomogenization

open Matrix Finset LeanInterp LeanInterp.Homogenization

/-! ### Doubly stochastic kernels -/

section Doubly

variable {X : Type*} [Fintype X]

/-- **A doubly stochastic kernel**: stochastic, and every column also sums to one. It moves mass
around without favoring any prompt. -/
def IsDoublyStochastic (S : Matrix X X ℝ) : Prop :=
  IsStochastic S ∧ ∀ u, ∑ x, S x u = 1

/-- Each entry of `ν S` is an average of the entries of `ν`: Jensen's inequality for a concave
function `φ` on `[0, ∞)` gives `∑_y φ((ν S)_y) ≥ ∑_x φ(ν_x)`. -/
theorem sum_concave_vecMul_ge {S : Matrix X X ℝ} (hS : IsDoublyStochastic S) {φ : ℝ → ℝ}
    (hφ : ConcaveOn ℝ (Set.Ici 0) φ) {ν : X → ℝ} (hν : ∀ x, 0 ≤ ν x) :
    ∑ x, φ (ν x) ≤ ∑ y, φ ((ν ᵥ* S) y) := by
  have hcol : ∀ y, ∑ x, S x y * φ (ν x) ≤ φ ((ν ᵥ* S) y) := fun y => by
    have h := hφ.le_map_sum (t := univ) (w := fun x => S x y) (p := ν)
      (fun x _ => hS.1.1 x y) (hS.2 y) fun x _ => Set.mem_Ici.2 (hν x)
    simpa only [smul_eq_mul, vecMul, dotProduct, mul_comm (ν _)] using h
  calc ∑ x, φ (ν x) = ∑ x, ∑ y, S x y * φ (ν x) := by
        simp only [← sum_mul, hS.1.2, one_mul]
    _ = ∑ y, ∑ x, S x y * φ (ν x) := sum_comm
    _ ≤ ∑ y, φ ((ν ᵥ* S) y) := sum_le_sum fun y _ => hcol y

/-- **S2 (d), Shannon entropy.** A doubly stochastic kernel never lowers the Shannon entropy of a
nonnegative vector. -/
theorem shannonEntropy_vecMul_ge {S : Matrix X X ℝ} (hS : IsDoublyStochastic S) {ν : X → ℝ}
    (hν : ∀ x, 0 ≤ ν x) : shannonEntropy ν ≤ shannonEntropy (ν ᵥ* S) :=
  sum_concave_vecMul_ge hS Real.concaveOn_negMulLog hν

/-- **S2 (d), Gini-Simpson.** A doubly stochastic kernel never lowers the Gini-Simpson index
`1 − ∑ νᵢ²` of a nonnegative vector. -/
theorem giniSimpson_vecMul_ge {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsDoublyStochastic S)
    {ν : Fin n → ℝ} (hν : ∀ x, 0 ≤ ν x) : giniSimpson ν ≤ giniSimpson (ν ᵥ* S) := by
  have h := sum_concave_vecMul_ge hS (φ := fun t => -t ^ 2) (convexOn_pow 2).neg hν
  simp only [sum_neg_distrib, neg_le_neg_iff] at h
  simp only [giniSimpson]
  linarith

/-- **S2 (d), the general no-go, open.** Every symmetric quasi-concave function of a law (Rényi
entropies and Hill numbers of every order among them) is at least as large at `ν S` as at `ν`,
for every doubly stochastic `S`. The route is Birkhoff's theorem: `ν S` is an average of
permutations of `ν`. The design's check found no violation on 2000 Sinkhorn kernels. -/
def DoublyStochasticDiversityNoGo : Prop :=
  ∀ (n : ℕ) (D : (Fin n → ℝ) → ℝ),
    QuasiconcaveOn ℝ {ν | ∀ x, 0 ≤ ν x} D →
    (∀ (σ : Equiv.Perm (Fin n)) ν, D (ν ∘ σ) = D ν) →
    ∀ S : Matrix (Fin n) (Fin n) ℝ, IsDoublyStochastic S →
    ∀ ν : Fin n → ℝ, (∀ x, 0 ≤ ν x) → D ν ≤ D (ν ᵥ* S)

end Doubly

/-! ### Contraction toward the stationary law -/

section Stationary

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The `χ²` divergence** `χ²(ν ‖ π) = ∑ₓ ν(x)²/π(x) − 1`. -/
noncomputable def chiSq (π ν : X → ℝ) : ℝ := ∑ x, ν x ^ 2 / π x - 1

omit [DecidableEq X] in
/-- For a reversible kernel, the density of `ν S` with respect to `π` is `S` applied to the
density of `ν`. -/
theorem density_vecMul {π : X → ℝ} (hπ : ∀ x, 0 < π x) {S : Matrix X X ℝ}
    (hrev : IsReversible π S) (ν : X → ℝ) (y : X) :
    (ν ᵥ* S) y / π y = (S *ᵥ fun x => ν x / π x) y := by
  simp only [vecMul, dotProduct, mulVec, sum_div]
  refine sum_congr rfl fun x _ => ?_
  have hx := (hπ x).ne'
  have hy := (hπ y).ne'
  have h := hrev x y
  field_simp
  linear_combination ν x * h

omit [DecidableEq X] in
/-- **S2 (e), KL.** For a kernel stochastic and reversible for a positive law `π`, the KL
divergence to `π` never rises: `KL(ν S ‖ π) ≤ KL(ν ‖ π)` for every nonnegative `ν`. The map
`t ↦ t log t` is convex, and the density moves by an average. -/
theorem klDiv_vecMul_le {π : X → ℝ} (hπ : ∀ x, 0 < π x) {S : Matrix X X ℝ}
    (hS : IsStochastic S) (hrev : IsReversible π S) {ν : X → ℝ} (hν : ∀ x, 0 ≤ ν x) :
    klDiv (ν ᵥ* S) π ≤ klDiv ν π := by
  have hform : ∀ ρ : X → ℝ, klDiv ρ π = ∑ x, π x * ((ρ x / π x) * Real.log (ρ x / π x)) :=
    fun ρ => sum_congr rfl fun x _ => by
      have hx := (hπ x).ne'
      field_simp
  set h : X → ℝ := fun x => ν x / π x
  have hh : ∀ x, 0 ≤ h x := fun x => div_nonneg (hν x) (hπ x).le
  have hstat := vecMul_of_reversible hrev (by
    funext x; simpa [mulVec, dotProduct, constOne] using hS.2 x)
  have hjensen : ∀ y, ((S *ᵥ h) y) * Real.log ((S *ᵥ h) y) ≤
      ∑ x, S y x * (h x * Real.log (h x)) :=
    fun y => by
      have hc := Real.convexOn_mul_log.map_sum_le (t := univ) (w := fun x => S y x) (p := h)
        (fun x _ => hS.1 y x) (hS.2 y) fun x _ => Set.mem_Ici.2 (hh x)
      simpa only [smul_eq_mul, mulVec, dotProduct] using hc
  rw [hform, hform]
  simp only [density_vecMul hπ hrev]
  calc ∑ y, π y * ((S *ᵥ h) y * Real.log ((S *ᵥ h) y))
      ≤ ∑ y, π y * ∑ x, S y x * (h x * Real.log (h x)) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hjensen y) (hπ y).le
    _ = ∑ x, (∑ y, π y * S y x) * (h x * Real.log (h x)) := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ = ∑ x, π x * (h x * Real.log (h x)) := by
        refine sum_congr rfl fun x _ => ?_
        have := congrFun hstat x
        simp only [vecMul, dotProduct] at this
        rw [this]

omit [DecidableEq X] in
/-- `χ²` is the weighted squared norm of the density minus one, for a law `ν` and `∑ π = 1`. -/
theorem chiSq_eq_weightedNormSq {π : X → ℝ} (hπ : ∀ x, 0 < π x) (hπ1 : ∑ x, π x = 1)
    {ν : X → ℝ} (hν1 : ∑ x, ν x = 1) :
    chiSq π ν = weightedNormSq π fun x => ν x / π x - 1 := by
  simp only [chiSq, weightedNormSq]
  have hterm : ∀ x, π x * (ν x / π x - 1) ^ 2 = ν x ^ 2 / π x - 2 * ν x + π x := fun x => by
    have := (hπ x).ne'
    field_simp
    ring
  rw [sum_congr rfl fun x _ => hterm x, sum_add_distrib, sum_sub_distrib, ← mul_sum, hν1, hπ1]
  ring

/-- **S2 (e), `χ²`.** For a kernel stochastic and reversible for a positive law `π`, whose
centered symmetrization has quadratic form bounded by `c` (for example `c = λ_*`), the `χ²`
divergence of a law shrinks by `c²` per step: `χ²(ν Sᵗ ‖ π) ≤ c^{2t} χ²(ν ‖ π)`. -/
theorem chiSq_vecMul_pow_le {π : X → ℝ} (hπ : ∀ x, 0 < π x) (hπ1 : ∑ x, π x = 1)
    {S : Matrix X X ℝ} (hS : IsStochastic S) (hrev : IsReversible π S) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ v : X → ℝ, |v ⬝ᵥ (centeredSymmetrize π S *ᵥ v)| ≤ c * (v ⬝ᵥ v)) {ν : X → ℝ}
    (hν1 : ∑ x, ν x = 1) (t : ℕ) :
    chiSq π (ν ᵥ* S ^ t) ≤ (c ^ 2) ^ t * chiSq π ν := by
  have hone : S *ᵥ constOne = constOne := by
    funext x; simpa [mulVec, dotProduct, constOne] using hS.2 x
  have hstat := vecMul_of_reversible hrev hone
  have hmass : ∀ s : ℕ, ∑ x, (ν ᵥ* S ^ s) x = 1 := fun s => by
    have h1 := (hS.pow s).2
    simp only [vecMul, dotProduct]
    rw [sum_comm]
    simp only [← mul_sum, h1, mul_one, hν1]
  have hpow1 : ∀ s : ℕ, (S ^ s) *ᵥ constOne = constOne := by
    intro s
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, ← mulVec_mulVec, hone, ih]
  -- the density minus one, which has mean zero
  set g : X → ℝ := fun x => ν x / π x - 1
  have hg : ∀ s : ℕ, (fun x => (ν ᵥ* S ^ s) x / π x - 1) = (S ^ s) *ᵥ g := fun s => by
    have hgeq : g = (fun x => ν x / π x) - constOne := rfl
    rw [hgeq, mulVec_sub, hpow1]
    funext y
    rw [density_vecMul hπ (hrev.pow s)]
    rfl
  have hmean : ∀ f : X → ℝ, ∑ x, π x * f x = 0 → ∑ x, π x * (S *ᵥ f) x = 0 := fun f hf => by
    simp only [mulVec, dotProduct, mul_sum]
    rw [sum_comm]
    have : ∀ u, ∑ x, π x * (S x u * f u) = π u * f u := fun u => by
      have := congrFun hstat u
      simp only [vecMul, dotProduct] at this
      rw [← this, sum_mul]
      exact sum_congr rfl fun x _ => by ring
    simp only [this, hf]
  have hg0 : ∑ x, π x * g x = 0 := by
    simp only [g, mul_sub, mul_one, sum_sub_distrib, hπ1]
    rw [sum_congr rfl fun x _ => mul_div_cancel₀ (ν x) (hπ x).ne', hν1, sub_self]
  have hpowmean : ∀ s : ℕ, ∑ x, π x * ((S ^ s) *ᵥ g) x = 0 := fun s => by
    induction s with
    | zero => simpa using hg0
    | succ s ih => rw [pow_succ', ← mulVec_mulVec]; exact hmean _ ih
  have hstep : ∀ s : ℕ, weightedNormSq π ((S ^ s) *ᵥ g) ≤ (c ^ 2) ^ s * weightedNormSq π g :=
    fun s => by
      induction s with
      | zero => simp
      | succ s ih =>
        rw [pow_succ', ← mulVec_mulVec]
        calc weightedNormSq π (S *ᵥ ((S ^ s) *ᵥ g))
            ≤ c ^ 2 * weightedNormSq π ((S ^ s) *ᵥ g) :=
              weightedNormSq_le_of_centered hπ hrev hc0 hc (hpowmean s)
          _ ≤ c ^ 2 * ((c ^ 2) ^ s * weightedNormSq π g) :=
              mul_le_mul_of_nonneg_left ih (sq_nonneg c)
          _ = (c ^ 2) ^ (s + 1) * weightedNormSq π g := by ring
  rw [chiSq_eq_weightedNormSq hπ hπ1 (hmass t), chiSq_eq_weightedNormSq hπ hπ1 hν1, hg t]
  exact hstep t

/-- **S2 (e), KL without reversibility, open.** For every stochastic `S` with `πS = π` and
positive `π`, `KL(ν S ‖ π) ≤ KL(ν ‖ π)` for every law `ν`. We prove it for reversible kernels
(`klDiv_vecMul_le`). The general case needs the time reversal of `S`. -/
def StationaryKLContraction : Prop :=
  ∀ (n : ℕ) (π : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ), (∀ x, 0 < π x) → IsStochastic S →
    π ᵥ* S = π → ∀ ν : Fin n → ℝ, (∀ x, 0 ≤ ν x) → klDiv (ν ᵥ* S) π ≤ klDiv ν π

end Stationary

/-! ### Sanity instance -/

/-- **Sanity: the lazy swap is doubly stochastic, and it raises diversity.** It moves the law
`(1, 0)` to `(3/4, 1/4)`: the Gini-Simpson index rises from `0` to `3/8`. -/
theorem lazySwap_doublyStochastic_sanity :
    IsDoublyStochastic lazySwap ∧ giniSimpson ![1, 0] = 0 ∧
      giniSimpson (![1, 0] ᵥ* lazySwap) = 3 / 8 := by
  refine ⟨⟨(lazySwap_sanity).1, fun u => ?_⟩, ?_, ?_⟩
  · fin_cases u <;> norm_num [lazySwap, Fin.sum_univ_two]
  · norm_num [giniSimpson, Fin.sum_univ_two]
  · norm_num [giniSimpson, lazySwap, vecMul, dotProduct, Fin.sum_univ_two]

end LeanInterp.SpectralHomogenization
