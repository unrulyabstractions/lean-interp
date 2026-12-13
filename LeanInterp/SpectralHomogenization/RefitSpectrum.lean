import LeanInterp.BehaviorDynamics.RefitMixing

/-!
# The refit spectrum: order-`d` diversity is an exact eigenfunction

A model over `n` names is a probability vector `p`. One round of **refitting** draws `m`
independent names from `p` and refits the model to their empirical frequencies `p̂`. On
observables this round is the linear operator `retrainStep m` of `Retraining.lean`:
`(Q f)(p) = E f(p̂)`. This file computes part of its spectrum exactly.

The **order-`d` diversity** `D_d(p)` is the chance that `d` independent draws from `p` are all
distinct. It is the sum of `∏ₖ p(sₖ)` over the injective tuples `s` of `d` names. So `D_0 = 1`,
`D_1 = 1` on the simplex, and `D_2` is the Gini-Simpson index `GS(p) = 1 - ∑ pᵢ²`.

We show that `D_d` is an exact eigenfunction of the refit operator. Its eigenvalue is
`λ_d = m(m - 1)⋯(m - d + 1) / m^d = ∏_{j<d} (1 - j/m)`. The proof is a coupling. Write each
share of `p̂` as an average over the `m` draws. Then `D_d(p̂)` is the fraction of `d`-tuples of
draw positions whose names are all distinct. Draws at distinct positions are independent, so
such a tuple has distinct names with chance `D_d(p)`. A tuple that repeats a position never has
distinct names. Exactly `m(m - 1)⋯(m - d + 1)` of the `m^d` position tuples are injective.

So higher-order diversity dies first. The ratio `E D_{d+1} / E D_d` shrinks by `1 - d/m` per
round. The default behavior, a linear statistic, is kept exactly (`retrain_share_iterate`).

## Main declarations

* `orderDiversity`, `refitEigenvalue`: the statistic `D_d` and the eigenvalue `λ_d`.
* `retrain_orderDiversity`: **one round multiplies `D_d` by `λ_d`.**
* `retrainExpect_orderDiversity`: `t` rounds multiply it by `λ_d^t`.
* `refitEigenvalue_eq_prod`: `λ_d = ∏_{j<d} (1 - j/m)`.
* `orderDiversity_two_eq_giniSimpson`, `retrain_giniSimpson_of_orderDiversity`: `D_2 = GS`, and
  the case `d = 2` recovers `retrain_giniSimpson`.
* `orderDiversity_ratio_eq`, `tendsto_orderDiversity_ratio`: the ratio of consecutive orders.
* `mixRefit_orderDiversity`: with uniform mixing before each draw, `D_d` of the mixed model is
  again an eigenfunction. `refitStep_mixUniform_orderDiversity_ne` shows that the other order,
  mixing after the draw, does not give an eigenfunction.
* Open: `RetrainMonomialTriangular` (the triangular form on monomials) and
  `MixRefitOrderDiversityTriangular` (the spectrum `(1 - u)^d λ_d` with mixing after the draw).
  The eigenvalue-`1` functions are proved to be the affine ones in `RefitProjection.lean`
  (`retrain_fixed_iff_affine`).
-/

namespace LeanInterp.SpectralHomogenization

open Finset Filter Topology LeanInterp LeanInterp.Homogenization LeanInterp.BehaviorDynamics

variable {n m : ℕ}

/-! ### Order-`d` diversity and its eigenvalue -/

/-- **The order-`d` diversity** of a model `p`: the sum of `∏ₖ p(sₖ)` over the injective tuples
`s` of `d` names. On a probability vector it is the chance that `d` independent draws are all
distinct, and it equals `d!` times the elementary symmetric polynomial `e_d(p)`. -/
noncomputable def orderDiversity (d : ℕ) (p : Fin n → ℝ) : ℝ :=
  ∑ s : Fin d → Fin n, if Function.Injective s then ∏ k, p (s k) else 0

/-- **The refit eigenvalue** `λ_d = m(m - 1)⋯(m - d + 1) / m^d`: the fraction of the `m^d` tuples
of `d` draw positions that use `d` distinct positions. -/
noncomputable def refitEigenvalue (m d : ℕ) : ℝ := (m.descFactorial d : ℝ) / (m : ℝ) ^ d

/-- There are `m(m - 1)⋯(m - d + 1)` injective tuples of `d` positions among `m`. -/
theorem sum_injective_indicator (d m : ℕ) :
    ∑ j : Fin d → Fin m, (if Function.Injective j then (1 : ℝ) else 0) = m.descFactorial d := by
  rw [sum_boole, ← Fintype.card_subtype,
    Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _), Fintype.card_embedding_eq]
  simp

/-- **One more order costs the factor `1 - d/m`**: `λ_{d+1} = λ_d (1 - d/m)`. Past `d = m` both
sides are `0`. -/
theorem refitEigenvalue_succ (hm : 0 < m) (d : ℕ) :
    refitEigenvalue m (d + 1) = refitEigenvalue m d * (1 - d / m) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rcases le_or_gt d m with hdm | hdm
  · rw [refitEigenvalue, refitEigenvalue, Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub hdm]
    field_simp
    ring
  · have h0 : m.descFactorial d = 0 := Nat.descFactorial_eq_zero_iff_lt.2 hdm
    simp [refitEigenvalue, h0]

/-- **The eigenvalue as a product**: `λ_d = ∏_{j<d} (1 - j/m)`. -/
theorem refitEigenvalue_eq_prod (hm : 0 < m) (d : ℕ) :
    refitEigenvalue m d = ∏ j ∈ range d, (1 - (j : ℝ) / m) := by
  induction d with
  | zero => simp [refitEigenvalue]
  | succ d ih => rw [refitEigenvalue_succ hm, ih, prod_range_succ]

/-- The eigenvalue of order `2` is `1 - 1/m`, the Gini-Simpson rate of `retrain_giniSimpson`. -/
theorem refitEigenvalue_two (hm : 0 < m) : refitEigenvalue m 2 = 1 - 1 / m := by
  rw [refitEigenvalue_eq_prod hm]
  simp [prod_range_succ]

/-- The eigenvalue lies in `[0, 1]`: at most `m^d` of the position tuples are injective. -/
theorem refitEigenvalue_mem_Icc (hm : 0 < m) (d : ℕ) : refitEigenvalue m d ∈ Set.Icc 0 1 := by
  have hpow : (0 : ℝ) < (m : ℝ) ^ d := by positivity
  have hle : (m.descFactorial d : ℝ) ≤ (m : ℝ) ^ d := by
    exact_mod_cast Nat.descFactorial_le_pow m d
  exact ⟨by unfold refitEigenvalue; positivity, (div_le_one hpow).2 hle⟩

/-! ### The coupling -/

/-- **A product of shares of a refit, expanded over position tuples.** Each share `p̂_z(i)` is the
fraction of the `m` draws that name `i`. So `∏ₖ p̂_z(sₖ)` is `m^{-d}` times the number of tuples
`j` of `d` positions with `z(jₖ) = sₖ` for every `k`. -/
theorem prod_sampledMessage (z : Fin m → Fin n) {d : ℕ} (s : Fin d → Fin n) :
    ∏ k, sampledMessage z (s k) =
      (∑ j : Fin d → Fin m, ∏ k, if z (j k) = s k then (1 : ℝ) else 0) / (m : ℝ) ^ d := by
  simp only [sampledMessage, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [Fintype.prod_sum]

/-- **A repeated position never shows distinct names.** If the names `s` are distinct and the
positions `j` repeat, no sample `z` has `z(jₖ) = sₖ` for every `k`. -/
theorem prod_indicator_eq_zero {z : Fin m → Fin n} {d : ℕ} {s : Fin d → Fin n}
    {j : Fin d → Fin m} (hs : Function.Injective s) (hj : ¬ Function.Injective j) :
    ∏ k, (if z (j k) = s k then (1 : ℝ) else 0) = 0 := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, j a = j b ∧ a ≠ b := by
    simpa [Function.Injective] using hj
  by_cases ha : z (j a) = s a
  · refine prod_eq_zero (mem_univ b) (ite_eq_right fun hb => hne (hs ?_))
    rw [← ha, ← hb, hab]
  · exact prod_eq_zero (mem_univ a) (ite_eq_right ha)

/-- **Draws at distinct positions are independent.** For injective positions `j`, the chance that
draw `jₖ` names `sₖ` for every `k` is `∏ₖ p(sₖ)`. -/
theorem sum_sampleWeight_prod_indicator {p : Fin n → ℝ} (hp : ∑ i, p i = 1) {d : ℕ}
    {j : Fin d → Fin m} (hj : Function.Injective j) (s : Fin d → Fin n) :
    ∑ z : Fin m → Fin n, sampleWeight p z * ∏ k, (if z (j k) = s k then (1 : ℝ) else 0) =
      ∏ k, p (s k) := by
  classical
  -- Group the factors by the position they read: position `i` carries the tuple entries `k`
  -- with `j k = i`, at most one of them.
  set h : Fin m → Fin n → ℝ := fun i y =>
    ∏ k ∈ univ.filter (fun k => j k = i), (if y = s k then 1 else 0) with h_def
  have hsplit : ∀ z : Fin m → Fin n,
      ∏ k, (if z (j k) = s k then (1 : ℝ) else 0) = ∏ i, h i (z i) := fun z => by
    rw [← Finset.prod_fiberwise univ j (fun k => if z (j k) = s k then (1 : ℝ) else 0)]
    refine prod_congr rfl fun i _ => prod_congr rfl fun k hk => ?_
    rw [(mem_filter.1 hk).2]
  have hcoord : ∀ i, ∑ y, p y * h i y = ∏ k ∈ univ.filter (fun k => j k = i), p (s k) := by
    intro i
    rcases (univ.filter fun k => j k = i).eq_empty_or_nonempty with he | ⟨k, hk⟩
    · simp only [h_def, he, prod_empty, mul_one, hp]
    · have hsingle : univ.filter (fun k' => j k' = i) = {k} := by
        ext k'
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun hk' => hj (hk'.trans (mem_filter.1 hk).2.symm),
          fun hk' => hk' ▸ (mem_filter.1 hk).2⟩
      simp only [h_def, hsingle, prod_singleton, mul_ite, mul_one, mul_zero, sum_ite_eq',
        mem_univ, ↓reduceIte]
  simp only [sampleWeight, hsplit]
  rw [sum_prod_mul_prod (fun _ y => p y) h]
  simp only [hcoord]
  exact Finset.prod_fiberwise univ j (fun k => p (s k))

/-! ### The eigenfunction -/

/-- **One round multiplies the order-`d` diversity by `λ_d`** (target S1(a)):
`E D_d(p̂) = λ_d D_d(p)` with `λ_d = m(m - 1)⋯(m - d + 1) / m^d`. The start only needs total
mass `1`. -/
theorem retrain_orderDiversity (d : ℕ) {p : Fin n → ℝ} (hp : ∑ i, p i = 1) :
    retrainStep m (orderDiversity d) p = refitEigenvalue m d * orderDiversity d p := by
  have hterm : ∀ s : Fin d → Fin n, Function.Injective s →
      ∑ z : Fin m → Fin n, sampleWeight p z * ∏ k, sampledMessage z (s k) =
        refitEigenvalue m d * ∏ k, p (s k) := by
    intro s hs
    have hj : ∀ j : Fin d → Fin m,
        ∑ z : Fin m → Fin n, sampleWeight p z * ∏ k, (if z (j k) = s k then (1 : ℝ) else 0) =
          (if Function.Injective j then (1 : ℝ) else 0) * ∏ k, p (s k) := fun j => by
      by_cases hj : Function.Injective j
      · rw [ite_eq_left hj, one_mul, sum_sampleWeight_prod_indicator hp hj]
      · simp only [prod_indicator_eq_zero hs hj, mul_zero, sum_const_zero, ite_eq_right hj,
          zero_mul]
    have hswap : ∑ z : Fin m → Fin n, sampleWeight p z * ∏ k, sampledMessage z (s k) =
        (∑ j : Fin d → Fin m, ∑ z : Fin m → Fin n,
          sampleWeight p z * ∏ k, (if z (j k) = s k then (1 : ℝ) else 0)) / (m : ℝ) ^ d := by
      simp only [prod_sampledMessage, mul_div_assoc', ← sum_div, mul_sum]
      rw [sum_comm]
    rw [hswap]
    simp only [hj, ← sum_mul, sum_injective_indicator, refitEigenvalue]
    ring
  simp only [retrainStep, orderDiversity, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : Function.Injective s
  · simp only [ite_eq_left hs]
    exact hterm s hs
  · simp only [ite_eq_right hs, mul_zero, sum_const_zero]

/-- **`t` rounds multiply the order-`d` diversity by `λ_d^t`** (target S1(a), iterated):
`E D_d(p_t) = λ_d^t D_d(p₀)`. -/
theorem retrainExpect_orderDiversity (hm : 0 < m) (d t : ℕ) {p : Fin n → ℝ}
    (hp : ∑ i, p i = 1) :
    retrainExpect m t (orderDiversity d) p = refitEigenvalue m d ^ t * orderDiversity d p := by
  induction t generalizing p with
  | zero => simp
  | succ t ih =>
    rw [retrainExpect_succ]
    simp only [fun z => ih (sum_sampledMessage hm z)]
    simp only [mul_left_comm (sampleWeight p _), ← mul_sum]
    change refitEigenvalue m d ^ t * retrainStep m (orderDiversity d) p = _
    rw [retrain_orderDiversity d hp]
    ring

/-! ### Low orders -/

/-- **Order `0` is the constant `1`**: the empty tuple is injective and its product is `1`. -/
theorem orderDiversity_zero (p : Fin n → ℝ) : orderDiversity 0 p = 1 := by
  simp [orderDiversity, Function.injective_of_subsingleton]

/-- **Order `1` is the total mass**: every one-name tuple is injective. -/
theorem orderDiversity_one (p : Fin n → ℝ) : orderDiversity 1 p = ∑ i, p i := by
  simp only [orderDiversity, Function.injective_of_subsingleton, ↓reduceIte,
    Fin.prod_univ_one]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun _ => rfl

/-- **Orders past the number of names vanish**: there is no injective tuple of `d > n` names. -/
theorem orderDiversity_eq_zero_of_lt {d : ℕ} (hd : n < d) (p : Fin n → ℝ) :
    orderDiversity d p = 0 := by
  refine sum_eq_zero fun s _ => ite_eq_right fun hs => ?_
  have := Fintype.card_le_of_injective s hs
  simp only [Fintype.card_fin] at this
  omega

/-- A pair of names is injective exactly when its two names differ. -/
theorem injective_finTwo_iff {α : Type*} (s : Fin 2 → α) :
    Function.Injective s ↔ s 0 ≠ s 1 := by
  refine ⟨fun h h01 => absurd (h h01) (by decide), fun h a b hab => ?_⟩
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd hab h
  · exact absurd hab.symm h
  · rfl

/-- **Order `2` is the Gini-Simpson index** on the simplex: `D_2(p) = ∑_{a ≠ b} p_a p_b =
1 - ∑ pᵢ²`. -/
theorem orderDiversity_two_eq_giniSimpson {p : Fin n → ℝ} (hp : ∑ i, p i = 1) :
    orderDiversity 2 p = giniSimpson p := by
  have hpairs : orderDiversity 2 p = ∑ a, ∑ b, (p a * p b - if a = b then p a * p b else 0) := by
    rw [orderDiversity, ← (piFinTwoEquiv fun _ => Fin n).symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · subst hab
      simp [injective_finTwo_iff]
    · simp [injective_finTwo_iff, hab, Fin.prod_univ_two]
  have hrow : ∀ a, ∑ b, (p a * p b - if a = b then p a * p b else 0) = p a - p a ^ 2 :=
    fun a => by
      rw [sum_sub_distrib, ← mul_sum, hp, sum_ite_eq, ite_eq_left (mem_univ a)]
      ring
  rw [hpairs, sum_congr rfl fun a _ => hrow a, sum_sub_distrib, hp, giniSimpson]

/-- **The case `d = 2` recovers `retrain_giniSimpson`**: one round multiplies the Gini-Simpson
index by `λ_2 = 1 - 1/m`. The proof goes through the spectrum, not through second moments. -/
theorem retrain_giniSimpson_of_orderDiversity (hm : 0 < m) {p : Fin n → ℝ}
    (hp : ∑ i, p i = 1) : retrainStep m giniSimpson p = (1 - 1 / m) * giniSimpson p := by
  have hcongr : retrainStep m giniSimpson p = retrainStep m (orderDiversity 2) p :=
    sum_congr rfl fun z _ => by
      rw [orderDiversity_two_eq_giniSimpson (sum_sampledMessage hm z)]
  rw [hcongr, retrain_orderDiversity 2 hp, refitEigenvalue_two hm,
    orderDiversity_two_eq_giniSimpson hp]

/-! ### Higher-order diversity dies first -/

/-- **The ratio of consecutive orders shrinks by `1 - d/m` per round** (target S1(d)): for
`d < m`, `E D_{d+1}(p_t) / E D_d(p_t) = (1 - d/m)^t · D_{d+1}(p₀) / D_d(p₀)`. -/
theorem orderDiversity_ratio_eq (hm : 0 < m) {d : ℕ} (hd : d < m) (t : ℕ) {p : Fin n → ℝ}
    (hp : ∑ i, p i = 1) :
    retrainExpect m t (orderDiversity (d + 1)) p / retrainExpect m t (orderDiversity d) p =
      (1 - d / m) ^ t * (orderDiversity (d + 1) p / orderDiversity d p) := by
  have hl : refitEigenvalue m d ^ t ≠ 0 := by
    refine pow_ne_zero t (div_ne_zero ?_ (pow_ne_zero d (by exact_mod_cast hm.ne')))
    exact_mod_cast fun h => absurd (Nat.descFactorial_eq_zero_iff_lt.1 h) (by omega)
  rw [retrainExpect_orderDiversity hm _ _ hp, retrainExpect_orderDiversity hm _ _ hp,
    refitEigenvalue_succ hm, mul_pow, mul_assoc, mul_div_mul_left _ _ hl, mul_div_assoc]

/-- **The ratio of consecutive orders tends to `0`** for `1 ≤ d < m`: order `d + 1` dies
faster than order `d`. -/
theorem tendsto_orderDiversity_ratio (hm : 0 < m) {d : ℕ} (hd1 : 1 ≤ d) (hd : d < m)
    {p : Fin n → ℝ} (hp : ∑ i, p i = 1) :
    Tendsto (fun t => retrainExpect m t (orderDiversity (d + 1)) p /
      retrainExpect m t (orderDiversity d) p) atTop (𝓝 0) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hr0 : 0 ≤ 1 - (d : ℝ) / m := by
    rw [sub_nonneg, div_le_one hmR]; exact_mod_cast hd.le
  have hr1 : 1 - (d : ℝ) / m < 1 := by
    have : (0 : ℝ) < d / m := div_pos (by exact_mod_cast hd1) hmR
    linarith
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const
    (orderDiversity (d + 1) p / orderDiversity d p)
  rw [zero_mul] at hlim
  exact hlim.congr fun t => (orderDiversity_ratio_eq hm hd t hp).symm

/-! ### Mixing with the uniform distribution -/

/-- **Mixing, then drawing, keeps the eigenfunction** (target S1(c), corrected). Consider the
chain that mixes the model with the uniform distribution, `p ↦ (1 - u) p + u/n`, and then draws
and refits. One round from `p` multiplies `D_d` of the mixed model by `λ_d`. The library's
`refitStep (mixUniform u)` applies the two steps in the other order. Its operator is
`f ↦ Q(f ∘ mix)`, while this chain has `f ↦ (Q f) ∘ mix`. Such products in two orders have the
same nonzero eigenvalues, which we do not prove here. `D_d` itself is not an eigenfunction of the
other order (`refitStep_mixUniform_orderDiversity_ne`). -/
theorem mixRefit_orderDiversity (hn : 0 < n) (u : ℝ) (d : ℕ) {p : Fin n → ℝ}
    (hp : ∑ i, p i = 1) :
    retrainStep m (orderDiversity d) (mixUniform u p) =
      refitEigenvalue m d * orderDiversity d (mixUniform u p) :=
  retrain_orderDiversity d (sum_mixUniform hn u hp)

/-- **Drawing, then mixing, does not keep the eigenfunction.** With two names, two draws and
rate `u = 1/2`, one round of `refitStep (mixUniform u)` from the fair pair gives
`E D_2 = 7/16`, while `λ_2 · D_2((1 - u) p + u/n) = 1/4`. So the identity
`refitStep (mixUniform u) m D_d p = λ_d D_d((1 - u) p + u/n)` fails. -/
theorem refitStep_mixUniform_orderDiversity_ne :
    refitStep (mixUniform (1 / 2)) 2 (orderDiversity 2) fairPair = 7 / 16 ∧
      refitEigenvalue 2 2 * orderDiversity 2 (mixUniform (1 / 2) fairPair) = 1 / 4 := by
  have hfair : ∑ i, fairPair i = 1 := fairPair_isProbabilityVector.2
  have hcongr : refitStep (mixUniform (1 / 2)) 2 (orderDiversity 2) fairPair =
      refitStep (mixUniform (1 / 2)) 2 giniSimpson fairPair :=
    sum_congr rfl fun z _ => by
      rw [orderDiversity_two_eq_giniSimpson
        (sum_mixUniform (by norm_num) _ (sum_sampledMessage (by norm_num) z))]
  have hmix : mixUniform (1 / 2) fairPair = fairPair := by
    funext i
    fin_cases i <;> norm_num [mixUniform, fairPair]
  refine ⟨?_, ?_⟩
  · rw [hcongr, mixRound_giniSimpson (by norm_num) (by norm_num) _ hfair]
    norm_num [mixContraction, mixInflow, giniSimpson, fairPair, Fin.sum_univ_two]
  · rw [hmix, orderDiversity_two_eq_giniSimpson hfair, refitEigenvalue_two (by norm_num)]
    norm_num [giniSimpson, fairPair, Fin.sum_univ_two]

/-! ### Open: the triangular form -/

/-- **Open: the refit operator is triangular on monomials** (target S1(b)). For every exponent
vector `α` of total degree `d`, one round sends the monomial `p^α` to `λ_d p^α` plus a polynomial
of lower degree, on the simplex. So on polynomials of degree at most `d` the spectrum is
`{λ_0, …, λ_d}`. The full grid spectrum was checked numerically for five pairs `(m, n)`. The
eigenvalue-`1` half of target S1(b) does not need this form and is proved:
`retrain_fixed_iff_affine` shows that for `m ≥ 2` the functions fixed by refitting are exactly
the affine ones, the linear functionals of the default. -/
def RetrainMonomialTriangular : Prop :=
  ∀ (n m : ℕ) (α : Fin n → ℕ), ∃ q : MvPolynomial (Fin n) ℝ,
    (q = 0 ∨ q.totalDegree < ∑ i, α i) ∧ ∀ p : Fin n → ℝ, ∑ i, p i = 1 →
      retrainStep m (fun x => ∏ i, x i ^ α i) p =
        refitEigenvalue m (∑ i, α i) * ∏ i, p i ^ α i + MvPolynomial.eval p q

/-- **Open: mixing after the draw is triangular on the order diversities** (target S1(c)). One
round of `refitStep (mixUniform u)` sends `D_d` to `(1 - u)^d λ_d D_d` plus a combination of
`D_0, …, D_{d-1}`. The diagonal `(1 - u)^d λ_d` is then the spectrum of the mixing chain, which
was checked numerically on the full grid. The case `d = 2` is `mixRound_giniSimpson`. -/
def MixRefitOrderDiversityTriangular : Prop :=
  ∀ (n m d : ℕ) (u : ℝ), 0 < n → ∃ c : ℕ → ℝ, ∀ p : Fin n → ℝ, ∑ i, p i = 1 →
    refitStep (mixUniform u) m (orderDiversity d) p =
      (1 - u) ^ d * refitEigenvalue m d * orderDiversity d p +
        ∑ k ∈ range d, c k * orderDiversity k p

/-! ### Sanity check -/

/-- **Sanity check for the hypotheses** of this file: they hold in a non-degenerate case. The
uniform model on three names has total mass `1`, positive diversity of orders `2` and `3`, and
with `m = 3` draws the eigenvalues `λ_2 = 2/3` and `λ_3 = 2/9` lie strictly between `0` and
`1`. -/
theorem refitSpectrum_hypotheses :
    (∑ i : Fin 3, (fun _ => (1 : ℝ) / 3) i = 1) ∧
      0 < orderDiversity 2 (fun _ : Fin 3 => (1 : ℝ) / 3) ∧
      0 < orderDiversity 3 (fun _ : Fin 3 => (1 : ℝ) / 3) ∧
      refitEigenvalue 3 2 = 2 / 3 ∧ refitEigenvalue 3 3 = 2 / 9 := by
  have hsum : ∑ i : Fin 3, (fun _ => (1 : ℝ) / 3) i = 1 := by norm_num
  have hid : Function.Injective (id : Fin 3 → Fin 3) := Function.injective_id
  refine ⟨hsum, ?_, ?_, ?_, ?_⟩
  · rw [orderDiversity_two_eq_giniSimpson hsum]
    norm_num [giniSimpson]
  · refine sum_pos' (fun s _ => ?_) ⟨id, mem_univ _, ?_⟩
    · split_ifs <;> positivity
    · rw [ite_eq_left hid]; positivity
  · rw [refitEigenvalue_eq_prod (by norm_num)]; norm_num [prod_range_succ]
  · rw [refitEigenvalue_eq_prod (by norm_num)]; norm_num [prod_range_succ]

end LeanInterp.SpectralHomogenization
