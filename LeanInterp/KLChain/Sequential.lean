import LeanInterp.KLChain.TwoStage
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# The chain rule for KL divergence on sequences

A text, a run of a swarm, or any process that emits one symbol at a time from a finite alphabet
`α` is a law on sequences `Fin T → α`. It is built step by step from **kernels**: at time `t`,
given the prefix `x : Fin t → α` of the symbols so far, the next symbol has law `K t x`. The
kernel at time `0` takes the empty prefix, so it is the law of the first symbol. The law of the
first `T` symbols multiplies the kernels along the sequence:

`P(x₀, …, x_{T-1}) = K₀(x₀) K₁(x₁ | x₀) ⋯ K_{T-1}(x_{T-1} | x₀ … x_{T-2})`.

The prefixes of length `t` are the nodes at depth `t` of a finite tree, the prefix tree.

**Notation.** In Lean, `P` and `Q` are kernel families: `P t x` is the kernel at time `t` and
prefix `x`, written `P_t(· | x)` below. The law of the first `T` symbols that `P` builds is
`seqLaw P T`, written `P_T`. The **chain rule** says that the KL divergence between two such laws
is the expected sum of the divergences of the kernels, each taken at the prefix drawn from the
first law:

`D(P_T ‖ Q_T) = ∑_{t < T} E_{x ∼ P_T} [ D(P_t(· | x₀ … x_{t-1}) ‖ Q_t(· | x₀ … x_{t-1})) ]`.

We need `Q` to put weight wherever `P` does at every step (absolute continuity), because
`klDiv` uses the convention `ln (p / 0) = 0`. Full support of `Q`'s kernels is enough.

The law is given twice: as a real vector (`seqLaw`), where the chain rule is proved, and as a
Mathlib `PMF` built by `bind` (`seqPMF`), the form in which the swarm model of
`SwarmCollusion.Run` builds its runs. `seqPMF_toReal` moves between them.

## Main declarations

* `KLChain.seqLaw`, `KLChain.seqLaw_snoc`, `KLChain.sum_seqLaw`: the law and its total mass.
* `KLChain.sum_seqLaw_mul_prefix`: the prefix of length `t` of a `P`-sequence has law `seqLaw P t`.
* `KLChain.klDiv_seqLaw`: **the chain rule**, with prefix laws.
* `KLChain.klDiv_seqLaw_eq_sum_expect`: the chain rule, with expectations over whole sequences.
* `KLChain.seqPMF`, `KLChain.seqPMF_toReal`: the `PMF` form.
* `KLChain.seqPMF_map`: a law of sequences seen through a symbolwise map is again a law built
  from kernels, when the kernels' images depend only on the image of the prefix.
-/

namespace LeanInterp.KLChain

open Finset Real

variable {α : Type*}

/-! ### The law of a sequence, as a real vector -/

/-- **The law of the first `T` symbols**, built from the kernels `K t x a`, the probability that
symbol `t` is `a` given the prefix `x`. The empty sequence has probability `1`, and each further
symbol multiplies by its kernel at the prefix before it. -/
def seqLaw (K : (t : ℕ) → (Fin t → α) → α → ℝ) : (T : ℕ) → (Fin T → α) → ℝ
  | 0 => fun _ => 1
  | T + 1 => fun x => seqLaw K T (Fin.init x) * K T (Fin.init x) (x (Fin.last T))

/-- The empty sequence has probability `1`. -/
@[simp] theorem seqLaw_zero (K : (t : ℕ) → (Fin t → α) → α → ℝ) (x : Fin 0 → α) :
    seqLaw K 0 x = 1 :=
  rfl

/-- **One more symbol multiplies by its kernel**: `P(x, a) = P(x) K_T(a | x)`. -/
theorem seqLaw_snoc (K : (t : ℕ) → (Fin t → α) → α → ℝ) (T : ℕ) (x : Fin T → α) (a : α) :
    seqLaw K (T + 1) (Fin.snoc x a : Fin (T + 1) → α) = seqLaw K T x * K T x a := by
  simp only [seqLaw, Fin.init_snoc, Fin.snoc_last]

/-- A sequence of length `T + 1` is a sequence of length `T` with one more symbol at the end. -/
def snocPairEquiv (α : Type*) (T : ℕ) : (Fin T → α) × α ≃ (Fin (T + 1) → α) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => α)

/-- The pair `(x, a)` is the sequence `x` followed by `a`. -/
@[simp] theorem snocPairEquiv_apply (T : ℕ) (p : (Fin T → α) × α) :
    snocPairEquiv α T p = (Fin.snoc p.1 p.2 : Fin (T + 1) → α) :=
  rfl

variable [Fintype α]

/-- A sum over sequences of length `T + 1` is a sum over the first `T` symbols and the last. -/
theorem sum_snoc {M : Type*} [AddCommMonoid M] (T : ℕ) (f : (Fin (T + 1) → α) → M) :
    ∑ y, f y = ∑ x : Fin T → α, ∑ a, f (Fin.snoc x a) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (snocPairEquiv α T) _ _ fun _ => rfl).symm

/-- **The law has total mass `1`** when every kernel does. -/
theorem sum_seqLaw {K : (t : ℕ) → (Fin t → α) → α → ℝ} (hK : ∀ t x, ∑ a, K t x a = 1) :
    ∀ T, ∑ x, seqLaw K T x = 1
  | 0 => by simp
  | T + 1 => by
    simp only [sum_snoc, seqLaw_snoc, ← mul_sum, hK, mul_one]
    exact sum_seqLaw hK T

omit [Fintype α] in
/-- The law is nonnegative when every kernel is. -/
theorem seqLaw_nonneg {K : (t : ℕ) → (Fin t → α) → α → ℝ} (hK : ∀ t x a, 0 ≤ K t x a) :
    ∀ T x, 0 ≤ seqLaw K T x
  | 0, _ => zero_le_one
  | T + 1, _ => mul_nonneg (seqLaw_nonneg hK T _) (hK _ _ _)

omit [Fintype α] in
/-- **Absolute continuity passes to the laws**: if each kernel of `P` is dominated by the kernel of
`Q` at the same prefix, then the law of `P` is dominated by the law of `Q`. -/
theorem absCont_seqLaw {P Q : (t : ℕ) → (Fin t → α) → α → ℝ}
    (hPQ : ∀ t x, AbsCont (P t x) (Q t x)) : ∀ T, AbsCont (seqLaw P T) (seqLaw Q T)
  | 0, _, h => absurd h one_ne_zero
  | T + 1, x, h => by
    rcases mul_eq_zero.1 h with h | h
    · exact mul_eq_zero_of_left (absCont_seqLaw hPQ T _ h) _
    · exact mul_eq_zero_of_right _ (hPQ _ _ _ h)

/-- The prefix of length `t` of a sequence of length `T ≥ t`. -/
def prefixOf {T : ℕ} (t : ℕ) (h : t ≤ T) (x : Fin T → α) : Fin t → α :=
  fun i => x (Fin.castLE h i)

omit [Fintype α] in
/-- Appending a symbol does not change a prefix of length `t ≤ T`. -/
theorem prefixOf_snoc {T t : ℕ} (h : t ≤ T) (h' : t ≤ T + 1) (x : Fin T → α) (a : α) :
    prefixOf t h' (Fin.snoc x a : Fin (T + 1) → α) = prefixOf t h x := by
  funext i
  have cast : (Fin.castLE h' i : Fin (T + 1)) =
      Fin.castSucc (Fin.castLE h i) := Fin.ext rfl
  simp only [prefixOf, cast, Fin.snoc_castSucc]

omit [Fintype α] in
/-- The prefix of full length is the sequence itself. -/
theorem prefixOf_self {T : ℕ} (x : Fin T → α) : prefixOf T le_rfl x = x :=
  rfl

/-- **The prefix of a sequence drawn from `seqLaw K T` has law `seqLaw K t`.** If every kernel has
mass `1`, then for `t ≤ T` and any `f`, `∑_x K_T(x) f(x₀ … x_{t-1}) = ∑_y K_t(y) f(y)`, where
`K_T` is the law `seqLaw K T`. -/
theorem sum_seqLaw_mul_prefix {K : (t : ℕ) → (Fin t → α) → α → ℝ}
    (hK : ∀ t x, ∑ a, K t x a = 1) (t : ℕ) (f : (Fin t → α) → ℝ) :
    ∀ T (h : t ≤ T), ∑ x, seqLaw K T x * f (prefixOf t h x) = ∑ y, seqLaw K t y * f y
  | 0, h => by
    obtain rfl : t = 0 := Nat.le_zero.1 h
    rfl
  | T + 1, h => by
    rcases h.lt_or_eq with h | rfl
    · have ht : t ≤ T := Nat.lt_succ_iff.1 h
      have step : ∀ x : Fin T → α, ∑ a, seqLaw K (T + 1) (Fin.snoc x a) *
          f (prefixOf t (ht.trans T.le_succ) (Fin.snoc x a)) =
            seqLaw K T x * f (prefixOf t ht x) := fun x => by
        simp only [seqLaw_snoc, prefixOf_snoc ht, mul_right_comm _ _ (f _), ← mul_sum, hK, mul_one]
      rw [sum_snoc]
      simp only [step]
      exact sum_seqLaw_mul_prefix hK t f T ht
    · rfl

/-! ### The chain rule -/

/-- **The chain rule for KL divergence on sequences.** Let `P` and `Q` be laws of the first `T`
symbols, built from kernels. Suppose each kernel of `P` has total mass `1` and is dominated by
the kernel of `Q` at the same prefix. Then
`D(P_T ‖ Q_T) = ∑_{t < T} ∑_x P_t(x) D(P_t(· | x) ‖ Q_t(· | x))`:
the divergence of the laws is the sum over times of the expected divergence of the kernels, the
expectation taken over prefixes drawn from `P`. `Q` need not be normalized. -/
theorem klDiv_seqLaw {P Q : (t : ℕ) → (Fin t → α) → α → ℝ} (hP : ∀ t x, ∑ a, P t x a = 1)
    (hPQ : ∀ t x, AbsCont (P t x) (Q t x)) :
    ∀ T, klDiv (seqLaw P T) (seqLaw Q T) =
      ∑ t ∈ range T, ∑ x : Fin t → α, seqLaw P t x * klDiv (P t x) (Q t x)
  | 0 => by simp [klDiv]
  | T + 1 => by
    have relabel := klDiv_comp_equiv (snocPairEquiv α T) (seqLaw P (T + 1)) (seqLaw Q (T + 1))
    simp only [snocPairEquiv_apply, seqLaw_snoc] at relabel
    rw [← relabel, klDiv_twoStage (hP T) (absCont_seqLaw hPQ T) (hPQ T), klDiv_seqLaw hP hPQ T,
      sum_range_succ]

/-- **The chain rule with expectations over whole sequences**:
`D(P_T ‖ Q_T) = ∑_{t < T} E_{x ∼ P_T} [ D(P_t(· | x₀ … x_{t-1}) ‖ Q_t(· | x₀ … x_{t-1})) ]`.
It combines `klDiv_seqLaw` with the law of prefixes, `sum_seqLaw_mul_prefix`. The sum runs over
`(range T).attach` only to carry the proof of `t < T` that cutting the prefix needs. -/
theorem klDiv_seqLaw_eq_sum_expect {P Q : (t : ℕ) → (Fin t → α) → α → ℝ}
    (hP : ∀ t x, ∑ a, P t x a = 1) (hPQ : ∀ t x, AbsCont (P t x) (Q t x)) (T : ℕ) :
    klDiv (seqLaw P T) (seqLaw Q T) =
      ∑ t ∈ (range T).attach, ∑ x : Fin T → α, seqLaw P T x *
        klDiv (P t (prefixOf t (mem_range.1 t.property).le x))
          (Q t (prefixOf t (mem_range.1 t.property).le x)) := by
  rw [klDiv_seqLaw hP hPQ T, ← sum_attach]
  refine sum_congr rfl fun t _ => ?_
  exact (sum_seqLaw_mul_prefix hP t (fun y => klDiv (P t y) (Q t y)) T _).symm

/-! ### The law of a sequence, as a `PMF` -/

/-- **The law of the first `T` symbols as a Mathlib `PMF`**: draw the first `T` symbols, then the
next one from the kernel at that prefix, and append it. `SwarmCollusion.Config.profileDist` builds
the law of a swarm run in exactly this way. -/
noncomputable def seqPMF (K : (t : ℕ) → (Fin t → α) → PMF α) : (T : ℕ) → PMF (Fin T → α)
  | 0 => PMF.pure Fin.elim0
  | T + 1 => (seqPMF K T).bind fun x => (K T x).map (Fin.snoc x)

omit [Fintype α] in
/-- One more symbol multiplies by its kernel, in `PMF` form. -/
theorem seqPMF_snoc (K : (t : ℕ) → (Fin t → α) → PMF α) (T : ℕ) (x : Fin T → α) (a : α) :
    seqPMF K (T + 1) (Fin.snoc x a : Fin (T + 1) → α) = seqPMF K T x * K T x a := by
  classical
  have only_a : ∀ y : Fin T → α, (K T y).map (Fin.snoc y) (Fin.snoc x a : Fin (T + 1) → α) =
      if y = x then K T x a else 0 := fun y => by
    rw [PMF.map_apply]
    simp only [Fin.snoc_inj]
    split_ifs with hy
    · subst hy
      simp only [true_and, eq_comm (a := a)]
      exact tsum_ite_eq a (K T y)
    · simp [Ne.symm hy]
  rw [seqPMF, PMF.bind_apply, tsum_eq_single x fun y hy => by
    rw [only_a, ite_eq_right hy, mul_zero], only_a, ite_eq_left rfl]

omit [Fintype α] in
/-- **The `PMF` and the real vector agree**: the probability of a sequence under `seqPMF K` is
`seqLaw` of the real kernels. -/
theorem seqPMF_toReal (K : (t : ℕ) → (Fin t → α) → PMF α) :
    ∀ T x, (seqPMF K T x).toReal = seqLaw (fun t y a => (K t y a).toReal) T x
  | 0, x => by
    rw [Subsingleton.elim x Fin.elim0]
    simp [seqPMF]
  | T + 1, x => by
    rw [← Fin.snoc_init_self x, seqPMF_snoc, ENNReal.toReal_mul, seqPMF_toReal K T, seqLaw_snoc]

omit [Fintype α] in
/-- **Seeing a law of sequences through a symbolwise map.** Map every symbol by `φ`. If each
kernel, seen through `φ`, depends only on the image of the prefix (`(K t x).map φ = K' t (φ ∘ x)`),
then the image of the law is the law built from the kernels `K'`.
`SwarmCollusion.Config.map_runDist_withPolicy_others` uses it to show that a shielded agent
cannot change the law of the other agents' samples. -/
theorem seqPMF_map {β : Type*} (φ : α → β) {K : (t : ℕ) → (Fin t → α) → PMF α}
    {K' : (t : ℕ) → (Fin t → β) → PMF β} (h : ∀ t x, (K t x).map φ = K' t (φ ∘ x)) :
    ∀ T, (seqPMF K T).map (fun x => φ ∘ x) = seqPMF K' T
  | 0 => by
    rw [seqPMF, PMF.pure_map, seqPMF]
    exact congrArg PMF.pure (Subsingleton.elim _ _)
  | T + 1 => by
    have step : ∀ x : Fin T → α, ((K T x).map (Fin.snoc x)).map (fun y => φ ∘ y) =
        (K' T (φ ∘ x)).map (Fin.snoc (φ ∘ x)) := fun x => by
      rw [PMF.map_comp, ← h, PMF.map_comp]
      congr 1
      funext a
      exact Fin.comp_snoc φ x a
    rw [seqPMF, PMF.map_bind]
    simp only [step]
    conv_rhs => rw [seqPMF, ← seqPMF_map φ h T, PMF.bind_map]
    rfl

/-! ### Sanity check -/

/-- A point mass on `Fin 2` has total mass `1` and divergence `ln 2` from the fair coin. -/
private theorem pointMass_facts (c : Fin 2) :
    ∑ a, (if c = a then (1 : ℝ) else 0) = 1 ∧
      klDiv (fun a => if c = a then (1 : ℝ) else 0) (fun _ => 1 / 2) = Real.log 2 := by
  fin_cases c <;> simp [klDiv]

/-- **The hypotheses of the chain rule hold in a case where the divergence is positive.** Two
symbols on `Fin 2`. Under `P` the first symbol is `(1/4, 3/4)` and the second copies it; under
`Q` every symbol is a fair coin. Every kernel of `P` has mass `1`, every kernel of `Q` has full
support, the second step contributes `ln 2`, and so, by the chain rule, the divergence between the
two laws of pairs is at least `ln 2`. -/
theorem seqLaw_chainRule_nondegenerate :
    let P : (t : ℕ) → (Fin t → Fin 2) → Fin 2 → ℝ := fun t x a =>
      if h : t = 0 then ![1/4, 3/4] a else if x ⟨0, by omega⟩ = a then 1 else 0
    let Q : (t : ℕ) → (Fin t → Fin 2) → Fin 2 → ℝ := fun _ _ _ => 1/2
    (∀ t x, ∑ a, P t x a = 1) ∧ (∀ t x, AbsCont (P t x) (Q t x)) ∧
      ∑ x : Fin 1 → Fin 2, seqLaw P 1 x * klDiv (P 1 x) (Q 1 x) = Real.log 2 ∧
      Real.log 2 ≤ klDiv (seqLaw P 2) (seqLaw Q 2) := by
  intro P Q
  have mass : ∀ t x, ∑ a, P t x a = 1 := fun t x => by
    by_cases h : t = 0
    · simp only [P, h, dite_true, Fin.sum_univ_two]
      norm_num
    · simp only [P, h, dite_false]
      exact (pointMass_facts _).1
  have dominated : ∀ t x, AbsCont (P t x) (Q t x) :=
    fun t x => absCont_of_ne_zero fun a => by norm_num [Q]
  have each : ∀ x : Fin 1 → Fin 2, klDiv (P 1 x) (Q 1 x) = Real.log 2 := fun x =>
    (pointMass_facts _).2
  have second : ∑ x : Fin 1 → Fin 2, seqLaw P 1 x * klDiv (P 1 x) (Q 1 x) = Real.log 2 := by
    simp only [each, ← sum_mul]
    rw [sum_seqLaw mass 1, one_mul]
  have first : 0 ≤ ∑ x : Fin 0 → Fin 2, seqLaw P 0 x * klDiv (P 0 x) (Q 0 x) := by
    refine sum_nonneg fun x _ => mul_nonneg zero_le_one (klDiv_nonneg (fun a => ?_)
      (fun a => by norm_num [Q]) ((mass 0 x).trans ?_))
    · have start : P 0 x a = ![1/4, 3/4] a := dite_eq_left rfl
      rw [start]
      fin_cases a <;> norm_num
    · simp only [Q, Fin.sum_univ_two]
      norm_num
  refine ⟨mass, dominated, second, ?_⟩
  rw [klDiv_seqLaw mass dominated 2, sum_range_succ, sum_range_one, second]
  linarith

end LeanInterp.KLChain
