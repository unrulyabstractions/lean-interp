import LeanInterp.KLChain.Sequential
import LeanInterp.RLForLLM.Gibbs

/-!
# Bridge: the RLHF optimum over whole texts is a token-level policy

RLHF fine-tunes a language model to earn a reward `r` on its responses while it stays close to a
reference model `π_ref`. KL-regularized RLHF scores a law `π` of whole responses by
`J(π) = E_π[r] - β D(π ‖ π_ref)`, where `D` is KL divergence and `β > 0` sets the strength of the
penalty. Write `Z = ∑_y π_ref(y) exp(r(y) / β)` for the partition function. The Gibbs
variational principle (`RLForLLM.Gibbs`) says the unique maximizer is the **Gibbs law**
`π*(y) ∝ π_ref(y) exp(r(y) / β)`, with best value `β log Z`. That statement treats a response as
one outcome. A language model writes a response one token at a time. Two questions follow. Does
the sequence-level KL penalty split over tokens? Can a model that writes token by token reach the
Gibbs law at all?

Both answers come from the chain rule (`KLChain`). Responses of `T` tokens over a finite alphabet
are laws built from **next-token kernels** `π_t(· | x)`.

* `klRegularizedObjective_seqLaw`: the penalty is the sum over tokens of the expected per-token
  KL, `J(π) = E_π[r] - β ∑_{t<T} E_π[D(π_t(· | x) ‖ π_ref,t(· | x))]`. This is the chain rule.
* `seqLaw_gibbsKernel`: the Gibbs law is built from next-token kernels, the **Gibbs kernels**
  `π*_t(a | x) = U_{t+1}(x a) / U_t(x)`. Here `U_t(x)` is the reference weight of all responses
  that begin with `x`, each weighted by `exp(r / β)` (`prefixWeight`).
* `softValue`: the **soft value** of a prefix, `V_t(x) = β log(U_t(x) / π_ref(x))`.
* `gibbsKernel_eq_softValue`: the Gibbs kernel is
  `π_ref,t(a | x) exp((V_{t+1}(x a) - V_t(x)) / β)`.
* `softValue_full`: the soft value of a full response is its reward.
* `exp_softValue_bellman`: the soft Bellman equation
  `exp(V_t(x)/β) = ∑ₐ π_ref,t(a | x) exp(V_{t+1}(x a)/β)`.
* `gibbsKernel_optimal`: no next-token policy scores above the Gibbs kernels, which reach
  `β log Z`.
* `gibbsKernel_ne_ref`: for a reward that is not constant, the Gibbs kernels differ from the
  reference at some prefix. `gibbsKernel_nondegenerate` gives an instance with two tokens.

The reference kernels must be positive, as in `RLForLLM.Gibbs` and `Bridges/LLMPolicyRLHF.lean`.

These results are known; we formalize them here. The split of the penalty over tokens is the
chain rule for KL divergence (Cover and Thomas 2006). The soft values, the soft Bellman equation
and the optimality of the Gibbs kernels are the soft Bellman recursion of maximum-entropy RL
(Ziebart 2010; Haarnoja et al. 2017).
-/

namespace LeanInterp.Bridges.KLChainRLForLLM

open Finset Real LeanInterp LeanInterp.KLChain LeanInterp.RLForLLM

variable {α : Type*} [Fintype α] [DecidableEq α] {T : ℕ}

/-! ### The penalty splits over tokens -/

omit [DecidableEq α] in
/-- **The sequence-level KL penalty is a sum of per-token penalties.** For next-token kernels `pol`
of mass `1`, each dominated by the reference kernel at the same prefix,
`J(π_T) = E_{π_T}[r] - β ∑_{t<T} E_{x ∼ π_t}[D(π_t(· | x) ‖ π_ref,t(· | x))]`. -/
theorem klRegularizedObjective_seqLaw {pol ref : (t : ℕ) → (Fin t → α) → α → ℝ}
    (hpol : ∀ t x, ∑ a, pol t x a = 1) (hpolref : ∀ t x, AbsCont (pol t x) (ref t x))
    (r : (Fin T → α) → ℝ) (β : ℝ) :
    klRegularizedObjective (seqLaw ref T) r β (seqLaw pol T) =
      ∑ y, seqLaw pol T y * r y -
        β * ∑ t ∈ range T, ∑ x : Fin t → α, seqLaw pol t x * klDiv (pol t x) (ref t x) := by
  rw [klRegularizedObjective, klDiv_seqLaw hpol hpolref T]

/-! ### Prefix weights and the Gibbs kernels -/

omit [Fintype α] [DecidableEq α] in
/-- The law built from positive kernels is positive. -/
theorem seqLaw_pos {K : (t : ℕ) → (Fin t → α) → α → ℝ} (hK : ∀ t x a, 0 < K t x a) :
    ∀ t x, 0 < seqLaw K t x
  | 0, _ => one_pos
  | t + 1, _ => mul_pos (seqLaw_pos hK t _) (hK _ _ _)

omit [Fintype α] [DecidableEq α] in
/-- The prefix of length `t + 1` is the prefix of length `t` followed by the symbol at position
`t`, counting from `0`. Here `prefixOf t h y` is the first `t` symbols of `y`. -/
theorem prefixOf_succ {t : ℕ} (h : t + 1 ≤ T) (y : Fin T → α) :
    prefixOf (t + 1) h y = Fin.snoc (prefixOf t (Nat.le_of_succ_le h) y) (y ⟨t, h⟩) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [prefixOf, Fin.snoc_last]
    rfl
  · simp only [prefixOf, Fin.snoc_castSucc]
    rfl

/-- **The prefix weight** `U_t(x)`: the total reference probability of the responses of length
`T` that begin with `x`, each weighted by `exp(r / β)`. For `t = T` it is the weight of the
response `x` itself; for `t = 0` it is the partition function `Z`. -/
noncomputable def prefixWeight (ref : (t : ℕ) → (Fin t → α) → α → ℝ) (r : (Fin T → α) → ℝ)
    (β : ℝ) {t : ℕ} (h : t ≤ T) (x : Fin t → α) : ℝ :=
  ∑ y : Fin T → α, if prefixOf t h y = x then seqLaw ref T y * exp (r y / β) else 0

/-- **Prefix weights add up over the next token**: `∑ₐ U_{t+1}(x a) = U_t(x)`. Each response
that begins with `x` begins with exactly one `x a`. -/
theorem sum_prefixWeight_snoc (ref : (t : ℕ) → (Fin t → α) → α → ℝ) (r : (Fin T → α) → ℝ)
    (β : ℝ) {t : ℕ} (h : t + 1 ≤ T) (x : Fin t → α) :
    ∑ a, prefixWeight ref r β h (Fin.snoc x a) =
      prefixWeight ref r β (Nat.le_of_succ_le h) x := by
  unfold prefixWeight
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [prefixOf_succ h, Fin.snoc_inj]
  by_cases hx : prefixOf t (Nat.le_of_succ_le h) y = x
  · simp [hx]
  · simp [hx]

/-- **Prefix weights are positive** when the reference kernels are positive. Some response
begins with `x`: extend `x` by any symbol. -/
theorem prefixWeight_pos {ref : (t : ℕ) → (Fin t → α) → α → ℝ} [Nonempty α]
    (hpos : ∀ t x a, 0 < ref t x a) (r : (Fin T → α) → ℝ) (β : ℝ) {t : ℕ} (h : t ≤ T)
    (x : Fin t → α) : 0 < prefixWeight ref r β h x := by
  classical
  let a₀ : α := Classical.arbitrary α
  let y : Fin T → α := fun i => if hi : (i : ℕ) < t then x ⟨i, hi⟩ else a₀
  have extends_x : prefixOf t h y = x := funext fun i => by
    simp only [prefixOf, y, Fin.val_castLE, i.isLt, dite_true]
  have term : 0 < if prefixOf t h y = x then seqLaw ref T y * exp (r y / β) else 0 := by
    simp only [extends_x, ite_true]
    exact mul_pos (seqLaw_pos hpos T y) (exp_pos _)
  refine term.trans_le (single_le_sum (f := fun y => if prefixOf t h y = x then
    seqLaw ref T y * exp (r y / β) else 0) (fun y' _ => ?_) (mem_univ y))
  split_ifs
  · exact (mul_pos (seqLaw_pos hpos T y') (exp_pos _)).le
  · exact le_rfl

/-- The prefix weight of a whole response is its reference probability times `exp(r / β)`. -/
theorem prefixWeight_full (ref : (t : ℕ) → (Fin t → α) → α → ℝ) (r : (Fin T → α) → ℝ) (β : ℝ)
    (y : Fin T → α) : prefixWeight ref r β le_rfl y = seqLaw ref T y * exp (r y / β) := by
  simp only [prefixWeight, prefixOf_self]
  rw [Fintype.sum_eq_single y fun y' hy => by simp only [hy, ite_false]]
  simp only [ite_true]

/-- The prefix weight of the empty prefix is the partition function `Z` of the sequence law. -/
theorem prefixWeight_zero (ref : (t : ℕ) → (Fin t → α) → α → ℝ) (r : (Fin T → α) → ℝ) (β : ℝ)
    (x : Fin 0 → α) :
    prefixWeight ref r β (Nat.zero_le T) x = partitionFunction (seqLaw ref T) r β := by
  simp only [prefixWeight, Subsingleton.elim _ x, ite_true, partitionFunction]

/-- **The Gibbs kernel** `π*_t(a | x) = U_{t+1}(x a) / U_t(x)`: the next-token law of the Gibbs
law given the prefix `x`. Past the horizon `T` it is the reference kernel, which never matters for
responses of length `T`. -/
noncomputable def gibbsKernel (ref : (t : ℕ) → (Fin t → α) → α → ℝ) (r : (Fin T → α) → ℝ)
    (β : ℝ) (t : ℕ) (x : Fin t → α) (a : α) : ℝ :=
  if h : t + 1 ≤ T then
    prefixWeight ref r β h (Fin.snoc x a) / prefixWeight ref r β (Nat.le_of_succ_le h) x
  else ref t x a

/-- **The Gibbs kernels are next-token laws**: each is a probability vector, when the reference
kernels are positive probability vectors. -/
theorem gibbsKernel_isProbabilityVector {ref : (t : ℕ) → (Fin t → α) → α → ℝ}
    (href : ∀ t x, IsProbabilityVector (ref t x)) (hpos : ∀ t x a, 0 < ref t x a)
    (r : (Fin T → α) → ℝ) (β : ℝ) (t : ℕ) (x : Fin t → α) :
    IsProbabilityVector (gibbsKernel ref r β t x) := by
  have inhabited : Nonempty α := (href t x).nonempty
  unfold gibbsKernel
  by_cases h : t + 1 ≤ T
  · have below := prefixWeight_pos hpos r β (Nat.le_of_succ_le h) x
    simp only [h, dite_true]
    refine ⟨fun a => (div_pos (prefixWeight_pos hpos r β h _) below).le, ?_⟩
    rw [← sum_div, sum_prefixWeight_snoc ref r β h x, div_self below.ne']
  · simp only [h, dite_false]
    exact href t x

/-- **The Gibbs kernels build the prefix laws of the Gibbs law**: the probability that the Gibbs
kernels write the prefix `x` of length `t ≤ T` is `U_t(x) / Z`. The kernels telescope. -/
theorem seqLaw_gibbsKernel_prefix {ref : (t : ℕ) → (Fin t → α) → α → ℝ} [Nonempty α]
    (hpos : ∀ t x a, 0 < ref t x a) (r : (Fin T → α) → ℝ) (β : ℝ) :
    ∀ t (h : t ≤ T) (x : Fin t → α), seqLaw (gibbsKernel ref r β) t x =
      prefixWeight ref r β h x / prefixWeight ref r β (Nat.zero_le T) Fin.elim0
  | 0, h, x => by
    rw [Subsingleton.elim x Fin.elim0, seqLaw_zero,
      div_self (prefixWeight_pos hpos r β h _).ne']
  | t + 1, h, x => by
    obtain ⟨y, a, rfl⟩ : ∃ y a, x = (Fin.snoc y a : Fin (t + 1) → α) :=
      ⟨Fin.init x, x (Fin.last t), (Fin.snoc_init_self x).symm⟩
    have middle := (prefixWeight_pos hpos r β (Nat.le_of_succ_le h) y).ne'
    rw [seqLaw_snoc, seqLaw_gibbsKernel_prefix hpos r β t (Nat.le_of_succ_le h) y, gibbsKernel]
    simp only [h, dite_true]
    rw [div_mul_div_comm, mul_comm (prefixWeight ref r β _ y), mul_div_mul_right _ _ middle]

/-- **The Gibbs law is written token by token.** The law of responses of length `T` built from
the Gibbs kernels is the Gibbs law `π*(y) = π_ref(y) exp(r(y) / β) / Z` of `RLForLLM`, taken over
whole responses. -/
theorem seqLaw_gibbsKernel {ref : (t : ℕ) → (Fin t → α) → α → ℝ} [Nonempty α]
    (hpos : ∀ t x a, 0 < ref t x a) (r : (Fin T → α) → ℝ) (β : ℝ) :
    seqLaw (gibbsKernel ref r β) T = gibbsPolicy (seqLaw ref T) r β := funext fun y => by
  rw [seqLaw_gibbsKernel_prefix hpos r β T le_rfl y, prefixWeight_full, prefixWeight_zero]
  rfl

/-! ### Soft values -/

/-- **The soft value** of a prefix: `V_t(x) = β log(U_t(x) / π_ref(x))`, where `π_ref(x)` is the
reference probability of the prefix. When the reference kernels are probability vectors,
`U_t(x) / π_ref(x)` is the expected `exp(r / β)` over reference continuations of `x`, so `V_t(x)`
is `β` times its log. -/
noncomputable def softValue (ref : (t : ℕ) → (Fin t → α) → α → ℝ) (r : (Fin T → α) → ℝ)
    (β : ℝ) {t : ℕ} (h : t ≤ T) (x : Fin t → α) : ℝ :=
  β * log (prefixWeight ref r β h x / seqLaw ref t x)

/-- `exp(V_t(x) / β) = U_t(x) / π_ref(x)`, for `β ≠ 0` and positive reference kernels. -/
theorem exp_softValue {ref : (t : ℕ) → (Fin t → α) → α → ℝ} [Nonempty α]
    (hpos : ∀ t x a, 0 < ref t x a) (r : (Fin T → α) → ℝ) {β : ℝ} (hβ : β ≠ 0) {t : ℕ}
    (h : t ≤ T) (x : Fin t → α) :
    exp (softValue ref r β h x / β) = prefixWeight ref r β h x / seqLaw ref t x := by
  rw [softValue, mul_div_cancel_left₀ _ hβ,
    exp_log (div_pos (prefixWeight_pos hpos r β h x) (seqLaw_pos hpos t x))]

/-- **The soft value of a whole response is its reward**: `V_T(y) = r(y)`. -/
theorem softValue_full {ref : (t : ℕ) → (Fin t → α) → α → ℝ} (hpos : ∀ t x a, 0 < ref t x a)
    (r : (Fin T → α) → ℝ) {β : ℝ} (hβ : β ≠ 0) (y : Fin T → α) :
    softValue ref r β le_rfl y = r y := by
  rw [softValue, prefixWeight_full, mul_div_cancel_left₀ _ (seqLaw_pos hpos T y).ne', log_exp,
    mul_div_cancel₀ _ hβ]

/-- **The soft Bellman equation**: `exp(V_t(x)/β) = ∑ₐ π_ref,t(a | x) exp(V_{t+1}(x a)/β)`. -/
theorem exp_softValue_bellman {ref : (t : ℕ) → (Fin t → α) → α → ℝ} [Nonempty α]
    (hpos : ∀ t x a, 0 < ref t x a) (r : (Fin T → α) → ℝ) {β : ℝ} (hβ : β ≠ 0) {t : ℕ}
    (h : t + 1 ≤ T) (x : Fin t → α) :
    exp (softValue ref r β (Nat.le_of_succ_le h) x / β) =
      ∑ a, ref t x a * exp (softValue ref r β h (Fin.snoc x a) / β) := by
  have prefixPos := (seqLaw_pos hpos t x).ne'
  simp only [exp_softValue hpos r hβ, seqLaw_snoc]
  rw [← sum_prefixWeight_snoc ref r β h x, sum_div]
  refine sum_congr rfl fun a _ => ?_
  field_simp [(hpos t x a).ne']

/-- **The Gibbs kernel in soft values**:
`π*_t(a | x) = π_ref,t(a | x) exp((V_{t+1}(x a) - V_t(x)) / β)`. -/
theorem gibbsKernel_eq_softValue {ref : (t : ℕ) → (Fin t → α) → α → ℝ} [Nonempty α]
    (hpos : ∀ t x a, 0 < ref t x a) (r : (Fin T → α) → ℝ) {β : ℝ} (hβ : β ≠ 0) {t : ℕ}
    (h : t + 1 ≤ T) (x : Fin t → α) (a : α) :
    gibbsKernel ref r β t x a = ref t x a * exp ((softValue ref r β h (Fin.snoc x a) -
      softValue ref r β (Nat.le_of_succ_le h) x) / β) := by
  have prefixPos := (seqLaw_pos hpos t x).ne'
  have below := (prefixWeight_pos hpos r β (Nat.le_of_succ_le h) x).ne'
  rw [gibbsKernel]
  simp only [h, dite_true]
  rw [sub_div, exp_sub, exp_softValue hpos r hβ, exp_softValue hpos r hβ, seqLaw_snoc]
  field_simp [(hpos t x a).ne']

/-! ### Optimality among token-level policies -/

/-- **No next-token policy beats the Gibbs kernels.** Let the reference kernels be positive
probability vectors and `β > 0`. Every next-token policy `π` scores at most the Gibbs kernels on
the sequence-level objective, and the Gibbs kernels score `β log Z`. -/
theorem gibbsKernel_optimal {ref pol : (t : ℕ) → (Fin t → α) → α → ℝ}
    (href : ∀ t x, IsProbabilityVector (ref t x)) (hpos : ∀ t x a, 0 < ref t x a)
    (hpol : ∀ t x, IsProbabilityVector (pol t x)) (r : (Fin T → α) → ℝ) {β : ℝ} (hβ : 0 < β) :
    klRegularizedObjective (seqLaw ref T) r β (seqLaw pol T) ≤
        klRegularizedObjective (seqLaw ref T) r β (seqLaw (gibbsKernel ref r β) T) ∧
      klRegularizedObjective (seqLaw ref T) r β (seqLaw (gibbsKernel ref r β) T) =
        β * log (partitionFunction (seqLaw ref T) r β) := by
  have inhabited : Nonempty α := (href 0 Fin.elim0).nonempty
  have refLaw : IsProbabilityVector (seqLaw ref T) :=
    ⟨fun y => (seqLaw_pos hpos T y).le, sum_seqLaw (fun t x => (href t x).2) T⟩
  have policyLaw : IsProbabilityVector (seqLaw pol T) :=
    ⟨seqLaw_nonneg (fun t x a => (hpol t x).1 a) T, sum_seqLaw (fun t x => (hpol t x).2) T⟩
  have best := klRegularizedObjective_gibbsPolicy (r := r) refLaw (seqLaw_pos hpos T) hβ
  rw [seqLaw_gibbsKernel hpos r β, best]
  exact ⟨klRegularizedObjective_le refLaw (seqLaw_pos hpos T) hβ policyLaw, rfl⟩

/-- **A reward that is not constant moves some next-token law.** If two responses have different
rewards and `β ≠ 0`, the Gibbs kernels differ from the reference kernels at some prefix. -/
theorem gibbsKernel_ne_ref {ref : (t : ℕ) → (Fin t → α) → α → ℝ}
    (href : ∀ t x, IsProbabilityVector (ref t x)) (hpos : ∀ t x a, 0 < ref t x a)
    {r : (Fin T → α) → ℝ} {β : ℝ} (hβ : β ≠ 0) {y₁ y₂ : Fin T → α} (hr : r y₁ ≠ r y₂) :
    ∃ t x a, gibbsKernel ref r β t x a ≠ ref t x a := by
  have inhabited : Nonempty α := (href 0 Fin.elim0).nonempty
  by_contra! same
  have laws : gibbsPolicy (seqLaw ref T) r β = seqLaw ref T := by
    rw [← seqLaw_gibbsKernel hpos r β]
    exact congrArg (fun K => seqLaw K T) (funext fun t => funext fun x => funext (same t x))
  have weight : ∀ y, exp (r y / β) = partitionFunction (seqLaw ref T) r β := fun y => by
    have at_y := congrFun laws y
    have hZ : partitionFunction (seqLaw ref T) r β ≠ 0 :=
      (sum_pos (fun y _ => mul_pos (seqLaw_pos hpos T y) (exp_pos _)) univ_nonempty).ne'
    rw [gibbsPolicy, div_eq_iff hZ] at at_y
    exact mul_left_cancel₀ (seqLaw_pos hpos T y).ne' at_y
  have sameScore := exp_injective ((weight y₁).trans (weight y₂).symm)
  exact hr (by field_simp at sameScore; exact sameScore)

/-! ### Sanity check -/

/-- **Sanity check.** Two tokens over `Fin 2`, the uniform reference, `β = 1`, and the reward `1`
when the two tokens agree, `0` otherwise. The hypotheses hold, the reward is not constant, and so
some next-token law of the Gibbs kernels differs from the reference. -/
theorem gibbsKernel_nondegenerate :
    let ref : (t : ℕ) → (Fin t → Fin 2) → Fin 2 → ℝ := fun _ _ _ => 1 / 2
    let r : (Fin 2 → Fin 2) → ℝ := fun y => if y 0 = y 1 then 1 else 0
    (∀ t x, IsProbabilityVector (ref t x)) ∧ (∀ t x a, 0 < ref t x a) ∧
      r ![0, 0] ≠ r ![0, 1] ∧ ∃ t x a, gibbsKernel ref r 1 t x a ≠ ref t x a := by
  intro ref r
  have href : ∀ t x, IsProbabilityVector (ref t x) := fun t x =>
    ⟨fun a => by norm_num [ref], by norm_num [ref, Fin.sum_univ_two]⟩
  have hpos : ∀ t x a, 0 < ref t x a := fun t x a => by norm_num [ref]
  have hr : r ![0, 0] ≠ r ![0, 1] := by norm_num [r]
  exact ⟨href, hpos, hr, gibbsKernel_ne_ref href hpos one_ne_zero hr⟩

end LeanInterp.Bridges.KLChainRLForLLM
