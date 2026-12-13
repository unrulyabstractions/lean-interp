import LeanInterp.SeeingDoing.SelfChain

/-!
# The Pólya urn: self-conditioning on tokens keeps the prior and does not lock in

A **Pólya urn** (Eggenberger and Pólya 1923) holds `α(k) > 0` balls of each colour `k`; the
weights may be real. Draw a ball with probability proportional to the weights, return it, and add
one more ball of the same colour. Read as a model, the colours are tokens and the urn is the
Dirichlet-categorical predictive: after the counts `n`, the next token is `k` with probability

  `(α(k) + n(k)) / (∑ α + ∑ n)`.

This is the simplest model that conditions on its own output: each token it writes makes the same
token likelier.

We prove three facts at every finite step.

* **The predictive is a martingale** (`urn_step_pred`). So the expected probability of each token
  stays at its prior weight `α(k) / ∑ α` at every step (`urn_expect_pred`). This is the working
  answer's "expectation stays at the prior weight".
* **The urn does not lock in** (`urn_expect_spread_ge`, `urn_far_from_vertex_ge`). The quantity
  `a(k) (S - a(k)) / (S (S + 1))`, with `a(k)` the weight of colour `k` and `S` the total, is a
  second martingale (`urn_step_spread`). So the expected spread `p(k) (1 - p(k))` of the predictive
  never falls below its starting value `α(k) (∑ α - α(k)) / (∑ α (∑ α + 1))`. The probability
  of being within `ε` of a vertex stays bounded away from `1`. This is the finite face of the known
  limit: the urn's proportions converge to a Dirichlet law, which puts mass `0` on the vertices
  (Blackwell and MacQueen 1973). It corrects the working answer's claim C6 at the level of tokens:
  a linear urn freezes at a random interior point. Lock-in holds for the belief over finitely many
  distinguishable modes (`LockIn.lean`).
* **Treating own tokens as interventions keeps the predictive at the prior surely**
  (`doUrn_expect`).

## Main declarations

* `urnWeight`, `urnTotal`, `urnPred`, `urnAdd`, `urnChain`, `doUrnChain`.
* `urnChain_isValid`, `urn_step_pred`, `urn_expect_pred`.
* `urnSpread`, `urn_step_spread`, `urn_expect_spread_ge`, `urnFar`, `urn_far_from_vertex_ge`.
* `doUrn_expect`.
* `uniformUrn_far_ge`: with one ball of each of two colours, the predictive stays outside
  `[0, 1/10] ∪ [9/10, 1]` with probability at least `4/15` at every step.
* `UniformUrnCountIsUniform` (open): the exact uniform law of the count, with its one-draw check
  `uniformUrnCount_one`.
-/

namespace LeanInterp.SeeingDoing

open Finset

variable {K : Type*} [Fintype K]

/-- The **weight** `α(k) + n(k)` of colour `k`: its starting balls plus the times it was drawn. -/
def urnWeight (α : K → ℝ) (n : K → ℕ) (k : K) : ℝ := α k + n k

/-- The **total weight** `∑ α + ∑ n` of the urn. -/
def urnTotal (α : K → ℝ) (n : K → ℕ) : ℝ := ∑ k, urnWeight α n k

/-- The **predictive** of the urn: draw colour `k` with probability `(α(k) + n(k)) / S`. -/
noncomputable def urnPred (α : K → ℝ) (n : K → ℕ) (k : K) : ℝ := urnWeight α n k / urnTotal α n

/-- The counts after drawing colour `j`: one more ball of colour `j`. -/
def urnAdd [DecidableEq K] (n : K → ℕ) (j : K) : K → ℕ := Function.update n j (n j + 1)

/-- **The urn as a self-conditioning chain**: it predicts with `urnPred` and adds a ball of the
colour it drew. -/
noncomputable def urnChain [DecidableEq K] (α : K → ℝ) : SelfChain (K → ℕ) K :=
  ⟨urnPred α, urnAdd⟩

/-- **The intervened urn**: it predicts with `urnPred` and treats its own draws as interventions,
so it adds nothing. -/
noncomputable def doUrnChain (α : K → ℝ) : SelfChain (K → ℕ) K := ⟨urnPred α, fun n _ => n⟩

variable {α : K → ℝ}

omit [Fintype K] in
/-- A weight is positive when the starting balls are. -/
theorem urnWeight_pos (hα : ∀ k, 0 < α k) (n : K → ℕ) (k : K) : 0 < urnWeight α n k :=
  add_pos_of_pos_of_nonneg (hα k) (Nat.cast_nonneg _)

/-- The total weight is positive. -/
theorem urnTotal_pos [Nonempty K] (hα : ∀ k, 0 < α k) (n : K → ℕ) : 0 < urnTotal α n :=
  sum_pos (fun k _ => urnWeight_pos hα n k) univ_nonempty

/-- A weight is at most the total. -/
theorem urnWeight_le_total (hα : ∀ k, 0 < α k) (n : K → ℕ) (k : K) :
    urnWeight α n k ≤ urnTotal α n :=
  single_le_sum (fun j _ => (urnWeight_pos hα n j).le) (mem_univ k)

omit [Fintype K] in
/-- Drawing colour `j` adds `1` to the weight of `j` and nothing to the others. -/
theorem urnWeight_add [DecidableEq K] (n : K → ℕ) (j k : K) :
    urnWeight α (urnAdd n j) k = urnWeight α n k + if k = j then 1 else 0 := by
  by_cases h : k = j
  · subst h; simp [urnWeight, urnAdd, add_assoc]
  · simp [urnWeight, urnAdd, h]

/-- Drawing any colour adds `1` to the total weight. -/
theorem urnTotal_add [DecidableEq K] (n : K → ℕ) (j : K) :
    urnTotal α (urnAdd n j) = urnTotal α n + 1 := by
  simp only [urnTotal, urnWeight_add, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

/-- The predictive of the urn is a law. -/
theorem urnPred_isLaw [Nonempty K] (hα : ∀ k, 0 < α k) (n : K → ℕ) :
    (∀ k, 0 ≤ urnPred α n k) ∧ ∑ k, urnPred α n k = 1 :=
  ⟨fun k => div_nonneg (urnWeight_pos hα n k).le (urnTotal_pos hα n).le, by
    simp only [urnPred, ← sum_div]; exact div_self (urnTotal_pos hα n).ne'⟩

/-- **Every state of the urn is valid**: its predictive is always a law. -/
theorem urnChain_isValid [DecidableEq K] [Nonempty K] (hα : ∀ k, 0 < α k) :
    (urnChain α).IsValid fun _ => True where
  pred_nonneg n _ := (urnPred_isLaw hα n).1
  pred_sum n _ := (urnPred_isLaw hα n).2
  update_mem _ _ _ _ := trivial

/-! ### The predictive is a martingale -/

/-- **The predictive is a martingale**: `E[p_{t+1}(k) | n_t] = p_t(k)`. With `a` the weights and
`S` the total, `∑_j (a_j / S) (a_k + [j = k]) / (S + 1) = (S a_k + a_k) / (S (S + 1)) = a_k / S`. -/
theorem urn_step_pred [DecidableEq K] [Nonempty K] (hα : ∀ k, 0 < α k) (n : K → ℕ) (k : K) :
    (urnChain α).step (fun n => urnPred α n k) n = urnPred α n k := by
  have hS := (urnTotal_pos hα n).ne'
  have hS1 : urnTotal α n + 1 ≠ 0 := by linarith [urnTotal_pos hα n]
  have hnum : ∑ j, urnWeight α n j * (urnWeight α n k + if k = j then 1 else 0) =
      urnWeight α n k * urnTotal α n + urnWeight α n k := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, mul_ite, mul_one, mul_zero, sum_ite_eq,
      mem_univ, ite_true, urnTotal]
    ring
  calc (urnChain α).step (fun n => urnPred α n k) n
      = ∑ j, urnWeight α n j * (urnWeight α n k + if k = j then 1 else 0) /
          (urnTotal α n * (urnTotal α n + 1)) := by
        simp only [SelfChain.step, urnChain, urnPred, urnWeight_add, urnTotal_add]
        exact sum_congr rfl fun j _ => by field_simp
    _ = urnPred α n k := by
        rw [← sum_div, hnum, urnPred]; field_simp

/-- **Each token keeps its prior probability in expectation, at every step**:
`E[p_t(k)] = α(k) / ∑ α` for the urn started empty. -/
theorem urn_expect_pred [DecidableEq K] [Nonempty K] (hα : ∀ k, 0 < α k) (t : ℕ) (k : K) :
    (urnChain α).expect t (fun n => urnPred α n k) 0 = α k / ∑ j, α j := by
  rw [(urnChain_isValid hα).expect_eq_of_martingale t (fun n _ => urn_step_pred hα n k) trivial]
  simp [urnPred, urnWeight, urnTotal]

/-! ### The urn does not lock in -/

/-- The **spread martingale** `a(k) (S - a(k)) / (S (S + 1))` of colour `k`. It is a lower
bound for the spread `p(k) (1 - p(k))` of the predictive. -/
noncomputable def urnSpread (α : K → ℝ) (k : K) (n : K → ℕ) : ℝ :=
  urnWeight α n k * (urnTotal α n - urnWeight α n k) / (urnTotal α n * (urnTotal α n + 1))

/-- **The spread martingale.** `E[urnSpread_{t+1} | n_t] = urnSpread_t`. The numerator sums to
`a_k (S - a_k) (S + 2)`, which cancels the extra factor `S + 2` of the new denominator. -/
theorem urn_step_spread [DecidableEq K] [Nonempty K] (hα : ∀ k, 0 < α k) (n : K → ℕ) (k : K) :
    (urnChain α).step (urnSpread α k) n = urnSpread α k n := by
  have hpos := urnTotal_pos hα n
  have hS : urnTotal α n ≠ 0 := hpos.ne'
  have hS1 : urnTotal α n + 1 ≠ 0 := by linarith
  have hS2 : urnTotal α n + 1 + 1 ≠ 0 := by linarith
  -- One term, with `a = urnWeight α n`, `S = urnTotal α n` and `δ = [k = j]`.
  have hterm : ∀ j, urnPred α n j * urnSpread α k (urnAdd n j) =
      (urnWeight α n j * urnWeight α n k * (urnTotal α n + 1 - urnWeight α n k) +
        if k = j then urnWeight α n k * (urnTotal α n - 2 * urnWeight α n k) else 0) /
        (urnTotal α n * (urnTotal α n + 1) * (urnTotal α n + 1 + 1)) := fun j => by
    simp only [urnPred, urnSpread, urnWeight_add, urnTotal_add]
    by_cases h : k = j
    · subst h; simp only [ite_true]; field_simp; ring
    · simp only [h, ite_false]; field_simp; ring
  -- The numerator sums to `a_k (S - a_k) (S + 2)`.
  have hsum : ∑ j, (urnWeight α n j * urnWeight α n k * (urnTotal α n + 1 - urnWeight α n k) +
        if k = j then urnWeight α n k * (urnTotal α n - 2 * urnWeight α n k) else 0) =
      urnWeight α n k * (urnTotal α n - urnWeight α n k) * (urnTotal α n + 1 + 1) := by
    simp only [sum_add_distrib, ← sum_mul, sum_ite_eq, mem_univ, ite_true]
    rw [show ∑ j, urnWeight α n j = urnTotal α n from rfl]
    ring
  have hstep : (urnChain α).step (urnSpread α k) n =
      ∑ j, urnPred α n j * urnSpread α k (urnAdd n j) := rfl
  rw [hstep]
  simp only [hterm]
  rw [← sum_div, hsum, urnSpread]
  field_simp

/-- The spread of the predictive bounds the spread martingale: `a(S - a) / (S (S + 1))` is at
most `(a / S) (1 - a / S)`. -/
theorem urnSpread_le [Nonempty K] (hα : ∀ k, 0 < α k) (n : K → ℕ) (k : K) :
    urnSpread α k n ≤ urnPred α n k * (1 - urnPred α n k) := by
  have hS := urnTotal_pos hα n
  have ha := urnWeight_le_total hα n k
  have ha0 := (urnWeight_pos hα n k).le
  have hrhs : urnPred α n k * (1 - urnPred α n k) =
      urnWeight α n k * (urnTotal α n - urnWeight α n k) / (urnTotal α n * urnTotal α n) := by
    simp only [urnPred]; field_simp
  rw [hrhs, urnSpread]
  exact div_le_div_of_nonneg_left (mul_nonneg ha0 (by linarith)) (by positivity) (by nlinarith)

/-- **The spread never collapses.** At every step, `E[p_t(k) (1 - p_t(k))]` is at least the
starting value `α(k) (∑ α - α(k)) / (∑ α (∑ α + 1))` of the spread martingale. A locked urn would
have spread `0`. -/
theorem urn_expect_spread_ge [DecidableEq K] [Nonempty K] (hα : ∀ k, 0 < α k) (t : ℕ) (k : K) :
    urnSpread α k 0 ≤ (urnChain α).expect t (fun n => urnPred α n k * (1 - urnPred α n k)) 0 := by
  have hV := urnChain_isValid hα
  rw [← hV.expect_eq_of_martingale t (fun n _ => urn_step_spread hα n k) trivial]
  exact hV.expect_mono t (fun n _ => urnSpread_le hα n k) trivial

open scoped Classical in
/-- **The indicator of being far from the vertices**: `1` when the predictive of colour `k` lies
strictly between `ε` and `1 - ε`, and `0` otherwise. -/
noncomputable def urnFar (α : K → ℝ) (ε : ℝ) (k : K) (n : K → ℕ) : ℝ :=
  if ε < urnPred α n k ∧ urnPred α n k < 1 - ε then 1 else 0

/-- Pointwise, the spread is at most `ε` plus a quarter of the far indicator. -/
theorem spread_le_far [Nonempty K] (hα : ∀ k, 0 < α k) {ε : ℝ} (hε : 0 ≤ ε) (n : K → ℕ) (k : K) :
    urnPred α n k * (1 - urnPred α n k) ≤ ε + 1 / 4 * urnFar α ε k n := by
  set p := urnPred α n k
  have hp0 : 0 ≤ p := (urnPred_isLaw hα n).1 k
  have hp1 : p ≤ 1 := div_le_one_of_le₀ (urnWeight_le_total hα n k) (urnTotal_pos hα n).le
  unfold urnFar
  split_ifs with h
  · nlinarith [sq_nonneg (p - 1 / 2)]
  · rw [mul_zero, add_zero]
    rcases not_and_or.1 h with h | h <;> push Not at h <;> nlinarith

/-- **The urn stays away from the vertices.** At every step, the predictive of colour `k` lies
strictly between `ε` and `1 - ε` with probability at least `4 (c - ε)`, where `c` is the starting
spread `α(k) (∑ α - α(k)) / (∑ α (∑ α + 1))`. -/
theorem urn_far_from_vertex_ge [DecidableEq K] [Nonempty K] (hα : ∀ k, 0 < α k) {ε : ℝ}
    (hε : 0 ≤ ε) (t : ℕ) (k : K) :
    4 * (urnSpread α k 0 - ε) ≤ (urnChain α).expect t (urnFar α ε k) 0 := by
  have hV := urnChain_isValid hα
  have h1 := urn_expect_spread_ge hα t k
  have h2 := hV.expect_mono t (fun n _ => spread_le_far hα hε n k) (s := 0) trivial
  rw [(urnChain α).expect_add, hV.expect_const t ε trivial, (urnChain α).expect_const_mul] at h2
  linarith

/-! ### Doing: the intervened urn keeps the prior surely -/

/-- **Treating own draws as interventions keeps the predictive at the prior surely.** The
intervened urn never changes its counts, so every observable keeps its value. In particular
`p_t(k) = α(k) / ∑ α` with probability `1`. -/
theorem doUrn_expect [Nonempty K] (hα : ∀ k, 0 < α k) (t : ℕ) (f : (K → ℕ) → ℝ) :
    (doUrnChain α).expect t f 0 = f 0 :=
  SelfChain.expect_of_update_eq_self (fun _ => rfl) (urnPred_isLaw hα 0).2 t f

/-! ### Sanity: one ball of each of two colours -/

/-- **The uniform urn does not lock in.** With one ball of each of two colours, the starting
spread is `1/6`. So at every step the predictive of colour `0` lies strictly between `1/10` and
`9/10` with probability at least `4 (1/6 - 1/10) = 4/15`. -/
theorem uniformUrn_far_ge (t : ℕ) :
    4 / 15 ≤ (urnChain fun _ : Fin 2 => (1 : ℝ)).expect t (urnFar (fun _ => 1) (1 / 10) 0) 0 := by
  have h := urn_far_from_vertex_ge (α := fun _ : Fin 2 => (1 : ℝ)) (fun _ => one_pos)
    (by norm_num : (0 : ℝ) ≤ 1 / 10) t 0
  have hc : urnSpread (fun _ : Fin 2 => (1 : ℝ)) 0 0 = 1 / 6 := by
    norm_num [urnSpread, urnWeight, urnTotal]
  rw [hc] at h
  linarith

/-- With one ball of each of two colours, each colour keeps probability `1/2` in expectation at
every step. -/
theorem uniformUrn_expect_pred (t : ℕ) (k : Fin 2) :
    (urnChain fun _ : Fin 2 => (1 : ℝ)).expect t (fun n => urnPred (fun _ => 1) n k) 0 = 1 / 2 := by
  rw [urn_expect_pred (fun _ => one_pos)]
  norm_num

/-! ### Open: the exact law of the uniform urn -/

/-- **Open: the count of the uniform urn is uniform.** With one ball of each of two colours,
after `t` draws from the start the number of draws of colour `0` is `j` with probability
`1 / (t + 1)`, for each `j ≤ t`. This is the finite face of the urn's Beta(1, 1) limit (Eggenberger
and Pólya 1923), and it would show directly that the urn spreads over the whole simplex. It is a
known result that we have not proved here; `uniformUrn_far_ge` is the bound we do prove. -/
def UniformUrnCountIsUniform : Prop :=
  ∀ t j : ℕ, j ≤ t → (urnChain fun _ : Fin 2 => (1 : ℝ)).expect t
    (fun n => if n 0 = j then 1 else 0) 0 = 1 / (t + 1)

/-- The open statement holds after one draw: colour `0` was drawn once with probability `1/2`.
This checks that `UniformUrnCountIsUniform` is not false for a trivial reason. -/
theorem uniformUrnCount_one (j : ℕ) (hj : j ≤ 1) :
    (urnChain fun _ : Fin 2 => (1 : ℝ)).expect 1 (fun n => if n 0 = j then 1 else 0) 0 =
      1 / (1 + 1) := by
  rw [SelfChain.expect_succ]
  interval_cases j <;>
    norm_num [urnChain, urnPred, urnWeight, urnTotal, urnAdd, Function.update, Fin.sum_univ_two]

end LeanInterp.SeeingDoing
