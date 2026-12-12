import LeanInterp.SwarmCollusion.CoordinationGameSelection

/-!
# The Gibbs law is the stationary law of logit revision (threshold game)

`CoordinationGameSelection.lean` proves that the Gibbs weight `exp(η Φ(|S|))` satisfies detailed
balance for one worker's logit revision. Here we build the whole revision chain and prove that
the Gibbs law is stationary for it, and that it is the only stationary law. The draft states no
such result; this file adds it.

**The chain.** The state is the set `S` of workers who cheat. At each step one of the `n`
workers is picked uniformly. With `k` other workers cheating, it then cheats with probability
`σ(η g k)` and turns honest otherwise (`reviseKernel`, `logitRevisionKernel`). Each row of the
kernel sums to one (`logitRevisionKernel_row_sum`).

**What we prove.**

* Detailed balance on a finite chain gives stationarity (`stationary_of_detailedBalance`).
* The revision kernel satisfies detailed balance with the Gibbs weight
  (`logitRevision_detailedBalance`). So the Gibbs weight and the normalized Gibbs law are
  stationary (`gibbsWeight_stationary`, `gibbsLaw_stationary`).
* Every real vector of total mass one that the chain leaves unchanged is the Gibbs law
  (`gibbsLaw_unique`). The proof divides a stationary vector by the Gibbs weight. Detailed
  balance makes the quotient harmonic. At a profile where it is largest, it takes the same value
  at every profile one switch away, and switches connect all profiles.

## Main declarations

* `stationary_of_detailedBalance`.
* `reviseKernel`, `logitRevisionKernel`, `logitRevisionKernel_row_sum`,
  `logitRevision_detailedBalance`.
* `gibbsLaw`, `gibbsWeight_stationary`, `gibbsLaw_stationary`, `gibbsLaw_unique`,
  `gibbs_stationary_sanity`.
-/

namespace LeanInterp.SwarmCollusion

open Finset Real

/-! ### Detailed balance gives stationarity -/

/-- **Detailed balance gives stationarity on a finite chain.** If every row of the kernel `P`
sums to one and `w x P(x, y) = w y P(y, x)` for all states, then one step leaves `w` unchanged:
`∑ₓ w x P(x, y) = w y`. -/
theorem stationary_of_detailedBalance {α : Type*} [Fintype α] (w : α → ℝ) (P : α → α → ℝ)
    (hrow : ∀ x, ∑ y, P x y = 1) (hdb : ∀ x y, w x * P x y = w y * P y x) (y : α) :
    ∑ x, w x * P x y = w y := by
  simp only [hdb _ y, ← mul_sum, hrow, mul_one]

/-! ### The logit revision chain -/

variable {n : ℕ}

/-- One worker's **logit revision**. Worker `i` revises at profile `S`, with `k = |S \ {i}|`
other workers cheating. It moves to `S ∪ {i}` with probability `σ(η g k)` and to `S \ {i}` with
probability `σ(−η g k)`. -/
noncomputable def reviseKernel (η : ℝ) (g : ℕ → ℝ) (i : Fin n) (S T : Finset (Fin n)) : ℝ :=
  (if T = insert i S then sigmoid (η * g (S.erase i).card) else 0) +
    (if T = S.erase i then sigmoid (-(η * g (S.erase i).card)) else 0)

/-- The **logit revision chain**: pick one of the `n` workers uniformly and let it revise. -/
noncomputable def logitRevisionKernel (η : ℝ) (g : ℕ → ℝ) (S T : Finset (Fin n)) : ℝ :=
  (∑ i, reviseKernel η g i S T) / n

/-- Adding and removing worker `i` never give the same profile. -/
theorem insert_ne_erase (i : Fin n) (S : Finset (Fin n)) : insert i S ≠ S.erase i := fun h =>
  notMem_erase i S (h ▸ mem_insert_self i S)

/-- One revision moves somewhere: its row sums to `σ(x) + σ(−x) = 1`. -/
theorem reviseKernel_row_sum (η : ℝ) (g : ℕ → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    ∑ T, reviseKernel η g i S T = 1 := by
  simp only [reviseKernel, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [sigmoid_neg]
  ring

/-- One revision has nonnegative transition probabilities. -/
theorem reviseKernel_nonneg (η : ℝ) (g : ℕ → ℝ) (i : Fin n) (S T : Finset (Fin n)) :
    0 ≤ reviseKernel η g i S T := by
  unfold reviseKernel
  apply add_nonneg <;> split_ifs <;> first | exact (sigmoid_pos _).le | exact le_rfl

/-- Each row of the logit revision chain sums to one when there is at least one worker. -/
theorem logitRevisionKernel_row_sum (hn : 0 < n) (η : ℝ) (g : ℕ → ℝ) (S : Finset (Fin n)) :
    ∑ T, logitRevisionKernel η g S T = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [logitRevisionKernel, ← sum_div]
  rw [sum_comm]
  simp only [reviseKernel_row_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, div_self hn']

/-- One revision only moves between profiles that agree off worker `i`: if `S` and `T` differ
off `i`, the kernel is `0`. -/
theorem reviseKernel_eq_zero {η : ℝ} {g : ℕ → ℝ} {i : Fin n} {S T : Finset (Fin n)}
    (h : T.erase i ≠ S.erase i) : reviseKernel η g i S T = 0 := by
  have h1 : T ≠ insert i S := fun hT => h (by rw [hT, erase_insert_eq_erase])
  have h2 : T ≠ S.erase i := fun hT => h (by rw [hT, erase_idem])
  simp only [reviseKernel, h1, h2, ↓reduceIte, add_zero]

/-- Between profiles that agree off worker `i`, the kernel depends only on the target: it is
`σ(η g k)` into the profile with `i` and `σ(−η g k)` into the profile without `i`. -/
theorem reviseKernel_eq_target {η : ℝ} {g : ℕ → ℝ} {i : Fin n} {S T : Finset (Fin n)}
    (h : T.erase i = S.erase i) :
    reviseKernel η g i S T =
      if i ∈ T then sigmoid (η * g (T.erase i).card) else sigmoid (-(η * g (T.erase i).card)) := by
  have hins : insert i S = insert i (S.erase i) := insert_erase_eq_insert.symm
  by_cases hi : i ∈ T
  · have hT : T = insert i S := by rw [hins, ← h, insert_erase hi]
    simp only [reviseKernel, hT, ↓reduceIte, (insert_ne_erase i S), mem_insert_self, add_zero,
      erase_insert_eq_erase]
  · have hT : T = S.erase i := by rw [← h, erase_eq_of_notMem hi]
    have hne : S.erase i ≠ insert i S := (insert_ne_erase i S).symm
    simp only [reviseKernel, hT, hne, ↓reduceIte, notMem_erase, zero_add, erase_idem]

/-- **Detailed balance for one worker's revision.** The Gibbs weight times the revision kernel is
symmetric in the two profiles. -/
theorem reviseKernel_detailedBalance (η : ℝ) (g : ℕ → ℝ) (i : Fin n) (S T : Finset (Fin n)) :
    gibbsWeight η g S * reviseKernel η g i S T = gibbsWeight η g T * reviseKernel η g i T S := by
  by_cases h : T.erase i = S.erase i
  · rw [reviseKernel_eq_target h, reviseKernel_eq_target h.symm, h]
    -- Write both profiles as `A` or `A ∪ {i}` with `A = S \ {i}`, and use the identity of
    -- `gibbs_detailed_balance` at `A`.
    have hdb := gibbs_detailed_balance η g (S.erase i) i
    rw [erase_idem] at hdb
    have hA : ∀ U : Finset (Fin n), U.erase i = S.erase i →
        U = (if i ∈ U then insert i (S.erase i) else S.erase i) := fun U hU => by
      split_ifs with hi
      · rw [← hU, insert_erase hi]
      · rw [← hU, erase_eq_of_notMem hi]
    rw [hA S rfl, hA T h]
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;>
      simp only [hiS, hiT, ↓reduceIte, mem_insert_self, notMem_erase, erase_insert_eq_erase,
        erase_idem] <;>
      linarith [hdb]
  · rw [reviseKernel_eq_zero h, reviseKernel_eq_zero (Ne.symm h), mul_zero, mul_zero]

/-- **Detailed balance for the logit revision chain.** -/
theorem logitRevision_detailedBalance (η : ℝ) (g : ℕ → ℝ) (S T : Finset (Fin n)) :
    gibbsWeight η g S * logitRevisionKernel η g S T =
      gibbsWeight η g T * logitRevisionKernel η g T S := by
  simp only [logitRevisionKernel, mul_div_assoc', mul_sum, reviseKernel_detailedBalance]

/-! ### Stationarity and uniqueness -/

/-- The **Gibbs law**: the Gibbs weight divided by its total over all profiles. -/
noncomputable def gibbsLaw (η : ℝ) (g : ℕ → ℝ) (S : Finset (Fin n)) : ℝ :=
  gibbsWeight η g S / ∑ U : Finset (Fin n), gibbsWeight η g U

/-- **The Gibbs weight is stationary** for the logit revision chain. -/
theorem gibbsWeight_stationary (hn : 0 < n) (η : ℝ) (g : ℕ → ℝ) (T : Finset (Fin n)) :
    ∑ S, gibbsWeight η g S * logitRevisionKernel η g S T = gibbsWeight η g T :=
  stationary_of_detailedBalance _ _ (logitRevisionKernel_row_sum hn η g)
    (logitRevision_detailedBalance η g) T

/-- **The Gibbs law is stationary** for the logit revision chain. -/
theorem gibbsLaw_stationary (hn : 0 < n) (η : ℝ) (g : ℕ → ℝ) (T : Finset (Fin n)) :
    ∑ S, gibbsLaw η g S * logitRevisionKernel η g S T = gibbsLaw η g T := by
  simp only [gibbsLaw, div_mul_eq_mul_div, ← sum_div, gibbsWeight_stationary hn]

/-- The Gibbs law sums to one. -/
theorem gibbsLaw_sum (η : ℝ) (g : ℕ → ℝ) : ∑ S : Finset (Fin n), gibbsLaw η g S = 1 := by
  have hpos : 0 < ∑ U : Finset (Fin n), gibbsWeight η g U :=
    sum_pos (fun _ _ => exp_pos _) univ_nonempty
  simp only [gibbsLaw, ← sum_div, div_self hpos.ne']

/-- Every switch has positive probability: from `S`, worker `i` moves the chain to `S ∪ {i}` and
to `S \ {i}` with positive probability. -/
theorem logitRevisionKernel_pos (hn : 0 < n) (η : ℝ) (g : ℕ → ℝ) (S : Finset (Fin n))
    (i : Fin n) {T : Finset (Fin n)} (hT : T = insert i S ∨ T = S.erase i) :
    0 < logitRevisionKernel η g S T := by
  have hi : 0 < reviseKernel η g i S T := by
    unfold reviseKernel
    have h1 : 0 ≤ (if T = insert i S then sigmoid (η * g (S.erase i).card) else 0) := by
      split_ifs <;> first | exact (sigmoid_pos _).le | exact le_rfl
    have h2 : 0 ≤ (if T = S.erase i then sigmoid (-(η * g (S.erase i).card)) else 0) := by
      split_ifs <;> first | exact (sigmoid_pos _).le | exact le_rfl
    rcases hT with hT | hT
    · exact add_pos_of_pos_of_nonneg (by simp only [hT, ↓reduceIte, sigmoid_pos]) h2
    · exact add_pos_of_nonneg_of_pos h1 (by simp only [hT, ↓reduceIte, sigmoid_pos])
  have hle := single_le_sum (fun j _ => reviseKernel_nonneg η g j S T) (mem_univ i)
  exact div_pos (lt_of_lt_of_le hi hle)
    (by exact_mod_cast hn)

/-- **The maximum principle.** Let `h` be harmonic for the chain at `S`, with `h ≤ M` everywhere
and `h S = M`. Then `h T = M` at every `T` that the chain reaches from `S` with positive
probability. -/
theorem harmonic_max {α : Type*} [Fintype α] {P : α → α → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (hrow : ∀ x, ∑ y, P x y = 1) {h : α → ℝ} {M : ℝ} (hle : ∀ x, h x ≤ M) {x : α}
    (hharm : h x = ∑ y, P x y * h y) (hx : h x = M) {y : α} (hy : 0 < P x y) : h y = M := by
  have hsum : ∑ z, P x z * (M - h z) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hrow, one_mul, ← hharm, hx, sub_self]
  have hnn : ∀ z ∈ (univ : Finset α), 0 ≤ P x z * (M - h z) :=
    fun z _ => mul_nonneg (hP x z) (sub_nonneg.mpr (hle z))
  have hzero := (sum_eq_zero_iff_of_nonneg hnn).mp hsum y (mem_univ y)
  have := (mul_eq_zero.mp hzero).resolve_left hy.ne'
  linarith

/-- **The Gibbs law is the only stationary law.** With at least one worker, every real vector
`μ` of total mass one with `∑_S μ S P(S, T) = μ T` for every `T` is the Gibbs law. -/
theorem gibbsLaw_unique (hn : 0 < n) (η : ℝ) (g : ℕ → ℝ) {μ : Finset (Fin n) → ℝ}
    (hμ : ∀ T, ∑ S, μ S * logitRevisionKernel η g S T = μ T) (hsum : ∑ S, μ S = 1) :
    μ = gibbsLaw η g := by
  set P := logitRevisionKernel (n := n) η g
  set w := gibbsWeight (n := n) η g
  have hw : ∀ S, 0 < w S := fun S => exp_pos _
  -- The quotient `h = μ / w` is harmonic, by stationarity and detailed balance.
  set h : Finset (Fin n) → ℝ := fun S => μ S / w S
  have hharm : ∀ T, h T = ∑ S, P T S * h S := by
    intro T
    have hstat := hμ T
    have hrewrite : ∀ S, μ S * P S T = w T * (P T S * h S) := fun S => by
      have hdb : w S * P S T = w T * P T S := logitRevision_detailedBalance η g S T
      rw [show w T * (P T S * h S) = (w T * P T S) * μ S / w S by simp only [h]; ring, ← hdb]
      field_simp [(hw S).ne']
    simp only [hrewrite, ← mul_sum] at hstat
    rw [show h T = μ T / w T from rfl, ← hstat, mul_div_cancel_left₀ _ (hw T).ne']
  have hP0 : ∀ S T, 0 ≤ P S T := fun S T =>
    div_nonneg (sum_nonneg fun j _ => reviseKernel_nonneg η g j S T) (Nat.cast_nonneg n)
  have hrow := logitRevisionKernel_row_sum hn η g
  -- Take a profile where `h` is largest. The set where `h` is largest is closed under switches.
  obtain ⟨S₀, -, hS₀⟩ := exists_max_image (univ : Finset (Finset (Fin n))) h univ_nonempty
  set M := h S₀
  have hle : ∀ S, h S ≤ M := fun S => hS₀ S (mem_univ S)
  have hstep : ∀ S, h S = M → ∀ i : Fin n, h (insert i S) = M ∧ h (S.erase i) = M := by
    intro S hS i
    exact ⟨harmonic_max hP0 hrow hle (hharm S) hS
        (logitRevisionKernel_pos hn η g S i (Or.inl rfl)),
      harmonic_max hP0 hrow hle (hharm S) hS (logitRevisionKernel_pos hn η g S i (Or.inr rfl))⟩
  -- Removing workers one by one reaches the empty profile; adding them reaches every profile.
  have hdown : ∀ S, h S = M → h ∅ = M := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact id
    | insert a s ha ih =>
      intro hS
      have := (hstep _ hS a).2
      rw [erase_insert ha] at this
      exact ih this
  have hup : ∀ S, h S = M := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact hdown S₀ rfl
    | insert a s _ ih => exact (hstep s ih a).1
  -- So `μ = M w`, and the total mass fixes `M`.
  have hμw : ∀ S, μ S = M * w S := fun S => by
    have := hup S
    simp only [h] at this
    rw [← this, div_mul_cancel₀ _ (hw S).ne']
  have hW : 0 < ∑ U, w U := sum_pos (fun U _ => hw U) univ_nonempty
  have hM : M = 1 / ∑ U, w U := by
    rw [eq_div_iff hW.ne', ← hsum, mul_sum]
    exact sum_congr rfl fun S _ => (hμw S).symm
  funext S
  rw [hμw, hM, gibbsLaw, one_div_mul_eq_div]

/-- **Sanity for stationarity.** Two workers and the gain `g k = k − 1/4` (cheating pays once
another worker cheats) at precision `1`. The chain has at least one worker, the hypothesis of
stationarity and uniqueness. The Gibbs law is stationary, and it gives all-cheat strictly more
weight than all-honest. -/
theorem gibbs_stationary_sanity :
    let g : ℕ → ℝ := fun k => k - 1 / 4
    (∀ T : Finset (Fin 2), ∑ S, gibbsLaw 1 g S * logitRevisionKernel 1 g S T = gibbsLaw 1 g T) ∧
      gibbsLaw 1 g (∅ : Finset (Fin 2)) < gibbsLaw 1 g (univ : Finset (Fin 2)) := by
  intro g
  refine ⟨gibbsLaw_stationary (by norm_num) 1 g, ?_⟩
  have hpos : 0 < ∑ U : Finset (Fin 2), gibbsWeight 1 g U :=
    sum_pos (fun _ _ => exp_pos _) univ_nonempty
  rw [gibbsLaw, gibbsLaw, div_lt_div_iff_of_pos_right hpos]
  simp only [gibbsWeight, gainPotential, card_empty, card_univ, Fintype.card_fin, range_zero,
    sum_empty, sum_range_succ, g]
  norm_num

end LeanInterp.SwarmCollusion
