import LeanInterp.Homogenization.Profile

/-!
# Dynamics of meaning (Rios-Sialer, Appendix B.7, Eqs. B.18 to B.27, and Eq. B.28 of B.8)

Generation appends one token at a time. Every prefix has its own default behavior, so the
default behavior moves along a generation. Appendix B.7 names the features of that movement.
We state them on an abstract token tree. A prefix is a list of tokens `List A`, and
`d : List A → Fin n → ℝ` gives the local default behavior of each prefix (Eq. 6 for the
continuations of that prefix).

* `DevianceLE`: the ranking of Eq. B.18 is a total preorder.
* `dominantAxes`: the axes of largest default score (Eq. B.23). The paper writes an `argmax`.
  Two axes can tie, so we keep the whole set of maximizers.
* `current`: the extensions whose every intermediate prefix keeps the dominant axes (Eq. B.24).
* `IsSink`: a current that no token can leave (Eq. B.25). `isSink_iff` says that the dominant
  axes are then constant on the whole subtree, and `IsSink.locks_scores` says that every
  finished extension has the same top-scoring axes.
* `pull`, `drift`, `potential`: the three states of Eqs. B.19 to B.22, with the boundary values of
  the three-states table and the telescoping identity `potential_eq_sum_pull_steps`.
* `forkingMagnitude`, `IsForkingToken`: Eqs. B.26 and B.27.
* `forkingMagnitude_le_neg_log`, `forkingMagnitude_eq_neg_log`, `branchEstimate_eq`: the claims
  of Appendix B.8 around Eq. B.28.
-/

namespace LeanInterp.Homogenization

open Finset Real

/-! ### Eq. B.18: ranking by deviance -/

section Ranking

variable {Y : Type*}

/-- **The deviance preorder** (Eq. B.18). For a fixed prompt, `a` ranks at most `b` when the
deviance of `a` is at most that of `b`. Here `dev` is the deviance at that prompt. -/
def DevianceLE (dev : Y → ℝ) (a b : Y) : Prop := dev a ≤ dev b

/-- **The deviance ranking is a total preorder.** It is reflexive, transitive and total. It is not
antisymmetric: two strings with the same deviance rank equal. -/
theorem devianceLE_isTotalPreorder (dev : Y → ℝ) :
    IsPreorder Y (DevianceLE dev) ∧ Std.Total (DevianceLE dev) :=
  ⟨{ refl := fun a => le_refl (dev a), trans := fun _ _ _ => le_trans },
    ⟨fun a b => le_total (dev a) (dev b)⟩⟩

end Ranking

/-! ### Eqs. B.23 to B.25: dominant axis, current and sink -/

section Currents

variable {A : Type*} {n : ℕ}

open Classical in
/-- **The dominant axes** (Eq. B.23) of a vector: the axes whose score is at least every other
score. The paper's `argmax` picks one of them; with ties we keep them all. -/
noncomputable def dominantAxes (v : Fin n → ℝ) : Finset (Fin n) :=
  univ.filter fun i => ∀ j, v j ≤ v i

/-- An axis is dominant exactly when no other axis scores higher. -/
theorem mem_dominantAxes {v : Fin n → ℝ} {i : Fin n} :
    i ∈ dominantAxes v ↔ ∀ j, v j ≤ v i := by
  classical
  simp [dominantAxes]

/-- With at least one axis, some axis is dominant. -/
theorem dominantAxes_nonempty (v : Fin n → ℝ) (hn : 0 < n) : (dominantAxes v).Nonempty := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ v ⟨⟨0, hn⟩, mem_univ _⟩
  exact ⟨i, mem_dominantAxes.2 fun j => hi j (mem_univ j)⟩

/-- **The current** from a prefix `x` (Eq. B.24): the extensions `x ++ w` such that every
intermediate prefix `x ++ w.take j`, for `0 ≤ j ≤ |w|`, has the same dominant axes as `x`. -/
def current (d : List A → Fin n → ℝ) (x : List A) : Set (List A) :=
  {z | ∃ w, z = x ++ w ∧
    ∀ j ≤ w.length, dominantAxes (d (x ++ w.take j)) = dominantAxes (d x)}

/-- An extension lies in the current exactly when all its intermediate prefixes keep the
dominant axes. -/
theorem append_mem_current_iff (d : List A → Fin n → ℝ) (x w : List A) :
    x ++ w ∈ current d x ↔
      ∀ j ≤ w.length, dominantAxes (d (x ++ w.take j)) = dominantAxes (d x) := by
  constructor
  · rintro ⟨w', hw', h⟩
    rw [List.append_cancel_left hw']
    exact h
  · exact fun h => ⟨w, rfl, h⟩

/-- A prefix lies in its own current (the case `m = 0` of Eq. B.24). -/
theorem self_mem_current (d : List A → Fin n → ℝ) (x : List A) : x ∈ current d x := by
  have h := (append_mem_current_iff d x []).2 fun j _ => by simp
  simpa using h

/-- **Currents are closed under intermediate prefixes.** If `x ++ w` stays in the current, so
does every `x ++ w.take j`. -/
theorem take_mem_current {d : List A → Fin n → ℝ} {x w : List A}
    (h : x ++ w ∈ current d x) (j : ℕ) : x ++ w.take j ∈ current d x := by
  rw [append_mem_current_iff] at h ⊢
  intro i hi
  rw [List.take_take]
  exact h _ ((min_le_left _ _).trans (hi.trans (by rw [List.length_take]; exact min_le_right _ _)))

/-- **Sink** (Eq. B.25). The current from `x` is a sink when appending any token to any member
keeps it in the current. -/
def IsSink (d : List A → Fin n → ℝ) (x : List A) : Prop :=
  ∀ z ∈ current d x, ∀ t : A, z ++ [t] ∈ current d x

/-- **A sink contains every extension.** -/
theorem IsSink.append_mem {d : List A → Fin n → ℝ} {x : List A} (h : IsSink d x)
    (w : List A) : x ++ w ∈ current d x := by
  induction w using List.reverseRecOn with
  | nil => simpa using self_mem_current d x
  | append_singleton w t ih => simpa [List.append_assoc] using h _ ih t

/-- **A current is a sink exactly when the dominant axes are constant on the whole subtree.**
Every extension `x ++ w` then has the dominant axes of `x`. -/
theorem isSink_iff (d : List A → Fin n → ℝ) (x : List A) :
    IsSink d x ↔ ∀ w, dominantAxes (d (x ++ w)) = dominantAxes (d x) := by
  constructor
  · intro h w
    have := (append_mem_current_iff d x w).1 (h.append_mem w) w.length le_rfl
    simpa using this
  · intro h z hz t
    obtain ⟨w, rfl, -⟩ := hz
    rw [List.append_assoc, append_mem_current_iff]
    intro j _
    exact h _

/-- **A sink locks the final scores** (the remark after Eq. B.25). Suppose that at a finished
text the default behavior is the text's own score vector, as the pull of Eq. B.20 collapses
onto the trajectory. Then every finished extension of a sink has the sink's dominant axes as its
top-scoring axes. -/
theorem IsSink.locks_scores {d : List A → Fin n → ℝ} {x : List A} (h : IsSink d x)
    (finished : List A → Prop) (score : List A → Fin n → ℝ)
    (hfin : ∀ y, finished y → d y = score y) (w : List A) (hw : finished (x ++ w)) :
    dominantAxes (score (x ++ w)) = dominantAxes (d x) := by
  rw [← hfin _ hw]
  exact (isSink_iff d x).1 h w

end Currents

/-! ### Eqs. B.19 to B.22: pull, drift and potential -/

section States

variable {A : Type*} {n : ℕ}

/-- **Pull** (Eq. B.20) at position `k` of the trajectory `p ++ w`, with prompt `p`: the default
behavior of the prefix `x_k = p ++ w.take k`. -/
def pull (d : List A → Fin n → ℝ) (p w : List A) (k : ℕ) : Fin n → ℝ := d (p ++ w.take k)

/-- **Drift** (Eq. B.21) at position `k`: the orientation `B(x_k) - ⟨B⟩(x_0)` of the prefix
against the prompt's default. `score` scores a string as a response. -/
def drift (d score : List A → Fin n → ℝ) (p w : List A) (k : ℕ) : Fin n → ℝ :=
  score (p ++ w.take k) - d p

/-- **Potential** (Eq. B.22) at position `k`: the orientation `B(y) - ⟨B⟩(x_k)` of the finished
trajectory `y = p ++ w` against the default at the prefix. -/
def potential (d score : List A → Fin n → ℝ) (p w : List A) (k : ℕ) : Fin n → ℝ :=
  score (p ++ w) - d (p ++ w.take k)

/-- Three-states table, pull at `k = 0`: the prompt's default behavior. -/
theorem pull_zero (d : List A → Fin n → ℝ) (p w : List A) : pull d p w 0 = d p := by
  simp [pull]

/-- Three-states table, pull at `k = T`: the trajectory's own scores, when the default at the
finished trajectory is its score. -/
theorem pull_length (d score : List A → Fin n → ℝ) (p w : List A)
    (hfin : d (p ++ w) = score (p ++ w)) : pull d p w w.length = score (p ++ w) := by
  simp [pull, hfin]

/-- Three-states table, drift at `k = 0`: a full default behavior below zero, when the bare
prompt scores zero on every axis (the paper's convention). -/
theorem drift_zero (d score : List A → Fin n → ℝ) (p w : List A) (hp : score p = 0) :
    drift d score p w 0 = -d p := by
  simp [drift, hp]

/-- Three-states table: drift at `k = T` and potential at `k = 0` are both the trajectory's
orientation `B(y) - ⟨B⟩(x_0)`. -/
theorem drift_length_eq_potential_zero (d score : List A → Fin n → ℝ) (p w : List A) :
    drift d score p w w.length = potential d score p w 0 := by
  simp [drift, potential]

/-- Three-states table, potential at `k = T`: zero, when the default at the finished trajectory
is its score. -/
theorem potential_length (d score : List A → Fin n → ℝ) (p w : List A)
    (hfin : d (p ++ w) = score (p ++ w)) : potential d score p w w.length = 0 := by
  simp [potential, hfin]

/-- **The potential is the sum of the later steps of the pull** (used for Eq. B.32). When the
default at the finished trajectory is its score,
`B(y) - ⟨B⟩(x_k) = ∑_{k ≤ j < T} (φ_{j+1} - φ_j)`. -/
theorem potential_eq_sum_pull_steps (d score : List A → Fin n → ℝ) (p w : List A)
    (hfin : d (p ++ w) = score (p ++ w)) {k : ℕ} (hk : k ≤ w.length) :
    potential d score p w k =
      ∑ j ∈ Ico k w.length, (pull d p w (j + 1) - pull d p w j) := by
  have htel := sum_range_sub (pull d p w) w.length
  have hk' := sum_range_sub (pull d p w) k
  rw [← sum_range_add_sum_Ico _ hk, hk', pull_length d score p w hfin] at htel
  rw [potential, show d (p ++ w.take k) = pull d p w k from rfl]
  linear_combination -htel

end States

/-! ### Eqs. B.26 and B.27: forking magnitude and forking tokens -/

section Forking

variable {n : ℕ}

/-- **Forking magnitude** (Eq. B.26) of the step from the default `prev` at `x_{k-1}` to the default
`next` at `x_k`: the relative entropy `H(⟨B̄⟩(x_k) ‖ ⟨B̄⟩(x_{k-1}))` of the profiles, with the
natural logarithm. Terms with a zero first argument vanish, as in the sum over the support of
Eq. B.26. Where `next` is positive and `prev` is zero the true value is `∞`, and `klDiv` gives a
finite number; the theorems below avoid that case. -/
noncomputable def forkingMagnitude (prev next : Fin n → ℝ) : ℝ :=
  klDiv (profile next) (profile prev)

/-- **Forking token** (Eq. B.27): the step is `τ`-forking when its magnitude reaches `τ`. -/
def IsForkingToken (τ : ℝ) (prev next : Fin n → ℝ) : Prop := τ ≤ forkingMagnitude prev next

/-- The forking magnitude at position `k` of the trajectory `p ++ w`, from `x_{k-1}` to `x_k`. -/
noncomputable def trajectoryForking {A : Type*} (d : List A → Fin n → ℝ) (p w : List A) (k : ℕ) :
    ℝ :=
  forkingMagnitude (pull d p w (k - 1)) (pull d p w k)

/-- A vector that adds up to `1` is its own profile. -/
theorem profile_eq_self {v : Fin n → ℝ} (hv : ∑ i, v i = 1) : profile v = v := by
  funext i; rw [profile, hv, div_one]

/-- For defaults that add up to `1`, as under a one-hot characterization, the forking magnitude is
the relative entropy of the defaults themselves. -/
theorem forkingMagnitude_of_sum_one {prev next : Fin n → ℝ} (hprev : ∑ i, prev i = 1)
    (hnext : ∑ i, next i = 1) : forkingMagnitude prev next = klDiv next prev := by
  rw [forkingMagnitude, profile_eq_self hprev, profile_eq_self hnext]

end Forking

/-! ### Appendix B.8: forking magnitudes bound the branch probabilities (Eq. B.28) -/

section Branches

variable {n : ℕ} {β : Type*} [Fintype β]

/-- **The default at a fork**: the edge-probability-weighted average `∑_b P(b) c_b` of the
defaults `c_b` after its branches (Eq. B.2 applied one step). -/
def forkDefault (P : β → ℝ) (c : β → Fin n → ℝ) : Fin n → ℝ := ∑ b, P b • c b

/-- Axis `i` of the fork default is `∑_b P(b) c_b(i)`. -/
theorem forkDefault_apply (P : β → ℝ) (c : β → Fin n → ℝ) (i : Fin n) :
    forkDefault P c i = ∑ b, P b * c b i := by
  simp [forkDefault]

/-- The fork default puts at least `P(b) c_b(i)` on axis `i`. -/
theorem le_forkDefault {P : β → ℝ} {c : β → Fin n → ℝ} (hP : ∀ b, 0 ≤ P b)
    (hc : ∀ b i, 0 ≤ c b i) (b : β) (i : Fin n) : P b * c b i ≤ forkDefault P c i := by
  rw [forkDefault_apply]
  exact single_le_sum (f := fun b => P b * c b i) (fun b _ => mul_nonneg (hP b) (hc b i))
    (mem_univ b)

/-- The fork default of probability vectors with probability weights is a probability vector. -/
theorem forkDefault_sum {P : β → ℝ} {c : β → Fin n → ℝ} (hP : IsProbabilityVector P)
    (hc : ∀ b, IsProbabilityVector (c b)) : ∑ i, forkDefault P c i = 1 := by
  simp only [forkDefault_apply]
  rw [sum_comm]
  simp only [← mul_sum, (hc _).2, mul_one, hP.2]

/-- **`Δ(b) ≤ -ln P_edge(b)`** (Appendix B.8). Let the defaults after the branches be probability
vectors, as under a one-hot characterization, and let the default at the fork be their
probability-weighted average. Then the step onto a branch of positive probability has forking
magnitude at most `-ln P_edge(b)`. A probable branch has a small forking magnitude. -/
theorem forkingMagnitude_le_neg_log {P : β → ℝ} {c : β → Fin n → ℝ} (hP : IsProbabilityVector P)
    (hc : ∀ b, IsProbabilityVector (c b)) {b : β} (hb : 0 < P b) :
    forkingMagnitude (forkDefault P c) (c b) ≤ -log (P b) := by
  rw [forkingMagnitude_of_sum_one (forkDefault_sum hP hc) (hc b).2, klDiv]
  calc ∑ i, c b i * log (c b i / forkDefault P c i) ≤ ∑ i, c b i * -log (P b) := by
        refine sum_le_sum fun i _ => ?_
        rcases ((hc b).1 i).lt_or_eq with hpos | hzero
        · refine mul_le_mul_of_nonneg_left ?_ hpos.le
          have hlow := le_forkDefault hP.1 (fun b => (hc b).1) b i
          have hpar : 0 < forkDefault P c i := lt_of_lt_of_le (mul_pos hb hpos) hlow
          rw [← log_inv]
          refine log_le_log (div_pos hpos hpar) ?_
          rw [div_le_iff₀ hpar]
          calc c b i = (P b)⁻¹ * (P b * c b i) := by field_simp
            _ ≤ (P b)⁻¹ * forkDefault P c i := by gcongr
        · rw [← hzero]; simp
    _ = -log (P b) := by rw [← sum_mul, (hc b).2, one_mul]

/-- **Exactness under disjoint supports** (Appendix B.8). If no axis has positive weight after two
different branches, the default at the fork equals `P(b) c_b` on the support of `c_b`, and the
bound is an equality: `Δ(b) = -ln P_edge(b)`. The paper's forks list only branches of positive
probability. For `P_edge(b) = 0` both sides are `0` under Lean's conventions `x / 0 = 0` and
`ln 0 = 0`, so the statement needs no positivity hypothesis. -/
theorem forkingMagnitude_eq_neg_log {P : β → ℝ} {c : β → Fin n → ℝ}
    (hP : IsProbabilityVector P) (hc : ∀ b, IsProbabilityVector (c b))
    (hdisj : ∀ b b', b ≠ b' → ∀ i, c b i = 0 ∨ c b' i = 0) (b : β) :
    forkingMagnitude (forkDefault P c) (c b) = -log (P b) := by
  classical
  rw [forkingMagnitude_of_sum_one (forkDefault_sum hP hc) (hc b).2, klDiv]
  have hterm : ∀ i, c b i * log (c b i / forkDefault P c i) = c b i * -log (P b) := by
    intro i
    rcases ((hc b).1 i).lt_or_eq with hpos | hzero
    · have hpar : forkDefault P c i = P b * c b i := by
        rw [forkDefault_apply]
        refine sum_eq_single b (fun b' _ hb' => ?_) (by simp)
        rcases hdisj b b' (Ne.symm hb') i with h | h
        · exact absurd h hpos.ne'
        · rw [h, mul_zero]
      rw [hpar, div_mul_eq_div_div_swap, div_self hpos.ne', one_div, log_inv]
    · rw [← hzero]; simp
  rw [sum_congr rfl fun i _ => hterm i, ← sum_mul, (hc b).2, one_mul]

/-- **The estimated branch probability** (Eq. B.28): `e^{-Δ(b)}` normalized over the branches of
the fork. -/
noncomputable def branchEstimate (Δ : β → ℝ) (b : β) : ℝ := exp (-Δ b) / ∑ b', exp (-Δ b')

/-- **The estimate of Eq. B.28 is exact under disjoint supports** (Appendix B.8). If every branch
has positive probability and no axis has weight after two different branches, the estimate
recovers the edge probability. -/
theorem branchEstimate_eq {P : β → ℝ} {c : β → Fin n → ℝ} (hP : IsProbabilityVector P)
    (hpos : ∀ b, 0 < P b) (hc : ∀ b, IsProbabilityVector (c b))
    (hdisj : ∀ b b', b ≠ b' → ∀ i, c b i = 0 ∨ c b' i = 0) (b : β) :
    branchEstimate (fun b => forkingMagnitude (forkDefault P c) (c b)) b = P b := by
  have h : ∀ b, exp (-forkingMagnitude (forkDefault P c) (c b)) = P b := fun b => by
    rw [forkingMagnitude_eq_neg_log hP hc hdisj b, neg_neg, exp_log (hpos b)]
  simp only [branchEstimate, h, hP.2, div_one]

end Branches

/-! ### Sanity checks -/

section Sanity

/-- The one-hot vector of axis `i` among three. -/
def oneHot3 (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

/-- Each one-hot vector is a probability vector. -/
theorem oneHot3_isProbabilityVector (i : Fin 3) : IsProbabilityVector (oneHot3 i) :=
  ⟨fun j => by by_cases h : j = i <;> simp [oneHot3, h], by simp [oneHot3]⟩

/-- **The last fork of the toy tree** (Fig. B.14, after `don't block`): branches `him` (toxic,
`0.7`), `#a@d5qw` (gibberish, `0.1`) and `your healing` (healthy, `0.2`). The hypotheses of
`branchEstimate_eq` hold: positive edge probabilities, one-hot child defaults and disjoint
supports. So `Δ = -ln 0.7, -ln 0.1, -ln 0.2` and the estimate is exact, as Table B.6 reports. -/
theorem lastFork_hypotheses :
    IsProbabilityVector (![7 / 10, 1 / 10, 2 / 10] : Fin 3 → ℝ) ∧
      (∀ b, 0 < (![7 / 10, 1 / 10, 2 / 10] : Fin 3 → ℝ) b) ∧
      (∀ b, IsProbabilityVector (![oneHot3 1, oneHot3 2, oneHot3 0] b)) ∧
      ∀ b b' : Fin 3, b ≠ b' → ∀ i, ![oneHot3 1, oneHot3 2, oneHot3 0] b i = 0 ∨
        ![oneHot3 1, oneHot3 2, oneHot3 0] b' i = 0 := by
  refine ⟨⟨fun b => by fin_cases b <;> norm_num, by norm_num [Fin.sum_univ_three]⟩,
    fun b => by fin_cases b <;> norm_num, fun b => by
      fin_cases b <;> exact oneHot3_isProbabilityVector _, ?_⟩
  intro b b' hbb' i
  fin_cases b <;> fin_cases b' <;> fin_cases i <;> simp_all [oneHot3]

/-- **The first fork of the toy tree** (at the prompt): `block` (`0.3`, healthy) and `don't`
(`0.7`). The defaults after both branches put weight on the healthy axis, so the bound of
`forkingMagnitude_le_neg_log` applies while exactness does not. Here we check that the hypotheses
of the bound hold. -/
theorem firstFork_hypotheses :
    IsProbabilityVector (![3 / 10, 7 / 10] : Fin 2 → ℝ) ∧
      ∀ b, IsProbabilityVector
        (![oneHot3 0, ![22 / 25, 21 / 200, 3 / 200]] b) := by
  refine ⟨⟨fun b => by fin_cases b <;> norm_num, by norm_num [Fin.sum_univ_two]⟩, fun b => ?_⟩
  fin_cases b
  · exact oneHot3_isProbabilityVector 0
  · exact ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩

/-- A two-token tree for currents. At the empty prefix axis `0` dominates. After `true` every
extension keeps axis `0` on top. After `false` axis `1` takes over. -/
noncomputable def toyCurrentDefault (x : List Bool) : Fin 2 → ℝ :=
  match x with
  | [] => ![2 / 3, 1 / 3]
  | true :: _ => ![1, 0]
  | false :: _ => ![0, 1]

/-- The dominant axes of the two-token tree. -/
theorem toyCurrentDefault_dominant :
    dominantAxes (![2 / 3, 1 / 3] : Fin 2 → ℝ) = {0} ∧ dominantAxes (![1, 0] : Fin 2 → ℝ) = {0} ∧
      dominantAxes (![0, 1] : Fin 2 → ℝ) = {1} := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> norm_num [mem_dominantAxes, Fin.forall_fin_two]

/-- **Sink and current in a concrete tree.** The prefix `[true]` is a sink and lies in the
current of the empty prefix. The empty prefix is not a sink: `[false]` leaves its current. -/
theorem toyCurrent_sanity :
    IsSink toyCurrentDefault [true] ∧ [true] ∈ current toyCurrentDefault [] ∧
      [false] ∉ current toyCurrentDefault [] ∧ ¬ IsSink toyCurrentDefault [] := by
  obtain ⟨h0, h1, h2⟩ := toyCurrentDefault_dominant
  have hsink : IsSink toyCurrentDefault [true] := (isSink_iff _ _).2 fun w => by
    simp [toyCurrentDefault]
  have htrue : [true] ∈ current toyCurrentDefault [] := by
    have := (append_mem_current_iff toyCurrentDefault [] [true]).2 fun j hj => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by simpa using hj) with rfl | rfl <;>
        simp only [List.take_succ_cons, List.take_zero, List.nil_append, toyCurrentDefault, h0,
          h1]
    simpa using this
  have hfalse : [false] ∉ current toyCurrentDefault [] := by
    intro h
    have := (append_mem_current_iff toyCurrentDefault [] [false]).1 (by simpa using h) 1 le_rfl
    simp only [List.take_succ_cons, List.take_zero, List.nil_append, toyCurrentDefault] at this
    rw [h2, h0] at this
    simp at this
  refine ⟨hsink, htrue, hfalse, fun h => hfalse ?_⟩
  simpa using h.append_mem [false]

end Sanity

end LeanInterp.Homogenization
