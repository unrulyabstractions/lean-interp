import LeanInterp.SpectralHomogenization.PooledDrift

/-!
# The effective-size bracket under Doeblin mixing

The pooled drift law (`promptStep_pooledMeanSqDeviance`) says how much pooled diversity one round
of the self-consuming chain removes: `(1/M) ∑ₓ π(x)² V_t(x)`. This file bounds that amount by the
pooled diversity itself. The bounds give the design's target S4(a) and S4(b).

* **Lower bound, every round.** The removed amount is at most `π_max / M` times the pooled
  diversity, because within is at most pooled. Hence `E V̄_{t+1} ≥ (1 − π_max/M) E V̄_t`.
* **Upper bound under mixing.** The filter `S` is **Doeblin with constant `ε`** when
  `S(x, u) ≥ ε π(u)` for all `x` and `u`. Then every row of a smoothed state contains a share
  `ε` of the pooled law. Concavity gives `V(x) ≥ ε V̄`. Hence
  `E V̄_{t+1} ≤ (1 − ε ∑π²/M) E V̄_t` from the second round on.

So the pooled diversity decays geometrically, at a rate between `1 − π_max/M` and
`1 − ε ∑π²/M`, while the pooled law keeps its mean (`promptExpect_pooledProfile`). One global
norm forms. Population genetics calls `M / ∑π²` the effective size of a structured population.
With complete mixing and uniform weights both bounds equal `1 − 1/(dM)`: the chain is one pool
of `dM` samples.

The upper bound needs the state to be in the range of `S`. That is why it starts at round `1`. At
an arbitrary start it can fail.

## Main declarations

* `driftTerm_le`, `doeblin_le_promptRefit`: the two one-round comparisons.
* `pooled_lower_bracket`, `pooled_lower_bound`: S4(a).
* `pooled_upper_bracket_of_doeblin`, `pooled_upper_bound_of_doeblin`: S4(b).
* `tendsto_pooled_zero_of_doeblin`: the pooled diversity tends to `0` (S4(b)).
* `completeMixing_pooled_step`: both bounds meet under complete mixing.
* `lazyPair_doeblin_hypotheses`, `tendsto_pooled_lazyPair`: a non-degenerate instance.
-/

namespace LeanInterp.SpectralHomogenization

open Finset Filter Topology LeanInterp.Homogenization LeanInterp.BehaviorDynamics

variable {X : Type*} [Fintype X] [DecidableEq X] {n M r : ℕ}
variable {S : Matrix X X ℝ} {π : X → ℝ} {p : X → Fin n → ℝ}

/-! ### The two one-round comparisons -/

omit [DecidableEq X] in
/-- **The drift term is at most `π_max` times the pooled diversity.** On a prompt state,
`∑ₓ π(x)² V(x) ≤ π_max ∑ₓ π(x) V(x) ≤ π_max V̄`. The last step is concavity: within is at most
pooled. -/
theorem driftTerm_le (hπ : IsProbabilityVector π) {πmax : ℝ} (hmax : ∀ x, π x ≤ πmax)
    (B : BehaviorCharacterization (Fin n) r) {q : X → Fin n → ℝ} (hq : IsPromptState q) :
    ∑ x, π x ^ 2 * profileMeanSqDeviance B (q x) ≤
      πmax * profileMeanSqDeviance B (pooledProfile π q) := by
  obtain ⟨x₀⟩ := hπ.nonempty
  have hmax0 : 0 ≤ πmax := (hπ.1 x₀).trans (hmax x₀)
  have hpoint : ∀ x, π x ^ 2 * profileMeanSqDeviance B (q x) ≤
      πmax * (π x * profileMeanSqDeviance B (q x)) := fun x => by
    have hV := profileMeanSqDeviance_nonneg B (hq x)
    have := mul_le_mul_of_nonneg_right (hmax x) (mul_nonneg (hπ.1 x) hV)
    nlinarith
  calc ∑ x, π x ^ 2 * profileMeanSqDeviance B (q x)
      ≤ ∑ x, πmax * (π x * profileMeanSqDeviance B (q x)) := sum_le_sum fun x _ => hpoint x
    _ = πmax * ∑ x, π x * profileMeanSqDeviance B (q x) := (mul_sum _ _ _).symm
    _ ≤ πmax * profileMeanSqDeviance B (pooledProfile π q) :=
        mul_le_mul_of_nonneg_left (wsum_profileMeanSqDeviance_le B π hπ.1 hπ.2 q) hmax0

/-- **Doeblin mixing puts a share of the pooled law in every row.** Let `S(x, u) ≥ ε π(u)`. After
a round, the law at `x` is `ε p̄ + ∑ᵤ (S(x, u) − ε π(u)) p̂(u)`, a mixture with weight `ε` on the
pooled law. Concavity of `E[∂²]` then gives `V(x) ≥ ε V̄`. -/
theorem doeblin_le_promptRefit (hS : S ∈ Matrix.rowStochastic ℝ X)
    (hπS : Matrix.vecMul π S = π) (hπ1 : ∑ x, π x = 1) (hM : 0 < M)
    (B : BehaviorCharacterization (Fin n) r) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x u, ε * π u ≤ S x u) (z : X → Fin M → Fin n) (x : X) :
    ε * profileMeanSqDeviance B (pooledProfile π (promptRefit S z)) ≤
      profileMeanSqDeviance B (promptRefit S z x) := by
  set m := fun u => sampledMessage (z u)
  have hpool : pooledProfile π (promptRefit S z) = fun i => ∑ u, π u * m u i :=
    pooledProfile_promptRefit hπS z
  let c : Option X → ℝ := fun o => o.elim ε fun u => S x u - ε * π u
  let w : Option X → Fin n → ℝ := fun o => o.elim (pooledProfile π (promptRefit S z)) m
  have hc : ∀ o, 0 ≤ c o := by
    rintro (_ | u)
    · exact hε0
    · exact sub_nonneg.2 (hε x u)
  have hc1 : ∑ o, c o = 1 := by
    rw [Fintype.sum_option]
    simp only [c, Option.elim, sum_sub_distrib, ← mul_sum, hπ1,
      Matrix.sum_row_of_mem_rowStochastic hS x]
    ring
  have hmix : (fun y => ∑ o, c o * w o y) = promptRefit S z x := by
    funext y
    rw [Fintype.sum_option]
    simp only [c, w, Option.elim, hpool, promptRefit]
    have hsplit : ∑ u, (S x u - ε * π u) * m u y =
        ∑ u, S x u * m u y - ε * ∑ u, π u * m u y := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun u _ => by ring
    rw [hsplit]
    ring
  have hconc := wsum_profileMeanSqDeviance_le B c hc hc1 w
  rw [hmix, Fintype.sum_option] at hconc
  have hrest : 0 ≤ ∑ u, c (some u) * profileMeanSqDeviance B (w (some u)) :=
    sum_nonneg fun u _ => mul_nonneg (hc _)
      (profileMeanSqDeviance_nonneg B (sampledMessage_isProbabilityVector hM (z u)))
  simp only [c, w, Option.elim] at hconc hrest
  linarith

/-! ### S4(a): the lower bound -/

/-- **The lower bracket, one round** (S4(a)). For every round `t`,
`E V̄_{t+1} ≥ (1 − π_max/M) E V̄_t`, where `π_max` bounds every prompt weight. -/
theorem pooled_lower_bracket (hS : S ∈ Matrix.rowStochastic ℝ X)
    (hπS : Matrix.vecMul π S = π) (hπ : IsProbabilityVector π) (hM : 0 < M)
    (B : BehaviorCharacterization (Fin n) r) {πmax : ℝ} (hmax : ∀ x, π x ≤ πmax) (t : ℕ)
    (hp : IsPromptState p) :
    (1 - πmax / M) * promptExpect S M t (fun q => profileMeanSqDeviance B (pooledProfile π q)) p ≤
      promptExpect S M (t + 1) (fun q => profileMeanSqDeviance B (pooledProfile π q)) p := by
  set V : (X → Fin n → ℝ) → ℝ := fun q => profileMeanSqDeviance B (pooledProfile π q)
  have hsmul : (1 - πmax / M) * promptExpect S M t V p =
      promptExpect S M t ((1 - πmax / M) • V) p := by
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [promptExpect_succ', hsmul]
  refine promptExpect_mono hS hM t (fun q hq => ?_) hp
  rw [Pi.smul_apply, smul_eq_mul,
    promptStep_pooledMeanSqDeviance hπS (fun x => (hq x).2) hM B]
  have hdrift := driftTerm_le hπ hmax B hq
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have : 1 / (M : ℝ) * ∑ x, π x ^ 2 * profileMeanSqDeviance B (q x) ≤
      πmax / M * profileMeanSqDeviance B (pooledProfile π q) := by
    rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hdrift hM'.le
  linarith

/-- **The lower bound after `t` rounds** (S4(a)): `(1 − π_max/M)^t V̄₀ ≤ E V̄_t`, when
`π_max ≤ M`. -/
theorem pooled_lower_bound (hS : S ∈ Matrix.rowStochastic ℝ X)
    (hπS : Matrix.vecMul π S = π) (hπ : IsProbabilityVector π) (hM : 0 < M)
    (B : BehaviorCharacterization (Fin n) r) {πmax : ℝ} (hmax : ∀ x, π x ≤ πmax)
    (hle : πmax ≤ M) (t : ℕ) (hp : IsPromptState p) :
    (1 - πmax / M) ^ t * profileMeanSqDeviance B (pooledProfile π p) ≤
      promptExpect S M t (fun q => profileMeanSqDeviance B (pooledProfile π q)) p := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hrate : 0 ≤ 1 - πmax / M := sub_nonneg.2 ((div_le_one hM').2 hle)
  induction t with
  | zero => simp
  | succ t ih =>
    calc (1 - πmax / M) ^ (t + 1) * profileMeanSqDeviance B (pooledProfile π p)
        = (1 - πmax / M) * ((1 - πmax / M) ^ t *
            profileMeanSqDeviance B (pooledProfile π p)) := by ring
      _ ≤ (1 - πmax / M) *
            promptExpect S M t (fun q => profileMeanSqDeviance B (pooledProfile π q)) p :=
          mul_le_mul_of_nonneg_left ih hrate
      _ ≤ _ := pooled_lower_bracket hS hπS hπ hM B hmax t hp

/-! ### S4(b): the upper bound under Doeblin mixing -/

/-- **The upper bracket, one round, under Doeblin mixing** (S4(b)). If `S(x, u) ≥ ε π(u)` for all
`x, u`, then from round `1` on, `E V̄_{t+1} ≤ (1 − ε ∑π²/M) E V̄_t`. Round `0` is excluded: the
start need not be in the range of `S`. -/
theorem pooled_upper_bracket_of_doeblin (hS : S ∈ Matrix.rowStochastic ℝ X)
    (hπS : Matrix.vecMul π S = π) (hπ1 : ∑ x, π x = 1) (hM : 0 < M)
    (B : BehaviorCharacterization (Fin n) r) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x u, ε * π u ≤ S x u) {t : ℕ} (ht : 1 ≤ t) (hp : IsPromptState p) :
    promptExpect S M (t + 1) (fun q => profileMeanSqDeviance B (pooledProfile π q)) p ≤
      (1 - ε * (∑ x, π x ^ 2) / M) *
        promptExpect S M t (fun q => profileMeanSqDeviance B (pooledProfile π q)) p := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  set V : (X → Fin n → ℝ) → ℝ := fun q => profileMeanSqDeviance B (pooledProfile π q)
  set c : ℝ := 1 - ε * (∑ x, π x ^ 2) / M
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hstate : ∀ z : X → Fin M → Fin n, promptStep S M V (promptRefit S z) ≤
      c * V (promptRefit S z) := fun z => by
    have hq := promptRefit_isPromptState hS hM z
    rw [promptStep_pooledMeanSqDeviance hπS (fun x => (hq x).2) hM B]
    have hlow : ∑ x, π x ^ 2 * (ε * V (promptRefit S z)) ≤
        ∑ x, π x ^ 2 * profileMeanSqDeviance B (promptRefit S z x) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (doeblin_le_promptRefit hS hπS hπ1 hM B hε0 hε z x) (sq_nonneg _)
    rw [← sum_mul] at hlow
    have hscaled := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 1 / M)
    have hrate : c * V (promptRefit S z) =
        V (promptRefit S z) - 1 / M * ((∑ x, π x ^ 2) * (ε * V (promptRefit S z))) := by
      simp only [c]
      ring
    rw [hrate]
    simp only [V] at hscaled ⊢
    linarith
  have hpoint : ∀ q, IsPromptState q →
      promptStep S M (promptStep S M V) q ≤ (c • promptStep S M V) q := fun q hq => by
    rw [Pi.smul_apply, smul_eq_mul, promptStep_apply, promptStep_apply, mul_sum]
    exact sum_le_sum fun z _ => by
      have := mul_le_mul_of_nonneg_left (hstate z) (promptSampleWeight_nonneg hq z)
      linarith
  rw [promptExpect_succ', promptExpect_succ', promptExpect_succ']
  calc promptExpect S M s (promptStep S M (promptStep S M V)) p
      ≤ promptExpect S M s (c • promptStep S M V) p := promptExpect_mono hS hM s hpoint hp
    _ = c * promptExpect S M s (promptStep S M V) p := by
        rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]

/-- **The Doeblin constant is at most `1`**, and the upper rate lies in `[0, 1]`. -/
theorem doeblin_rate_mem (hS : S ∈ Matrix.rowStochastic ℝ X) (hπ : IsProbabilityVector π)
    (hM : 0 < M) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ x u, ε * π u ≤ S x u) :
    ε ≤ 1 ∧ 0 ≤ 1 - ε * (∑ x, π x ^ 2) / M ∧ 1 - ε * (∑ x, π x ^ 2) / M ≤ 1 := by
  obtain ⟨x₀⟩ := hπ.nonempty
  have hε1 : ε ≤ 1 := by
    have h := sum_le_sum fun u (_ : u ∈ univ) => hε x₀ u
    rw [← mul_sum, hπ.2, mul_one, Matrix.sum_row_of_mem_rowStochastic hS x₀] at h
    exact h
  have hsq : ∑ x, π x ^ 2 ≤ 1 := by
    calc ∑ x, π x ^ 2 ≤ ∑ x, π x := sum_le_sum fun x _ => by
          have := hπ.le_one x
          nlinarith [hπ.1 x]
      _ = 1 := hπ.2
  have hsq0 : 0 ≤ ∑ x, π x ^ 2 := sum_nonneg fun x _ => sq_nonneg _
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hfrac : (∑ x, π x ^ 2) / M ≤ 1 := (div_le_one (by linarith)).2 (hsq.trans hM1)
  have hfrac0 : 0 ≤ (∑ x, π x ^ 2) / M := by positivity
  rw [mul_div_assoc]
  refine ⟨hε1, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- **The upper bound after `t` rounds under Doeblin mixing** (S4(b)):
`E V̄_t ≤ (1 − ε ∑π²/M)^{t−1} V̄₀`. For `t = 0` the exponent is `0` and the bound is equality. -/
theorem pooled_upper_bound_of_doeblin (hS : S ∈ Matrix.rowStochastic ℝ X)
    (hπS : Matrix.vecMul π S = π) (hπ : IsProbabilityVector π) (hM : 0 < M)
    (B : BehaviorCharacterization (Fin n) r) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x u, ε * π u ≤ S x u) (t : ℕ) (hp : IsPromptState p) :
    promptExpect S M t (fun q => profileMeanSqDeviance B (pooledProfile π q)) p ≤
      (1 - ε * (∑ x, π x ^ 2) / M) ^ (t - 1) * profileMeanSqDeviance B (pooledProfile π p) := by
  have hrate := (doeblin_rate_mem hS hπ hM hε0 hε).2.1
  rcases t with _ | s
  · simp
  · induction s with
    | zero =>
      simpa using promptExpect_pooledMeanSqDeviance_le hS hπS hM B 1 hp
    | succ s ih =>
      calc promptExpect S M (s + 1 + 1) (fun q => profileMeanSqDeviance B (pooledProfile π q)) p
          ≤ (1 - ε * (∑ x, π x ^ 2) / M) *
              promptExpect S M (s + 1) (fun q => profileMeanSqDeviance B (pooledProfile π q)) p :=
            pooled_upper_bracket_of_doeblin hS hπS hπ.2 hM B hε0 hε (by omega) hp
        _ ≤ (1 - ε * (∑ x, π x ^ 2) / M) * ((1 - ε * (∑ x, π x ^ 2) / M) ^ s *
              profileMeanSqDeviance B (pooledProfile π p)) := by
            simpa using mul_le_mul_of_nonneg_left ih hrate
        _ = _ := by simp only [Nat.add_sub_cancel]; ring

/-- **One global norm forms under Doeblin mixing** (S4(b)). If `ε > 0`, the expected pooled
diversity tends to `0`. The pooled law keeps its mean (`promptExpect_pooledProfile`), so every
run collapses onto one law shared by all prompts, drawn around the starting pooled law. -/
theorem tendsto_pooled_zero_of_doeblin (hS : S ∈ Matrix.rowStochastic ℝ X)
    (hπS : Matrix.vecMul π S = π) (hπ : IsProbabilityVector π) (hM : 0 < M)
    (B : BehaviorCharacterization (Fin n) r) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ∀ x u, ε * π u ≤ S x u) (hp : IsPromptState p) :
    Tendsto (fun t => promptExpect S M t
      (fun q => profileMeanSqDeviance B (pooledProfile π q)) p) atTop (𝓝 0) := by
  set c : ℝ := 1 - ε * (∑ x, π x ^ 2) / M
  obtain ⟨-, hc0, -⟩ := doeblin_rate_mem hS hπ hM hε0.le hε
  have hsq_pos : 0 < ∑ x, π x ^ 2 := by
    obtain ⟨x₀, -, hx₀⟩ : ∃ x ∈ univ, π x ≠ 0 :=
      exists_ne_zero_of_sum_ne_zero (hπ.2 ▸ one_ne_zero)
    exact lt_of_lt_of_le (by positivity) (single_le_sum (fun x _ => sq_nonneg (π x))
      (mem_univ x₀))
  have hc1 : c < 1 := by
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have : 0 < ε * (∑ x, π x ^ 2) / M := by positivity
    simp only [c]
    linarith
  have hgeo : Tendsto (fun t => c ^ (t - 1) * profileMeanSqDeviance B (pooledProfile π p))
      atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp
      (tendsto_sub_atTop_nat 1)).mul_const (profileMeanSqDeviance B (pooledProfile π p))
    simpa only [zero_mul, Function.comp_def] using this
  refine squeeze_zero (fun t => ?_) (fun t => pooled_upper_bound_of_doeblin hS hπS hπ hM B
    hε0.le hε t hp) hgeo
  have h0 := promptExpect_mono hS hM t (f := 0)
    (g := fun q => profileMeanSqDeviance B (pooledProfile π q))
    (fun q hq => profileMeanSqDeviance_nonneg B
      (isProbabilityVector_pooledProfile hπ hq)) hp
  simpa only [map_zero, Pi.zero_apply] using h0

/-! ### Complete mixing: both bounds meet -/

/-- **Complete mixing** `S = 1 πᵀ`: every prompt takes the pooled law, `S(x, u) = π(u)`. -/
def completeMixing (π : X → ℝ) : Matrix X X ℝ :=
  Matrix.of fun _ u => π u

/-- Complete mixing is row-stochastic when `π` is a probability vector. -/
theorem completeMixing_rowStochastic (hπ : IsProbabilityVector π) :
    completeMixing π ∈ Matrix.rowStochastic ℝ X := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact ⟨fun _ u => hπ.1 u, fun _ => hπ.2⟩

omit [DecidableEq X] in
/-- The weights `π` are stationary for complete mixing. -/
theorem completeMixing_stationary (hπ1 : ∑ x, π x = 1) :
    Matrix.vecMul π (completeMixing π) = π := by
  funext u
  simp only [Matrix.vecMul, dotProduct, completeMixing, Matrix.of_apply, ← sum_mul, hπ1, one_mul]

/-- **Complete mixing with uniform weights is one pool of `dM` samples** (S4(b)). With `d`
prompts, `S(x, u) = 1/d` and `π` uniform, both bounds equal `1 − 1/(dM)`. So from round `1` on,
`E V̄_{t+1} = (1 − 1/(dM)) E V̄_t` exactly. -/
theorem completeMixing_pooled_step [Nonempty X] (hM : 0 < M)
    (B : BehaviorCharacterization (Fin n) r) {t : ℕ} (ht : 1 ≤ t) (hp : IsPromptState p) :
    promptExpect (completeMixing (uniformVector X)) M (t + 1)
        (fun q => profileMeanSqDeviance B (pooledProfile (uniformVector X) q)) p =
      (1 - 1 / (Fintype.card X * M)) * promptExpect (completeMixing (uniformVector X)) M t
        (fun q => profileMeanSqDeviance B (pooledProfile (uniformVector X) q)) p := by
  have hπ : IsProbabilityVector (uniformVector X) := uniformVector_isProbabilityVector
  have hS := completeMixing_rowStochastic hπ
  have hπS := completeMixing_stationary hπ.2
  have hd : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsq : ∑ x, uniformVector X x ^ 2 = 1 / Fintype.card X := by
    simp only [uniformVector, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have hupper := pooled_upper_bracket_of_doeblin hS hπS hπ.2 hM B zero_le_one
    (fun x u => by simp [completeMixing]) ht hp
  have hlower := pooled_lower_bracket hS hπS hπ hM B (πmax := 1 / Fintype.card X)
    (fun x => le_of_eq rfl) t hp
  rw [hsq, one_mul] at hupper
  have hrate : (1 : ℝ) - 1 / Fintype.card X / M = 1 - 1 / (Fintype.card X * M) := by
    rw [div_div]
  rw [hrate] at hupper hlower
  exact le_antisymm hupper hlower

/-! ### Sanity checks -/

/-- **Two prompts at opposite point masses**: prompt `0` always answers `0`, prompt `1` always
answers `1`. -/
def oppositeState : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

/-- The opposite state is a prompt state. -/
theorem oppositeState_isPromptState : IsPromptState oppositeState := by
  intro x
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases x <;> fin_cases i <;> norm_num [oppositeState]
  · fin_cases x <;> norm_num [oppositeState, Fin.sum_univ_two]

/-- Under uniform weights the opposite state pools to the fair coin. -/
theorem pooledProfile_oppositeState : pooledProfile fairPair oppositeState = fairPair := by
  funext i
  fin_cases i <;> norm_num [pooledProfile, oppositeState, fairPair, Fin.sum_univ_two]

/-- **Sanity check for the Doeblin bracket** (S4(b)). The lazy filter `[[3/4, 1/4], [1/4, 3/4]]`
with uniform weights is Doeblin with `ε = 1/2`. The opposite state has positive pooled diversity
`1/4` under the name axes. So `tendsto_pooled_zero_of_doeblin` applies to a non-degenerate case,
with the rate `1 − (1/2)(1/2)/M` strictly between `0` and `1`. -/
theorem lazyPair_doeblin_hypotheses :
    (∀ x u, 1 / 2 * fairPair u ≤ lazyPairFilter x u) ∧ IsProbabilityVector fairPair ∧
      lazyPairFilter ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      Matrix.vecMul fairPair lazyPairFilter = fairPair ∧
      0 < profileMeanSqDeviance (nameAxes 2) (pooledProfile fairPair oppositeState) := by
  refine ⟨fun x u => ?_, fairPair_isProbabilityVector, lazyPairFilter_rowStochastic,
    lazyPairFilter_stationary, ?_⟩
  · fin_cases x <;> fin_cases u <;> norm_num [fairPair, lazyPairFilter]
  · rw [pooledProfile_oppositeState, profileMeanSqDeviance_nameAxes
      fairPair_isProbabilityVector.2, retrain_fairPair.1]
    norm_num

/-- **The pooled diversity of the opposite state vanishes under the lazy filter**, for every
sample size `M ≥ 1`. -/
theorem tendsto_pooled_lazyPair (hM : 0 < M) :
    Tendsto (fun t => promptExpect lazyPairFilter M t
      (fun q => profileMeanSqDeviance (nameAxes 2) (pooledProfile fairPair q)) oppositeState)
      atTop (𝓝 0) :=
  tendsto_pooled_zero_of_doeblin lazyPairFilter_rowStochastic lazyPairFilter_stationary
    fairPair_isProbabilityVector hM (nameAxes 2) (by norm_num) lazyPair_doeblin_hypotheses.1
    oppositeState_isPromptState

end LeanInterp.SpectralHomogenization
