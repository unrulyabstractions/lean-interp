import LeanInterp.BooleanCircuits.ParityBasic

/-!
# Networks that compute parity, and how narrow they can be

We give explicit networks that compute parity of `n` bits. All of them are **symmetric**: every
hidden neuron reads only the bit count `t = |x|`. So each logit is a function of `t ∈ {0, …, n}`,
and the network computes parity when this function is positive at odd `t` and at most `0` at
even `t`.

| activation | network | width | file name |
|---|---|---|---|
| floor `z ↦ ⌊z⌋` | `⌊t/2 + 1/2⌋ - ⌊t/2 + 1/4⌋ - 1/2` | `2` | `floorNet` |
| Heaviside | `∑ₖ (-1)ᵏ H(t - k - 1/2) - 1/2` | `n` | `stairNet` |
| ReLU | `relu(t) + ∑ₖ₌₁ 2 (-1)ᵏ relu(t - k) - 1/2` | `n` | `reluStairNet` |
| ReLU, `n ≥ 4` | three special neurons, `(-1)ᵏ relu(t - k)` at `k ≥ 4` | `n - 1` | `reluShortNet` |

The first row settles the question for a general monotone activation. Two neurons are necessary
(`CubeNet.two_le_card_of_perfect`), and with the floor function two neurons suffice for every `n`
(`isLeast_cubeWidths_floorAct`). So the hoped-for lower bound "`n` neurons for `n` bits" is false
for monotone activations in general. It is also false for the ReLU: `reluShortNet` computes parity
of `n ≥ 4` bits with `n - 1` neurons. For `n = 4` its logits at `t = 0, …, 4` are
`-1/4, 3/4, -1/4, 1/4, -1/4`.

## Main declarations

* `floorAct`, `floorNet`, `floorNet_perfect`, `isLeast_cubeWidths_floorAct`.
* `stairNet`, `stairNet_perfect`.
* `reluStairNet`, `reluStairNet_perfect`.
* `reluShortNet`, `reluShortNet_perfect`.
-/

namespace BooleanCircuits

open Identifiability (relu)

/-! ## Reading the logit of a symmetric network -/

/-- `-1/2 + [p]` gives the output bit `p`. -/
theorem outputBit_neg_half_add (p : Prop) [Decidable p] :
    outputBit (-1/2 + if p then 1 else 0) = decide p := by
  by_cases hp : p <;> simp [hp] <;> norm_num

/-- The alternating sum `1 - 1 + 1 - ⋯` with `t` terms is `1` for odd `t` and `0` for even `t`. -/
theorem sum_range_neg_one_pow (t : ℕ) :
    ∑ k ∈ Finset.range t, (-1 : ℝ) ^ k = if t % 2 = 1 then 1 else 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd t with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [Even.neg_one_pow ⟨r, rfl⟩]
      split_ifs <;> first | omega | norm_num
    · rw [Odd.neg_one_pow ⟨r, rfl⟩]
      split_ifs <;> first | omega | norm_num

/-- A sum over `Fin n` of terms that vanish from index `t` on is a sum over `range t`. -/
theorem sum_fin_ite_lt {n t : ℕ} (ht : t ≤ n) (f : ℕ → ℝ) :
    ∑ k : Fin n, (if (k : ℕ) < t then f k else 0) = ∑ k ∈ Finset.range t, f k := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < t then f k else 0), ← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-! ## The floor function: two neurons for every `n` -/

/-- The **floor activation** `z ↦ ⌊z⌋`, read as a real number. It is monotone. -/
noncomputable def floorAct (z : ℝ) : ℝ := ⌊z⌋

/-- The floor activation is monotone. -/
theorem floorAct_monotone : Monotone floorAct := fun _ _ h ↦ Int.cast_le.2 (Int.floor_mono h)

/-- The symmetric network `⌊t/2 + 1/2⌋ - ⌊t/2 + 1/4⌋ - 1/2` on `n` bits, where `t = |x|`. -/
noncomputable def floorNet (n : ℕ) : CubeNet n 2 where
  inWeight _ _ := 1/2
  inBias := ![1/2, 1/4]
  outWeight := ![1, -1]
  outBias := -1/2

/-- `⌊t/2 + 1/2⌋ - ⌊t/2 + 1/4⌋` is `1` for odd `t` and `0` for even `t`. -/
theorem floor_sub_floor (t : ℕ) :
    floorAct (1/2 + 1/2 * t) - floorAct (1/4 + 1/2 * t) = if t % 2 = 1 then 1 else 0 := by
  have hfl : ∀ (q : ℕ) (f : ℝ), 0 ≤ f → f < 1 → floorAct (q + f) = q := by
    intro q f h0 h1
    rw [floorAct, Int.floor_natCast_add, Int.floor_eq_zero_iff.2 ⟨h0, h1⟩]
    simp
  obtain ⟨q, rfl | rfl⟩ : ∃ q, t = 2 * q ∨ t = 2 * q + 1 := ⟨t / 2, by omega⟩
  · have e1 : (1/2 + 1/2 * ((2 * q : ℕ) : ℝ)) = (q : ℝ) + 1/2 := by push_cast; ring
    have e2 : (1/4 + 1/2 * ((2 * q : ℕ) : ℝ)) = (q : ℝ) + 1/4 := by push_cast; ring
    rw [e1, e2, hfl q _ (by norm_num) (by norm_num), hfl q _ (by norm_num) (by norm_num),
      sub_self]
    split_ifs <;> first | omega | rfl
  · have e1 : (1/2 + 1/2 * ((2 * q + 1 : ℕ) : ℝ)) = ((q + 1 : ℕ) : ℝ) + 0 := by push_cast; ring
    have e2 : (1/4 + 1/2 * ((2 * q + 1 : ℕ) : ℝ)) = (q : ℝ) + 3/4 := by push_cast; ring
    rw [e1, e2, hfl _ _ le_rfl one_pos, hfl q _ (by norm_num) (by norm_num)]
    split_ifs <;> first | omega | (push_cast; ring)

/-- **Two floor neurons compute parity of `n` bits**, for every `n`. -/
theorem floorNet_perfect (n : ℕ) :
    (floorNet n).Perfect floorAct Finset.univ (parityGate n) := by
  intro x
  have hpre : ∀ i, (floorNet n).preact i x = (floorNet n).inBias i + 1/2 * bitCount x :=
    fun i ↦ (floorNet n).preact_of_forall_eq (fun _ ↦ rfl) x
  have hlog : (floorNet n).logit floorAct Finset.univ x =
      -1/2 + (floorAct (1/2 + 1/2 * bitCount x) - floorAct (1/4 + 1/2 * bitCount x)) := by
    simp only [CubeNet.logit, CubeNet.contribution, Fin.sum_univ_two, hpre]
    simp [floorNet]
    ring
  rw [hlog, floor_sub_floor, outputBit_neg_half_add]
  rfl

/-- **For a general monotone activation two neurons are necessary**, for parity of `n ≥ 2`
bits. -/
theorem two_mem_lowerBounds_cubeWidths {σ : ℝ → ℝ} (hσ : Monotone σ) {n : ℕ} (hn : 2 ≤ n) :
    2 ∈ lowerBounds (cubeWidths σ (parityGate n)) := by
  rintro w ⟨N, hN⟩
  simpa using N.two_le_card_of_perfect hσ hn hN

/-- **The least width with the floor activation is `2`**, for parity of every `n ≥ 2` bits. So no
lower bound that grows with `n` holds for all monotone activations. -/
theorem isLeast_cubeWidths_floorAct {n : ℕ} (hn : 2 ≤ n) :
    IsLeast (cubeWidths floorAct (parityGate n)) 2 :=
  ⟨⟨_, floorNet_perfect n⟩, two_mem_lowerBounds_cubeWidths floorAct_monotone hn⟩

/-- **Width two forces node identifiability.** For a monotone activation and `n ≥ 2`, every
perfect parity network of width two has the full mask as its only perfect mask. -/
theorem CubeNet.nodeIdentifiable_of_width_two {σ : ℝ → ℝ} (hσ : Monotone σ) {n : ℕ} (hn : 2 ≤ n)
    (N : CubeNet n 2) (h : N.Perfect σ Finset.univ (parityGate n)) :
    N.NodeIdentifiable σ (parityGate n) ∧ N.UniqueMinimalPerfect σ (parityGate n) :=
  N.nodeIdentifiable_of_le_card σ (fun _ hM ↦ N.two_le_card_of_perfect hσ hn hM) h

/-- **Sanity check: the hypotheses hold.** `floorNet` on three bits is a perfect width-two network
with a monotone activation, so it is node identifiable. -/
theorem floorNet_three_nodeIdentifiable :
    (floorNet 3).NodeIdentifiable floorAct (parityGate 3) :=
  ((floorNet 3).nodeIdentifiable_of_width_two floorAct_monotone (by norm_num)
    (floorNet_perfect 3)).1

/-! ## Two bits: recovering the XOR results -/

/-- On two bits, the widths of perfect networks agree with those of `MinimalWidth.lean`. -/
theorem cubeWidths_two (σ : ℝ → ℝ) (g : Gate) : cubeWidths σ g = perfectWidths σ g := by
  ext w
  exact ⟨fun ⟨N, h⟩ ↦ ⟨N.toOneLayerNet, h⟩, fun ⟨N, h⟩ ↦ ⟨N.toCubeNet, h⟩⟩

/-- **Sanity check for two bits.** The least width for parity of two bits is `2 = w*(XOR)`, with
the ReLU and with the Heaviside step, as in `isLeast_perfectWidths_relu` and
`isLeast_perfectWidths_heaviside`. -/
theorem parityGate_two_isLeast :
    IsLeast (cubeWidths relu (parityGate 2)) 2 ∧
      IsLeast (cubeWidths heaviside (parityGate 2)) 2 := by
  rw [parityGate_two, cubeWidths_two, cubeWidths_two, ← widthBound_xor]
  exact ⟨isLeast_perfectWidths_relu xorGate, isLeast_perfectWidths_heaviside xorGate⟩

/-- **Sanity check for two bits.** `CubeNet.nodeIdentifiable_of_width_two` recovers
`OneLayerNet.nodeIdentifiable_of_xorLike_width_two` for XOR. -/
theorem OneLayerNet.nodeIdentifiable_xor_of_width_two {σ : ℝ → ℝ} (hσ : Monotone σ)
    (N : OneLayerNet 2) (h : N.Perfect σ Finset.univ xorGate) : N.NodeIdentifiable σ xorGate := by
  have hp : N.toCubeNet.Perfect σ Finset.univ (parityGate 2) := by rw [parityGate_two]; exact h
  have hid := (N.toCubeNet.nodeIdentifiable_of_width_two hσ le_rfl hp).1
  rwa [parityGate_two] at hid

/-- **Sanity check: the hypotheses hold.** `xorReluNet` is a perfect XOR network of width two with
the monotone ReLU, so `OneLayerNet.nodeIdentifiable_xor_of_width_two` applies to it. -/
theorem xorReluNet_nodeIdentifiable_of_parity : xorReluNet.NodeIdentifiable relu xorGate :=
  OneLayerNet.nodeIdentifiable_xor_of_width_two relu_monotone xorReluNet xorReluNet_perfect

/-! ## The Heaviside staircase: `n` neurons -/

/-- The **staircase** `∑ₖ (-1)ᵏ H(t - k - 1/2) - 1/2` for `k = 0, …, n - 1`, where `t = |x|`. The
Heaviside neuron `k` is on exactly when more than `k` bits are on. -/
noncomputable def stairNet (n : ℕ) : CubeNet n n where
  inWeight _ _ := 1
  inBias k := -((k : ℝ) + 1/2)
  outWeight k := (-1) ^ (k : ℕ)
  outBias := -1/2

/-- On bit counts, `H(t - k - 1/2)` is `1` exactly when `k < t`. -/
theorem heaviside_nat (k t : ℕ) :
    heaviside (-((k : ℝ) + 1/2) + 1 * t) = if k < t then 1 else 0 := by
  have hiff : 0 < -((k : ℝ) + 1/2) + 1 * t ↔ k < t := by
    constructor
    · intro h
      have : (k : ℝ) < t := by linarith
      exact_mod_cast this
    · intro h
      have : (k : ℝ) + 1 ≤ t := by exact_mod_cast h
      linarith
  simp only [heaviside, hiff]

/-- The staircase logit is `-1/2 + [t odd]` on every input. -/
theorem stairNet_logit {n : ℕ} (x : CubeInput n) :
    (stairNet n).logit heaviside Finset.univ x = -1/2 + if bitCount x % 2 = 1 then 1 else 0 := by
  have ht : bitCount x ≤ n := bitCount_le x
  have hpre : ∀ k, (stairNet n).preact k x = -((k : ℝ) + 1/2) + 1 * bitCount x :=
    fun k ↦ (stairNet n).preact_of_forall_eq (fun _ ↦ rfl) x
  simp only [CubeNet.logit, CubeNet.contribution, hpre, heaviside_nat, mul_ite, mul_one,
    mul_zero]
  rw [show (stairNet n).outBias = -1/2 from rfl, ← sum_range_neg_one_pow]
  congr 1
  exact sum_fin_ite_lt ht (fun k ↦ (-1 : ℝ) ^ k)

/-- **The staircase computes parity of `n` bits with `n` Heaviside neurons.** -/
theorem stairNet_perfect (n : ℕ) :
    (stairNet n).Perfect heaviside Finset.univ (parityGate n) := by
  intro x
  rw [stairNet_logit, outputBit_neg_half_add]
  rfl

/-! ## ReLU networks: `n` neurons, and `n - 1` from four bits on -/

/-- On naturals, `relu(t + 1 - k) = relu(t - k) + [k ≤ t]`. -/
theorem relu_succ_sub (t k : ℕ) :
    relu ((t + 1 : ℕ) - (k : ℝ)) = relu ((t : ℝ) - k) + if k ≤ t then 1 else 0 := by
  unfold relu
  split_ifs with h
  · have h' : (k : ℝ) ≤ t := by exact_mod_cast h
    push_cast
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · have h' : (t : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : t + 1 ≤ k)
    push_cast
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

/-- **A ReLU sum is a sum of slopes.** On a bit count `t ≤ n`, `∑_{k < n} uₖ relu(t - k)` is the
sum over `m < t` of the slope `∑_{k ≤ m} uₖ`. -/
theorem sum_relu_eq_sum_slopes (u : ℕ → ℝ) {n t : ℕ} (ht : t ≤ n) :
    ∑ k ∈ Finset.range n, u k * relu ((t : ℝ) - k) =
      ∑ m ∈ Finset.range t, ∑ k ∈ Finset.range (m + 1), u k := by
  induction t with
  | zero =>
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [relu]
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    simp only [relu_succ_sub, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
    congr 1
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega

/-- The ReLU staircase `relu(t) + ∑_{k = 1}^{n-1} 2 (-1)ᵏ relu(t - k) - 1/2`. Its slope on
`[m, m + 1]` is `(-1)ᵐ`. -/
noncomputable def reluStairNet (n : ℕ) : CubeNet n n where
  inWeight _ _ := 1
  inBias k := -(k : ℝ)
  outWeight k := if (k : ℕ) = 0 then 1 else 2 * (-1) ^ (k : ℕ)
  outBias := -1/2

/-- The output weights of `reluStairNet` as a sequence. -/
noncomputable def reluStairWeight (k : ℕ) : ℝ := if k = 0 then 1 else 2 * (-1) ^ k

/-- The slopes of `reluStairNet` alternate: `∑_{k ≤ m} uₖ = (-1)ᵐ`. -/
theorem sum_reluStairWeight (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), reluStairWeight k = (-1) ^ m := by
  induction m with
  | zero => simp [reluStairWeight]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, reluStairWeight, pow_succ]
    split_ifs <;> first | contradiction | omega | ring

/-- The logit of a symmetric ReLU network with unit input weights and biases `-k`. -/
theorem logit_relu_of_symmetric {n : ℕ} (N : CubeNet n n) (hw : ∀ k j, N.inWeight k j = 1)
    (hb : ∀ k, N.inBias k = -(k : ℝ)) (x : CubeInput n) :
    N.logit relu Finset.univ x =
      N.outBias + ∑ k ∈ Finset.range n, (fun k ↦ if h : k < n then N.outWeight ⟨k, h⟩ else 0) k *
        relu ((bitCount x : ℝ) - k) := by
  simp only [CubeNet.logit, CubeNet.contribution, N.preact_of_forall_eq (hw _), hb]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Fin.is_lt, dite_true, Fin.eta]
  ring_nf

/-- **The ReLU staircase computes parity of `n` bits with `n` neurons.** -/
theorem reluStairNet_perfect (n : ℕ) :
    (reluStairNet n).Perfect relu Finset.univ (parityGate n) := by
  intro x
  have ht : bitCount x ≤ n := bitCount_le x
  rw [logit_relu_of_symmetric _ (fun _ _ ↦ rfl) (fun _ ↦ rfl)]
  have hu : ∀ k ∈ Finset.range n,
      (fun k ↦ if h : k < n then (reluStairNet n).outWeight ⟨k, h⟩ else 0) k *
        relu ((bitCount x : ℝ) - k) = reluStairWeight k * relu ((bitCount x : ℝ) - k) := by
    intro k hk
    simp [Finset.mem_range.1 hk, reluStairNet, reluStairWeight]
  rw [Finset.sum_congr rfl hu, sum_relu_eq_sum_slopes _ ht]
  simp only [sum_reluStairWeight, sum_range_neg_one_pow]
  rw [show (reluStairNet n).outBias = -1/2 from rfl, outputBit_neg_half_add]
  rfl

/-! ## ReLU: `n - 1` neurons from four bits on -/

/-- The slope changes `δ` of `reluShortNet`: `1` at `0` (the initial slope), then `-2, 3/2, -1`
at the kinks `1, 2, 3`, then `(-1)ᵏ` at every kink `k ≥ 4`. -/
noncomputable def shortDelta (k : ℕ) : ℝ :=
  if k = 0 then 1 else if k = 1 then -2 else if k = 2 then 3/2 else if k = 3 then -1 else (-1) ^ k

/-- The slopes of `reluShortNet`: `1, -1`, then `(-1)ᵐ/2` from `m = 2` on. -/
theorem sum_shortDelta (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), shortDelta k =
      if m = 0 then 1 else if m = 1 then -1 else (-1) ^ m / 2 := by
  induction m with
  | zero => simp [shortDelta]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases m with _ | _ | _ | m
    · norm_num [shortDelta]
    · norm_num [shortDelta]
    · norm_num [shortDelta]
    · simp only [shortDelta, pow_succ]
      split_ifs <;> first | contradiction | omega | ring

/-- The values of `reluShortNet` above `-1/4`: `1` at `t = 1`, `1/2` at other odd `t`, `0` at even
`t`. -/
theorem sum_sum_shortDelta (t : ℕ) :
    ∑ m ∈ Finset.range t, ∑ k ∈ Finset.range (m + 1), shortDelta k =
      if t % 2 = 1 then (if t = 1 then 1 else 1/2) else 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, sum_shortDelta]
    rcases t with _ | _ | t
    · norm_num
    · norm_num
    · rcases Nat.even_or_odd t with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [Even.neg_one_pow ⟨r + 1, by ring⟩]
        split_ifs <;> first | contradiction | omega | norm_num
      · rw [Odd.neg_one_pow ⟨r + 1, by ring⟩]
        split_ifs <;> first | contradiction | omega | norm_num

/-- **A ReLU network of width `n - 1` for parity of `n = m + 4` bits.** Neuron `k` has its kink at
`t = k + 1`. Neuron `2` is `-relu(3 - t)`: it supplies the initial slope `1` and the kink at `3`.
Every other neuron is `δ_{k+1} relu(t - k - 1)`, and the output bias is `11/4`. -/
noncomputable def reluShortNet (m : ℕ) : CubeNet (m + 4) (m + 3) where
  inWeight k _ := if (k : ℕ) = 2 then -1 else 1
  inBias k := if (k : ℕ) = 2 then 3 else -((k : ℝ) + 1)
  outWeight k := if (k : ℕ) = 2 then -1 else shortDelta (k + 1)
  outBias := 11/4

/-- `relu(3 - t) = relu(t - 3) + (3 - t)`. -/
theorem relu_three_sub (z : ℝ) : relu (3 + -1 * z) = relu (z - 3) + (3 - z) := by
  unfold relu
  rcases le_total z 3 with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

/-- Each contribution of `reluShortNet` is `δ_{k+1} relu(t - k - 1)`, plus the linear term
`t - 3` for neuron `2`. -/
theorem reluShortNet_contribution (m : ℕ) (k : Fin (m + 3)) (x : CubeInput (m + 4)) :
    (reluShortNet m).contribution relu k x =
      shortDelta ((k : ℕ) + 1) * relu ((bitCount x : ℝ) - ((k : ℕ) + 1 : ℕ)) +
        if k = ⟨2, by omega⟩ then (bitCount x : ℝ) - 3 else 0 := by
  by_cases hk : (k : ℕ) = 2
  · have hk' : k = ⟨2, by omega⟩ := Fin.ext hk
    have hpre : (reluShortNet m).preact k x = 3 + -1 * bitCount x := by
      rw [(reluShortNet m).preact_of_forall_eq (a := -1) (fun _ ↦ by simp [reluShortNet, hk])]
      simp [reluShortNet, hk]
    have hu : (reluShortNet m).outWeight k = -1 := by simp [reluShortNet, hk]
    rw [CubeNet.contribution, hpre, hu, relu_three_sub, hk]
    simp only [hk', ↓reduceIte]
    norm_num [shortDelta]
    ring
  · have hk' : k ≠ ⟨2, by omega⟩ := fun h ↦ hk (by rw [h])
    have hpre : (reluShortNet m).preact k x = -((k : ℝ) + 1) + 1 * bitCount x := by
      rw [(reluShortNet m).preact_of_forall_eq (a := 1) (fun _ ↦ by simp [reluShortNet, hk])]
      simp [reluShortNet, hk]
    have hu : (reluShortNet m).outWeight k = shortDelta (k + 1) := by simp [reluShortNet, hk]
    rw [CubeNet.contribution, hpre, hu]
    simp only [hk', ↓reduceIte, add_zero]
    push_cast
    ring_nf

/-- The logit of `reluShortNet` is `-1/4 + ∑_{k < n} δₖ relu(t - k)`. -/
theorem reluShortNet_logit (m : ℕ) (x : CubeInput (m + 4)) :
    (reluShortNet m).logit relu Finset.univ x =
      -1/4 + ∑ k ∈ Finset.range (m + 4), shortDelta k * relu ((bitCount x : ℝ) - k) := by
  simp only [CubeNet.logit, reluShortNet_contribution, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ shortDelta (k + 1) *
    relu ((bitCount x : ℝ) - ((k + 1 : ℕ) : ℝ))), Finset.sum_range_succ' _ (m + 3)]
  have h0 : relu ((bitCount x : ℝ) - ((0 : ℕ) : ℝ)) = bitCount x := by
    simp [relu]
  simp only [h0, shortDelta, ite_true, show (reluShortNet m).outBias = 11/4 from rfl]
  ring

/-- **`n - 1` ReLU neurons compute parity of `n ≥ 4` bits.** So the bound "`n` neurons for `n`
bits" fails for the ReLU. -/
theorem reluShortNet_perfect (m : ℕ) :
    (reluShortNet m).Perfect relu Finset.univ (parityGate (m + 4)) := by
  intro x
  have ht : bitCount x ≤ m + 4 := bitCount_le x
  rw [reluShortNet_logit, sum_relu_eq_sum_slopes _ ht, sum_sum_shortDelta]
  simp only [parityGate]
  by_cases hodd : bitCount x % 2 = 1
  · simp only [hodd, ite_true, decide_true, outputBit_eq_true_iff]
    split_ifs <;> norm_num
  · simp only [hodd, ite_false, decide_false, outputBit_eq_false_iff]
    norm_num

/-- **Sanity check for four bits.** `reluShortNet 0` has three neurons and computes parity of four
bits. -/
theorem reluShortNet_four : (reluShortNet 0).Perfect relu Finset.univ (parityGate 4) :=
  reluShortNet_perfect 0

end BooleanCircuits
