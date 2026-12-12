import LeanInterp.BooleanCircuits.ParityThree

/-!
# Edge masks of parity networks, and networks one neuron wider

Least width forces node identifiability (`CubeNet.nodeIdentifiable_of_isLeast`). Here we ask two
follow-up questions.

**Does least width also force edge identifiability?** No. An **edge mask** sets some input weights
to `0` and removes some output edges, keeping every bias, as in `Flip.lean`. Here `H(z)` is the
Heaviside step, `1` for `z > 0` and `0` otherwise. The Heaviside network `edgeNet` on three bits
has width `3`, which is the least width for parity of three bits
(`heaviside_parity_isLeast_three`). It is node identifiable. Yet several edge masks compute parity,
among them the full one and the one that cuts the edge from input `1` to neuron `2`
(`edgeNet_not_edgeIdentifiable`). All its weights are nonzero, and the cut changes what neuron `2`
computes (at the input `x₀ = 1, x₁ = 1, x₂ = 0`). The network is

`-3 H(x₀ + x₁ + x₂ - 3/2) + 3 H(-2x₀ + x₁ + 2x₂ - 1/4) + H(2x₀ - x₁ + x₂ - 5/4) - 1/2`.

For two bits and a monotone activation the answer is yes: every perfect XOR network of width two
has the full edge mask as its only perfect edge mask
(`OneLayerNet.edgePerfect_eq_full_of_width_two`).

**Is a perfect network one neuron above the least width still node identifiable?** Not always.
`stairPlusNet` adds to the staircase the neuron `H(x₀ + |x| - 3/2)` with output weight `1/4`. Both
the full mask and the staircase mask compute parity (`stairPlusNet_not_nodeIdentifiable`). The new
neuron reads every input with a nonzero weight, and all neurons are sign consistent, so among
sign-consistent Heaviside networks this is one neuron above the least width.

## Main declarations

* `CubeEdgeMask`, `CubeNet.EdgePerfect`, `CubeNet.EdgeIdentifiable`, and the bridge
  `OneLayerNet.edgePerfect_toCubeNet_iff`.
* `edgeNet`, `edgeNet_nodeIdentifiable`, `edgeNet_not_edgeIdentifiable`.
* `stairPlusNet`, `stairPlusNet_not_nodeIdentifiable`.
-/

namespace BooleanCircuits

/-! ## Edge masks on `n` bits -/

/-- An **edge mask** of a network with `n` inputs. It keeps the edge from input `j` to neuron `i`
when `keepIn i j` is `true`, and the edge from neuron `i` to the output when `i ∈ keepOut`. Biases
are always kept. -/
@[ext] structure CubeEdgeMask (n w : ℕ) where
  /-- `keepIn i j` says whether the edge from input `j` to hidden neuron `i` is kept. -/
  keepIn : Fin w → Fin n → Bool
  /-- The hidden neurons whose edge to the output is kept. -/
  keepOut : Finset (Fin w)

/-- The edge mask that keeps every edge. -/
def CubeEdgeMask.full (n w : ℕ) : CubeEdgeMask n w := ⟨fun _ _ ↦ true, Finset.univ⟩

namespace CubeNet

variable {n w : ℕ}

/-- The network with the input edges outside `keepIn` set to weight `0`. -/
def restrict (N : CubeNet n w) (keepIn : Fin w → Fin n → Bool) : CubeNet n w :=
  { N with inWeight := fun i j ↦ if keepIn i j then N.inWeight i j else 0 }

/-- An edge mask is **perfect** for `g` when the restricted network, with only the neurons whose
output edge is kept, computes `g`. -/
def EdgePerfect (σ : ℝ → ℝ) (N : CubeNet n w) (m : CubeEdgeMask n w) (g : CubeGate n) : Prop :=
  (N.restrict m.keepIn).Perfect σ m.keepOut g

/-- The network is **edge identifiable** for `g` when exactly one edge mask is perfect. A mask also
records input edges of neurons whose output edge is removed, and those edges change nothing. So a
perfect mask that removes an output edge always comes with other perfect masks. The two perfect
masks of `edgeNet` both keep every output edge, so that example does not use this effect. -/
def EdgeIdentifiable (σ : ℝ → ℝ) (N : CubeNet n w) (g : CubeGate n) : Prop :=
  ∃! m, N.EdgePerfect σ m g

/-- Keeping every input edge changes nothing. -/
@[simp] theorem restrict_true (N : CubeNet n w) : N.restrict (fun _ _ ↦ true) = N := by
  cases N
  simp [restrict]

/-- The full edge mask is perfect exactly when the full node mask is. -/
theorem edgePerfect_full_iff (σ : ℝ → ℝ) (N : CubeNet n w) (g : CubeGate n) :
    N.EdgePerfect σ (CubeEdgeMask.full n w) g ↔ N.Perfect σ Finset.univ g := by
  simp [EdgePerfect, CubeEdgeMask.full]

end CubeNet

/-- **Bridge for edge masks.** An edge mask of a two-input network is perfect exactly when the same
mask is perfect for the network read on two bits. -/
theorem OneLayerNet.edgePerfect_toCubeNet_iff {w : ℕ} (σ : ℝ → ℝ) (N : OneLayerNet w)
    (m : EdgeMask w) (g : Gate) :
    N.toCubeNet.EdgePerfect σ ⟨m.keepIn, m.keepOut⟩ g ↔ N.EdgePerfect σ m g := Iff.rfl

/-! ## Least width does not force edge identifiability -/

/-- Every input of three bits is one of the eight inputs `pt3 a b c`. -/
theorem cube3_forall_iff {P : CubeInput 3 → Prop} :
    (∀ x, P x) ↔ ∀ a b c : Bool, P (pt3 a b c) := by
  refine ⟨fun h a b c ↦ h _, fun h x ↦ ?_⟩
  have hx : x = pt3 (x 0) (x 1) (x 2) := by
    funext j
    fin_cases j <;> rfl
  rw [hx]
  exact h _ _ _

/-- The Heaviside network
`-3 H(x₀ + x₁ + x₂ - 3/2) + 3 H(-2x₀ + x₁ + 2x₂ - 1/4) + H(2x₀ - x₁ + x₂ - 5/4) - 1/2`. -/
noncomputable def edgeNet : CubeNet 3 3 where
  inWeight := ![![1, 1, 1], ![-2, 1, 2], ![2, -1, 1]]
  inBias := ![-3/2, -1/4, -5/4]
  outWeight := ![-3, 3, 1]
  outBias := -1/2

/-- The edge mask of `edgeNet` that cuts the edge from input `1` to neuron `2` and keeps every
other edge. -/
def edgeNetCut : CubeEdgeMask 3 3 :=
  ⟨fun i j ↦ !(i = 2 && j = 1), Finset.univ⟩

/-- `edgeNet` computes parity of three bits. Writing `xyz` for the input with `x₀ = x`, `x₁ = y`,
`x₂ = z`, the hidden bits and logits are:

| input | `000` | `001` | `010` | `100` | `011` | `101` | `110` | `111` |
|---|---|---|---|---|---|---|---|---|
| neuron `0` | 0 | 0 | 0 | 0 | 1 | 1 | 1 | 1 |
| neuron `1` | 0 | 1 | 1 | 0 | 1 | 0 | 0 | 1 |
| neuron `2` | 0 | 0 | 0 | 1 | 0 | 1 | 0 | 1 |
| logit | `-1/2` | `5/2` | `5/2` | `1/2` | `-1/2` | `-5/2` | `-7/2` | `1/2` |

With the edge from `x₁` to neuron `2` cut, neuron `2` becomes `1` at `110` too, and the logit there
becomes `-5/2`. -/
theorem edgeNet_perfect : edgeNet.Perfect heaviside Finset.univ (parityGate 3) := by
  unfold CubeNet.Perfect
  rw [cube3_forall_iff]
  intro a b c
  cases a <;> cases b <;> cases c <;>
    norm_num [CubeNet.logit, CubeNet.contribution, CubeNet.preact_pt3, Fin.sum_univ_three, edgeNet,
      heaviside, outputBit, parityGate, bitCount]

/-- With the edge from input `1` to neuron `2` cut, `edgeNet` still computes parity of three
bits. Neuron `2` then computes `H(2x₀ + x₂ - 5/4)`, which differs from `H(2x₀ - x₁ + x₂ - 5/4)` at
the input `110` (that is, `x₀ = 1, x₁ = 1, x₂ = 0`). -/
theorem edgeNet_cut_perfect : edgeNet.EdgePerfect heaviside edgeNetCut (parityGate 3) := by
  unfold CubeNet.EdgePerfect CubeNet.Perfect
  rw [cube3_forall_iff]
  intro a b c
  cases a <;> cases b <;> cases c <;>
    norm_num [CubeNet.logit, CubeNet.contribution, CubeNet.preact_pt3, Fin.sum_univ_three, edgeNet,
      edgeNetCut, CubeNet.restrict, heaviside, outputBit, parityGate, bitCount]

/-- **`edgeNet` is node identifiable.** Its width `3` is the least Heaviside width for parity of
three bits. -/
theorem edgeNet_nodeIdentifiable : edgeNet.NodeIdentifiable heaviside (parityGate 3) :=
  (edgeNet.nodeIdentifiable_of_isLeast heaviside heaviside_parity_isLeast_three edgeNet_perfect).1

/-- **Least width does not force edge identifiability.** `edgeNet` has the least width for parity
of three bits and is node identifiable, but at least two different edge masks compute parity: the
full mask and `edgeNetCut`. -/
theorem edgeNet_not_edgeIdentifiable : ¬ edgeNet.EdgeIdentifiable heaviside (parityGate 3) := by
  rintro ⟨m, -, huniq⟩
  have hfull := huniq _ ((edgeNet.edgePerfect_full_iff heaviside _).2 edgeNet_perfect)
  have hcut := huniq _ edgeNet_cut_perfect
  have hne : CubeEdgeMask.full 3 3 ≠ edgeNetCut := by
    intro h
    have := congrFun (congrFun (congrArg CubeEdgeMask.keepIn h) 2) 1
    simp [CubeEdgeMask.full, edgeNetCut] at this
  exact hne (hfull.trans hcut.symm)

/-! ## One neuron above the least width -/

/-- The staircase on `n` bits with one more neuron, `H(x₀ + |x| - 3/2)`, with output weight `1/4`
(for `n ≥ 1`; with no inputs the new neuron is the constant `H(-3/2) = 0`).
Neurons `0, …, n - 1` are those of `stairNet`; neuron `n` is the new one. -/
noncomputable def stairPlusNet (n : ℕ) : CubeNet n (n + 1) where
  inWeight k j := if (k : ℕ) < n then 1 else if (j : ℕ) = 0 then 2 else 1
  inBias k := if (k : ℕ) < n then -((k : ℝ) + 1/2) else -3/2
  outWeight k := if (k : ℕ) < n then (-1) ^ (k : ℕ) else 1/4
  outBias := -1/2

/-- The neurons `0, …, n - 1` of `stairPlusNet` contribute as in `stairNet`. -/
theorem stairPlusNet_contribution_castSucc {n : ℕ} (k : Fin n) (x : CubeInput n) :
    (stairPlusNet n).contribution heaviside k.castSucc x =
      (stairNet n).contribution heaviside k x := by
  simp [CubeNet.contribution, CubeNet.preact, stairPlusNet, stairNet]

/-- The staircase mask of `stairPlusNet`: every neuron except the new one. -/
def stairMask (n : ℕ) : Finset (Fin (n + 1)) := Finset.univ.map Fin.castSuccEmb

/-- On the staircase mask, `stairPlusNet` has the logits of `stairNet`. -/
theorem stairPlusNet_logit_stairMask {n : ℕ} (x : CubeInput n) :
    (stairPlusNet n).logit heaviside (stairMask n) x =
      (stairNet n).logit heaviside Finset.univ x := by
  simp only [CubeNet.logit, stairMask, Finset.sum_map, Fin.coe_castSuccEmb,
    stairPlusNet_contribution_castSucc]
  rfl

/-- The staircase mask of `stairPlusNet` computes parity. -/
theorem stairPlusNet_perfect_stairMask (n : ℕ) :
    (stairPlusNet n).Perfect heaviside (stairMask n) (parityGate n) := by
  intro x
  rw [stairPlusNet_logit_stairMask]
  exact stairNet_perfect n x

/-- The full mask of `stairPlusNet` computes parity. The staircase logit is `1/2` at odd `|x|` and
`-1/2` at even `|x|`. The new neuron adds between `0` and `1/4`, so no output bit changes. -/
theorem stairPlusNet_perfect (n : ℕ) :
    (stairPlusNet n).Perfect heaviside Finset.univ (parityGate n) := by
  intro x
  have hsplit : (stairPlusNet n).logit heaviside Finset.univ x =
      (stairNet n).logit heaviside Finset.univ x +
        (stairPlusNet n).contribution heaviside (Fin.last n) x := by
    simp only [CubeNet.logit, Fin.sum_univ_castSucc, stairPlusNet_contribution_castSucc]
    simp only [show (stairPlusNet n).outBias = (stairNet n).outBias from rfl]
    ring
  have hlast : 0 ≤ (stairPlusNet n).contribution heaviside (Fin.last n) x ∧
      (stairPlusNet n).contribution heaviside (Fin.last n) x ≤ 1/4 := by
    have hw : (stairPlusNet n).outWeight (Fin.last n) = 1/4 := by simp [stairPlusNet]
    rw [CubeNet.contribution, hw]
    rcases heaviside_eq_zero_or_one ((stairPlusNet n).preact (Fin.last n) x) with h | h <;>
      rw [h] <;> norm_num
  rw [hsplit, stairNet_logit]
  simp only [parityGate]
  by_cases hodd : bitCount x % 2 = 1
  · simp only [hodd, ↓reduceIte, decide_true, outputBit_eq_true_iff]
    linarith [hlast.1]
  · simp only [hodd, ↓reduceIte, decide_false, outputBit_eq_false_iff]
    linarith [hlast.2]

/-- **One neuron above the least width, node identifiability can fail.** `stairPlusNet` has two
perfect masks for parity: the full mask and the staircase mask. -/
theorem stairPlusNet_not_nodeIdentifiable (n : ℕ) :
    ¬ (stairPlusNet n).NodeIdentifiable heaviside (parityGate n) := by
  rintro ⟨M, -, huniq⟩
  have h1 := huniq _ (stairPlusNet_perfect n)
  have h2 := huniq _ (stairPlusNet_perfect_stairMask n)
  have hcard : (stairMask n).card = n := by simp [stairMask]
  have heq : (Finset.univ : Finset (Fin (n + 1))) = stairMask n := h1.trans h2.symm
  have := congrArg Finset.card heq
  simp [hcard] at this

/-- **Sanity check: the new neuron is a genuine reader.** Every neuron of `stairPlusNet` is sign
consistent, and the new neuron reads every input with a nonzero weight. -/
theorem stairPlusNet_nondegenerate (n : ℕ) :
    (∀ i, (stairPlusNet n).SignConsistent i) ∧
      ∀ j, (stairPlusNet n).inWeight (Fin.last n) j ≠ 0 := by
  refine ⟨fun i ↦ Or.inl fun j ↦ ?_, fun j ↦ ?_⟩
  · simp only [stairPlusNet]
    split_ifs <;> norm_num
  · simp only [stairPlusNet, Fin.val_last, lt_irrefl, ↓reduceIte]
    split_ifs <;> norm_num

/-- **Sanity check for three bits.** On three bits, `stairPlusNet` is
`H(t - 1/2) - H(t - 3/2) + H(t - 5/2) + (1/4) H(2x₀ + x₁ + x₂ - 3/2) - 1/2`, and it is not node
identifiable. -/
theorem stairPlusNet_three : ¬ (stairPlusNet 3).NodeIdentifiable heaviside (parityGate 3) :=
  stairPlusNet_not_nodeIdentifiable 3

end BooleanCircuits
