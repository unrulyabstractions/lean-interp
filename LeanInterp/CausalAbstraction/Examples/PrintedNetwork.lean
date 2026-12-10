import LeanInterp.CausalAbstraction.Examples.HierarchicalEquality

/-!
# The printed network of Figure 2 (Geiger et al., Section 2.6)

Section 2.6 describes a hand-crafted ReLU network `L` for the hierarchical equality task. It has
eight input neurons `N₁, …, N₈`, two hidden layers of eight neurons each, and two output neurons
`O_True, O_False`. The mechanisms are

  `H_(1,j) = ReLU((n W₁)_j)`, `H_(2,j) = ReLU((h₁ W₂)_j)`, `O_True = ReLU((h₂ W₃)_1)`,
  `O_False = ReLU((h₂ W₃)_2)`,

and the network answers `true` when `O_True > O_False`. Figure 2 prints the weights and a closed
form for the first output logit:

  `W₃ ReLU(W₂ ReLU(W₁ [a, b, c, d])) = [||a − b| − |c − d|| − (1 − ε)|a − b| − (1 − ε)|c − d|, 0]`.

Here `a, b, c, d ∈ ℝ²` are the four input shapes. We read the matrices from the rendered page of
the paper. Every entry is `0`, `1` or `1 − ε`, so no weight is negative when `ε ≤ 1`.

We formalize the network exactly as printed and show that it does not compute the printed closed
form.
* **The monotonicity argument.** With nonnegative weights, each layer `x ↦ ReLU(x W)` is monotone,
  so the output is a monotone function of the inputs (`firstLogit_monotone`). The closed form is
  not monotone for any `ε` (`printedClosedForm_not_monotone`). So for `ε ≤ 1` the network cannot
  compute it (`firstLogit_ne_closedForm_of_le_one`).
* **The exact output.** The printed network computes `(3 − ε) · S`, where `S` adds the ReLUs of
  the sums `a + b` and `c + d` coordinate by coordinate (`firstLogit_eq`). It never subtracts two
  inputs. From this formula the closed form fails for every `ε`, both for the first logit
  (`firstLogit_ne_closedForm`) and for the output neuron `O_True` (`outputTrue_ne_closedForm`).
* **A wrong label.** With the printed shape vectors, the network answers `true` on the input
  `(⬠, ⬠, △, □)` for every `ε < 3`. The correct label, and the output of the algorithm `H`, is
  `false` (`printedNetwork_mislabels`).

We read `|v|` for `v ∈ ℝ²` as the norm of `Fin 2 → ℝ` in Mathlib (the sup norm), as
`printedClosedForm` does. The arguments use only that the norm of a nonzero vector is positive,
so they work for every norm.

The paper writes `O_True = ReLU((h₃ W₃)_1)`; there is no third hidden layer, so we read `h₂`. It
also writes `W₁ [a, b, c, d]`, a matrix times a column, while the mechanisms multiply a row by the
matrix. `W₁` is symmetric, and `W₃` has eight rows and two columns, so only the row convention of
the mechanisms makes sense for the whole network. We use it.
-/

namespace CausalAbstraction.Examples.PrintedNetwork

open HierarchicalEquality (printedClosedForm)

/-! ## The weights of Figure 2 -/

/-- The rectified linear unit. -/
noncomputable def relu (t : ℝ) : ℝ := max t 0

/-- The weights `W₁` of the first layer, as printed. -/
def W1 : Matrix (Fin 8) (Fin 8) ℝ :=
  !![1, 0, 1, 0, 0, 0, 0, 0;
     0, 1, 0, 1, 0, 0, 0, 0;
     1, 0, 1, 0, 0, 0, 0, 0;
     0, 1, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 1, 0;
     0, 0, 0, 0, 0, 1, 0, 1;
     0, 0, 0, 0, 1, 0, 1, 0;
     0, 0, 0, 0, 0, 1, 0, 1]

/-- The weights `W₂` of the second layer, as printed. -/
def W2 : Matrix (Fin 8) (Fin 8) ℝ :=
  !![1, 1, 0, 1, 0, 0, 0, 0;
     1, 1, 0, 1, 0, 0, 0, 0;
     1, 1, 0, 1, 0, 0, 0, 0;
     1, 1, 0, 1, 0, 0, 0, 0;
     1, 1, 1, 0, 0, 0, 0, 0;
     1, 1, 1, 0, 0, 0, 0, 0;
     1, 1, 1, 0, 0, 0, 0, 0;
     1, 1, 1, 0, 0, 0, 0, 0]

/-- The output weights `W₃`, as printed. They depend on the parameter `ε`. -/
def W3 (ε : ℝ) : Matrix (Fin 8) (Fin 2) ℝ :=
  !![1, 0; 1, 0; 1 - ε, 0; 1 - ε, 0; 0, 0; 0, 0; 0, 0; 0, 0]

/-- No entry of `W₁` is negative. -/
theorem W1_nonneg (i j : Fin 8) : 0 ≤ W1 i j := by
  fin_cases i <;> fin_cases j <;> simp [W1]

/-- No entry of `W₂` is negative. -/
theorem W2_nonneg (i j : Fin 8) : 0 ≤ W2 i j := by
  fin_cases i <;> fin_cases j <;> simp [W2]

/-- No entry of `W₃` is negative when `ε ≤ 1`. -/
theorem W3_nonneg {ε : ℝ} (hε : ε ≤ 1) (i : Fin 8) (j : Fin 2) : 0 ≤ W3 ε i j := by
  fin_cases i <;> fin_cases j <;> simp [W3] <;> linarith

/-! ## The forward pass -/

/-- A row vector times a matrix, `(x W)_j = Σᵢ xᵢ Wᵢⱼ`. -/
def rowMul {m k : ℕ} (x : Fin m → ℝ) (W : Matrix (Fin m) (Fin k) ℝ) : Fin k → ℝ :=
  fun j ↦ ∑ i, x i * W i j

/-- One ReLU layer in the row convention of the paper: `x ↦ ReLU(x W)`. -/
noncomputable def layer {m k : ℕ} (W : Matrix (Fin m) (Fin k) ℝ) (x : Fin m → ℝ) : Fin k → ℝ :=
  fun j ↦ relu (rowMul x W j)

/-- The first hidden layer `h₁ = ReLU(n W₁)`. -/
noncomputable def hidden1 (n : Fin 8 → ℝ) : Fin 8 → ℝ := layer W1 n

/-- The second hidden layer `h₂ = ReLU(h₁ W₂)`. -/
noncomputable def hidden2 (n : Fin 8 → ℝ) : Fin 8 → ℝ := layer W2 (hidden1 n)

/-- The output logits `h₂ W₃` before the last ReLU. The left side of the printed closed form. -/
noncomputable def logits (ε : ℝ) (n : Fin 8 → ℝ) : Fin 2 → ℝ := rowMul (hidden2 n) (W3 ε)

/-- The first output logit. -/
noncomputable def firstLogit (ε : ℝ) (n : Fin 8 → ℝ) : ℝ := logits ε n 0

/-- The output neurons `O_True = ReLU((h₂ W₃)_1)` and `O_False = ReLU((h₂ W₃)_2)`. -/
noncomputable def outputs (ε : ℝ) (n : Fin 8 → ℝ) : Fin 2 → ℝ := layer (W3 ε) (hidden2 n)

/-- The network answers `true` when `O_True > O_False`. -/
noncomputable def answer (ε : ℝ) (n : Fin 8 → ℝ) : Bool :=
  open Classical in decide (outputs ε n 1 < outputs ε n 0)

/-- The input vector `[a, b, c, d]`: each shape takes two neurons. -/
def inputVec (a b c d : Fin 2 → ℝ) : Fin 8 → ℝ := ![a 0, a 1, b 0, b 1, c 0, c 1, d 0, d 1]

/-! ## The monotonicity argument -/

/-- The ReLU is monotone. -/
theorem relu_mono : Monotone relu := fun _ _ h ↦ max_le_max h le_rfl

/-- Multiplying a row by a matrix with nonnegative entries is monotone. -/
theorem rowMul_mono {m k : ℕ} {W : Matrix (Fin m) (Fin k) ℝ} (hW : ∀ i j, 0 ≤ W i j) :
    Monotone fun x : Fin m → ℝ ↦ rowMul x W := by
  intro x y hxy j
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hxy i) (hW i j)

/-- A ReLU layer with nonnegative weights is monotone. -/
theorem layer_mono {m k : ℕ} {W : Matrix (Fin m) (Fin k) ℝ} (hW : ∀ i j, 0 ≤ W i j) :
    Monotone (layer W) :=
  fun _ _ hxy j ↦ relu_mono (rowMul_mono hW hxy j)

/-- **The printed network is monotone.** When `ε ≤ 1` every weight is nonnegative, so the first
logit grows (weakly) when any input neuron grows. -/
theorem firstLogit_monotone {ε : ℝ} (hε : ε ≤ 1) : Monotone (firstLogit ε) := fun _ _ hxy ↦
  rowMul_mono (W3_nonneg hε) (layer_mono W2_nonneg (layer_mono W1_nonneg hxy)) 0

/-- The output neuron `O_True` is monotone too when `ε ≤ 1`. -/
theorem outputTrue_monotone {ε : ℝ} (hε : ε ≤ 1) : Monotone fun n ↦ outputs ε n 0 :=
  fun _ _ hxy ↦ relu_mono (firstLogit_monotone hε hxy)

/-- The input vector grows when its four shapes grow. -/
theorem inputVec_mono {a b c d a' b' c' d' : Fin 2 → ℝ} (ha : a ≤ a') (hb : b ≤ b')
    (hc : c ≤ c') (hd : d ≤ d') : inputVec a b c d ≤ inputVec a' b' c' d' := by
  intro i
  fin_cases i <;> simp [inputVec, ha 0, ha 1, hb 0, hb 1, hc 0, hc 1, hd 0, hd 1]

/-- The test vector `t = (1, 1)`. -/
def one2 : Fin 2 → ℝ := fun _ ↦ 1

/-- The test vector has positive norm. -/
theorem norm_one2_pos : 0 < ‖one2‖ :=
  norm_pos_iff.2 fun h ↦ one_ne_zero (congrFun h 0)

/-- The test vector is nonnegative. -/
theorem zero_le_one2 : (0 : Fin 2 → ℝ) ≤ one2 := fun _ ↦ zero_le_one

/-- The closed form on `(t, 0, 0, 0)` is `ε ‖t‖`. -/
theorem closedForm_t000 (ε : ℝ) : printedClosedForm ε one2 0 0 0 = ε * ‖one2‖ := by
  simp only [printedClosedForm, sub_zero, sub_self, norm_zero, abs_norm, mul_zero]
  ring

/-- The closed form on `(t, t, 0, 0)` is `0`. -/
theorem closedForm_tt00 (ε : ℝ) : printedClosedForm ε one2 one2 0 0 = 0 :=
  HierarchicalEquality.printedClosedForm_ties ε one2 0

/-- The closed form on `(t, 0, t, 0)` is `−2 (1 − ε) ‖t‖`. -/
theorem closedForm_t0t0 (ε : ℝ) : printedClosedForm ε one2 0 one2 0 = -2 * (1 - ε) * ‖one2‖ := by
  simp only [printedClosedForm, sub_zero, sub_self, abs_zero]
  ring

/-- The closed form on `(0, 0, 0, 0)` is `0`. -/
theorem closedForm_0000 (ε : ℝ) : printedClosedForm ε 0 0 0 0 = 0 := by
  simp [printedClosedForm]

/-- **The printed closed form is not monotone**, for any `ε`. If `ε > 0`, raising `b` from `0` to
`t = a` lowers it from `ε ‖t‖` to `0`. If `ε < 1`, raising `a` and `c` from `0` to `t` lowers it
from `0` to `−2 (1 − ε) ‖t‖`. -/
theorem printedClosedForm_not_monotone (ε : ℝ) :
    ∃ x y : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ), x ≤ y ∧
      printedClosedForm ε y.1 y.2.1 y.2.2.1 y.2.2.2 <
        printedClosedForm ε x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hN := norm_one2_pos
  rcases lt_or_ge 0 ε with hε | hε
  · refine ⟨(one2, 0, 0, 0), (one2, one2, 0, 0), ⟨le_rfl, zero_le_one2, le_rfl, le_rfl⟩, ?_⟩
    rw [closedForm_t000, closedForm_tt00]
    positivity
  · refine ⟨(0, 0, 0, 0), (one2, 0, one2, 0), ⟨zero_le_one2, le_rfl, zero_le_one2, le_rfl⟩, ?_⟩
    rw [closedForm_t0t0, closedForm_0000]
    nlinarith

/-- **The printed network does not compute the printed closed form when `ε ≤ 1`.** The network is
monotone and the closed form is not. -/
theorem firstLogit_ne_closedForm_of_le_one {ε : ℝ} (hε : ε ≤ 1) :
    ¬ ∀ a b c d, firstLogit ε (inputVec a b c d) = printedClosedForm ε a b c d := by
  intro h
  obtain ⟨x, y, hxy, hlt⟩ := printedClosedForm_not_monotone ε
  rw [← h, ← h] at hlt
  exact absurd (firstLogit_monotone hε
    (inputVec_mono hxy.1 hxy.2.1 hxy.2.2.1 hxy.2.2.2)) (not_le.2 hlt)

/-! ## The exact output of the printed network -/

/-- The ReLU of a nonnegative number is the number. -/
theorem relu_of_nonneg {t : ℝ} (h : 0 ≤ t) : relu t = t := max_eq_left h

/-- The ReLU is nonnegative. -/
theorem relu_nonneg (t : ℝ) : 0 ≤ relu t := le_max_right t 0

/-- The sum that the printed network actually computes: the ReLUs of the coordinates of `a + b`,
twice, plus those of `c + d`, twice. -/
noncomputable def pairSum (n : Fin 8 → ℝ) : ℝ :=
  2 * (relu (n 0 + n 2) + relu (n 1 + n 3)) + 2 * (relu (n 4 + n 6) + relu (n 5 + n 7))

/-- The first hidden layer adds the two shapes of each pair, coordinate by coordinate. -/
theorem hidden1_eq (n : Fin 8 → ℝ) :
    hidden1 n = ![relu (n 0 + n 2), relu (n 1 + n 3), relu (n 0 + n 2), relu (n 1 + n 3),
      relu (n 4 + n 6), relu (n 5 + n 7), relu (n 4 + n 6), relu (n 5 + n 7)] := by
  funext j
  fin_cases j <;>
    simp [hidden1, layer, W1, rowMul, Fin.sum_univ_eight, add_comm]

/-- The second hidden layer: two neurons add both pairs, one neuron adds the second pair, one adds
the first pair, and the rest are `0`. -/
theorem hidden2_eq (n : Fin 8 → ℝ) :
    hidden2 n = ![pairSum n, pairSum n,
      2 * (relu (n 4 + n 6) + relu (n 5 + n 7)), 2 * (relu (n 0 + n 2) + relu (n 1 + n 3)),
      0, 0, 0, 0] := by
  have hP : 0 ≤ pairSum n := by
    unfold pairSum
    have := relu_nonneg (n 0 + n 2); have := relu_nonneg (n 1 + n 3)
    have := relu_nonneg (n 4 + n 6); have := relu_nonneg (n 5 + n 7)
    positivity
  have hA : 0 ≤ 2 * (relu (n 0 + n 2) + relu (n 1 + n 3)) :=
    mul_nonneg zero_le_two (add_nonneg (relu_nonneg _) (relu_nonneg _))
  have hC : 0 ≤ 2 * (relu (n 4 + n 6) + relu (n 5 + n 7)) :=
    mul_nonneg zero_le_two (add_nonneg (relu_nonneg _) (relu_nonneg _))
  funext j
  fin_cases j
  all_goals change relu (rowMul (hidden1 n) W2 _) = _
  · rw [← relu_of_nonneg hP]
    simp [rowMul, hidden1_eq, W2, Fin.sum_univ_eight, pairSum]
    ring_nf
  · rw [← relu_of_nonneg hP]
    simp [rowMul, hidden1_eq, W2, Fin.sum_univ_eight, pairSum]
    ring_nf
  · rw [← relu_of_nonneg hC]
    simp [rowMul, hidden1_eq, W2, Fin.sum_univ_eight]
    ring_nf
  · rw [← relu_of_nonneg hA]
    simp [rowMul, hidden1_eq, W2, Fin.sum_univ_eight]
    ring_nf
  all_goals simp [rowMul, W2, Fin.sum_univ_eight, relu]

/-- **The exact first logit of the printed network**: `(3 − ε)` times `pairSum`. -/
theorem firstLogit_eq (ε : ℝ) (n : Fin 8 → ℝ) : firstLogit ε n = (3 - ε) * pairSum n := by
  simp only [firstLogit, logits, rowMul, hidden2_eq, W3, Fin.sum_univ_eight]
  simp [pairSum]
  ring

/-- The output `O_False` is always `0`: the second column of `W₃` is zero. -/
theorem outputFalse_eq (ε : ℝ) (n : Fin 8 → ℝ) : outputs ε n 1 = 0 := by
  simp [outputs, layer, W3, rowMul, Fin.sum_univ_eight, relu]

/-- The output `O_True` is the ReLU of the first logit. -/
theorem outputTrue_eq (ε : ℝ) (n : Fin 8 → ℝ) : outputs ε n 0 = relu (firstLogit ε n) := rfl

/-- `pairSum` on `(t, 0, 0, 0)` with `t = (1, 1)`. -/
theorem pairSum_t000 : pairSum (inputVec one2 0 0 0) = 4 := by
  norm_num [pairSum, inputVec, one2, relu]

/-- `pairSum` on `(t, 0, t, 0)` with `t = (1, 1)`. -/
theorem pairSum_t0t0 : pairSum (inputVec one2 0 one2 0) = 8 := by
  norm_num [pairSum, inputVec, one2, relu]

/-- **The printed network does not compute the printed closed form, for any `ε`.** -/
theorem firstLogit_ne_closedForm (ε : ℝ) :
    ¬ ∀ a b c d, firstLogit ε (inputVec a b c d) = printedClosedForm ε a b c d := by
  intro h
  have h1 := h one2 0 0 0
  have h2 := h one2 0 one2 0
  rw [firstLogit_eq, pairSum_t000, closedForm_t000] at h1
  rw [firstLogit_eq, pairSum_t0t0, closedForm_t0t0] at h2
  nlinarith [norm_one2_pos]

/-- **The output neuron `O_True` does not compute the printed closed form either, for any `ε`.**
This covers the reading of the closed form with the last ReLU applied. -/
theorem outputTrue_ne_closedForm (ε : ℝ) :
    ¬ ∀ a b c d, outputs ε (inputVec a b c d) 0 = printedClosedForm ε a b c d := by
  intro h
  have hN := norm_one2_pos
  have h1 := h one2 0 0 0
  have h2 := h one2 0 one2 0
  rw [outputTrue_eq, firstLogit_eq, pairSum_t000, closedForm_t000, relu] at h1
  rw [outputTrue_eq, firstLogit_eq, pairSum_t0t0, closedForm_t0t0, relu] at h2
  rcases le_or_gt 3 ε with hε | hε
  · rw [max_eq_right (by nlinarith)] at h1
    nlinarith
  · rw [max_eq_left (by nlinarith)] at h1
    rw [max_eq_left (by nlinarith)] at h2
    nlinarith

/-! ## A wrong label with the printed shape vectors -/

/-- The printed vector for the pentagon, `n⬠ = [0.012, −0.301]`. -/
noncomputable def nPentagon : Fin 2 → ℝ := ![0.012, -0.301]

/-- The printed vector for the square, `n□ = [−0.812, 0.456]`. -/
noncomputable def nSquare : Fin 2 → ℝ := ![-0.812, 0.456]

/-- The printed vector for the triangle, `n△ = [0.682, 0.333]`. -/
noncomputable def nTriangle : Fin 2 → ℝ := ![0.682, 0.333]

/-- **The printed network mislabels `(⬠, ⬠, △, □)`.** For every `ε < 3`, it answers `true`. The
first pair is equal and the second is not, so the correct label is `false`, which is also what
the algorithm `H` of Figure 1 outputs. -/
theorem printedNetwork_mislabels {ε : ℝ} (hε : ε < 3) :
    answer ε (inputVec nPentagon nPentagon nTriangle nSquare) = true ∧
      (HierarchicalEquality.algorithm.intervene (hard (HierarchicalEquality.inputs .pentagon
        .pentagon .triangle .square))).solve .z = false := by
  refine ⟨?_, HierarchicalEquality.figure3_high.1⟩
  have hsum : pairSum (inputVec nPentagon nPentagon nTriangle nSquare) = 1.626 := by
    norm_num [pairSum, inputVec, nPentagon, nSquare, nTriangle, relu]
  have hpos : 0 < firstLogit ε (inputVec nPentagon nPentagon nTriangle nSquare) := by
    rw [firstLogit_eq, hsum]
    nlinarith
  simp only [answer, outputFalse_eq, outputTrue_eq, relu_of_nonneg hpos.le, hpos,
    decide_true]

/-! ## The network as a causal model -/

/-- The neurons of the printed network. -/
inductive Neuron
  | input (i : Fin 8)
  | hidden1 (j : Fin 8)
  | hidden2 (j : Fin 8)
  | output (j : Fin 2)
  deriving DecidableEq

/-- Every neuron holds a real number. -/
abbrev NVal : Neuron → Type := fun _ ↦ ℝ

/-- **The printed network as a causal model.** Inputs default to `0` (they are overwritten by
input interventions, Remark 7); every other neuron applies its ReLU layer to the layer below. -/
noncomputable def network (ε : ℝ) : CausalModel NVal :=
  ⟨fun
    | .input _ => fun _ ↦ 0
    | .hidden1 j => fun v ↦ layer W1 (fun i ↦ v (.input i)) j
    | .hidden2 j => fun v ↦ layer W2 (fun i ↦ v (.hidden1 i)) j
    | .output j => fun v ↦ layer (W3 ε) (fun i ↦ v (.hidden2 i)) j⟩

/-- The layer of each neuron. -/
def Neuron.layer : Neuron → ℕ
  | .input _ => 0
  | .hidden1 _ => 1
  | .hidden2 _ => 2
  | .output _ => 3

/-- The network is recursive: each mechanism reads only the layer below. -/
theorem network_isRecursive (ε : ℝ) : (network ε).IsRecursive := by
  refine ⟨fun A B ↦ A.layer < B.layer, (measure Neuron.layer).wf, ?_⟩
  intro X v w h
  cases X with
  | input i => rfl
  | hidden1 j =>
    change layer W1 (fun i ↦ v (.input i)) j = layer W1 (fun i ↦ w (.input i)) j
    congr 2; funext i; exact h _ (by simp [Neuron.layer])
  | hidden2 j =>
    change layer W2 (fun i ↦ v (.hidden1 i)) j = layer W2 (fun i ↦ w (.hidden1 i)) j
    congr 2; funext i; exact h _ (by simp [Neuron.layer])
  | output j =>
    change layer (W3 ε) (fun i ↦ v (.hidden2 i)) j = layer (W3 ε) (fun i ↦ w (.hidden2 i)) j
    congr 2; funext i; exact h _ (by simp [Neuron.layer])

/-- The input intervention that writes the vector `n` into the input neurons. -/
def inputIntervention (n : Fin 8 → ℝ) : PartialSetting NVal := fun X ↦
  match X with
  | .input i => some (n i)
  | _ => none

/-- The forward pass on the input `n`, as a total setting of the neurons. -/
noncomputable def forward (ε : ℝ) (n : Fin 8 → ℝ) : TotalSetting NVal := fun X ↦
  match X with
  | .input i => n i
  | .hidden1 j => hidden1 n j
  | .hidden2 j => hidden2 n j
  | .output j => outputs ε n j

/-- The forward pass solves the network under the input intervention. -/
theorem forward_mem (ε : ℝ) (n : Fin 8 → ℝ) :
    forward ε n ∈ ((network ε).intervene (hard (inputIntervention n))).solutions := by
  rw [mem_solutions_hard]
  refine ⟨fun X x hX ↦ ?_, fun X hX ↦ ?_⟩
  · cases X <;> cases hX; rfl
  · cases X with
    | input i => cases hX
    | _ => rfl

/-- **The network's run is the forward pass.** Under the input intervention `n`, the unique
solution of the causal model is the forward pass; in particular its output neuron `O_True` holds
`outputs ε n 0`. -/
theorem solve_network (ε : ℝ) (n : Fin 8 → ℝ) :
    ((network ε).intervene (hard (inputIntervention n))).solve = forward ε n :=
  CausalModel.solve_eq _ (CausalModel.existsUnique_solution _ ((network_isRecursive ε).hard _))
    (forward_mem ε n)

end CausalAbstraction.Examples.PrintedNetwork
