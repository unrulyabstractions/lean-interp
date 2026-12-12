import LeanInterp.BooleanCircuits.Flip

/-!
# All sixteen two-input gates: minimal widths, identifiability and symmetries

We list the sixteen gates by truth table and give each its least hidden-layer width, for the ReLU
and for the Heaviside step, and whether every perfect network of that width is node identifiable.
We write a gate by its values `t₀₀ t₀₁ t₁₀ t₁₁` on the inputs `00, 01, 10, 11` (`gateOf`).

| truth table | gate | least width (ReLU and Heaviside) | identifiable at that width |
|---|---|---|---|
| `0000` | constant `0` | 0 | yes (one mask) |
| `0001` | `x₀ ∧ x₁` | 1 | yes |
| `0010` | `x₀ ∧ ¬x₁` | 1 | yes |
| `0011` | `x₀` | 1 | yes |
| `0100` | `¬x₀ ∧ x₁` | 1 | yes |
| `0101` | `x₁` | 1 | yes |
| `0110` | XOR | 2 | yes |
| `0111` | `x₀ ∨ x₁` | 1 | yes |
| `1000` | `¬(x₀ ∨ x₁)` | 1 | yes |
| `1001` | XNOR | 2 | yes |
| `1010` | `¬x₁` | 1 | yes |
| `1011` | `x₀ ∨ ¬x₁` | 1 | yes |
| `1100` | `¬x₀` | 1 | yes |
| `1101` | `¬x₀ ∨ x₁` | 1 | yes |
| `1110` | `¬(x₀ ∧ x₁)` | 1 | yes |
| `1111` | constant `1` | 0 | yes (one mask) |

Every entry follows from the general results of `MinimalWidth.lean` once `widthBound g`, the least
width `w*(g)`, is computed on each truth table (`widthBound_gateOf`, `gate_table`). We write
`perfectWidths σ g` for the set of widths at which some network with activation `σ` computes `g`.
The identifiability column holds for every monotone activation.

**Symmetries.** Three operations on gates keep the least width. `swapBits` and `flipBit` act on
inputs; `OneLayerNet.swapInputs` and `OneLayerNet.flipInput` are the matching changes of a
network. Swapping the two inputs and
negating one input are exact symmetries of networks: a matching change of weights turns every
perfect mask for `g` into a perfect mask for the transformed gate, mask by mask
(`perfect_swapInputs_iff`, `perfect_flipInput_iff`). So they also keep node identifiability.
Negating the output is not exact, because the threshold is strict: negating a logit equal to `0`
leaves the bit `0`. A network and its negation are both perfect, for `g` and for `¬g`, exactly when
the logit vector lies in the open orthant of `g`: every logit is nonzero, with the sign `g` asks for
(`perfect_and_perfect_negOut_iff`).
`zeroLogitNet` computes XOR, but its negation does not compute XNOR (`zeroLogitNet_negOut`).
Shifting the output bias down first repairs this. So negating the output keeps the set of widths
at which a gate is computable (`perfectWidths_compl`). `gateOf_symmetries` says how the
three symmetries act on truth tables. From it one checks by hand (not in Lean) that they split the
sixteen gates into four classes: the constants, the four literals `x₀, x₁, ¬x₀, ¬x₁`, the eight
gates that are one literal `∧` or `∨` another, and XOR with XNOR. `widthBound` is invariant under
each symmetry (`widthBound_comp_swapBits`, `widthBound_comp_flipBit`, `widthBound_compl`).

**Width zero.** A network of width `0` has one mask, the empty one, so node identifiability at
width `0` only asks that the network be perfect (`nodeIdentifiable_width_zero_iff`). Its logit is
the output bias `c`. It computes the constant `0` exactly when `c ≤ 0` and the constant `1` exactly
when `c > 0` (`perfect_falseGate_width_zero_iff`, `perfect_trueGate_width_zero_iff`). The bias
`c = 0` computes the constant `0`, and its negation does not compute the constant `1`.

## Main declarations

* `gateWidth`, `widthBound_gateOf`, `gate_table`: the table.
* `swapBits`, `flipBit`, `OneLayerNet.swapInputs`, `OneLayerNet.flipInput`: input symmetries.
* `perfect_swapInputs_iff`, `perfect_flipInput_iff`, `nodeIdentifiable_swapInputs_iff`,
  `nodeIdentifiable_flipInput_iff`, `perfectWidths_comp_swapBits`, `perfectWidths_comp_flipBit`.
* `OneLayerNet.exists_perfect_compl`, `perfectWidths_compl`: negating the output.
* `perfect_and_perfect_negOut_iff`, `zeroLogitNet_negOut`: plain negation needs the open orthant.
* `perfect_falseGate_width_zero_iff`, `perfect_trueGate_width_zero_iff`,
  `nodeIdentifiable_width_zero_iff`, `width_zero_negOut_asymmetry`: width zero.
-/

namespace BooleanCircuits

open Identifiability (relu)

/-! ## The table -/

/-- The least width of the gate with truth table `t₀₀ t₀₁ t₁₀ t₁₁`: `0` for the two constants, `2`
for XOR (`0110`) and XNOR (`1001`), and `1` for the twelve other gates. -/
def gateWidth : Bool → Bool → Bool → Bool → ℕ
  | false, false, false, false => 0
  | true, true, true, true => 0
  | false, true, true, false => 2
  | true, false, false, true => 2
  | _, _, _, _ => 1

/-- `widthBound` agrees with the table on every truth table. We check the sixteen cases. -/
theorem widthBound_gateOf (t₀₀ t₀₁ t₁₀ t₁₁ : Bool) :
    widthBound (gateOf t₀₀ t₀₁ t₁₀ t₁₁) = gateWidth t₀₀ t₀₁ t₁₀ t₁₁ := by
  cases t₀₀ <;> cases t₀₁ <;> cases t₁₀ <;> cases t₁₁ <;> decide

/-- **The table of the sixteen gates.** For the gate with truth table `t₀₀ t₀₁ t₁₀ t₁₁`:
* the least width of a ReLU network computing it is `gateWidth t₀₀ t₀₁ t₁₀ t₁₁`;
* the same holds for the Heaviside step;
* for every monotone activation, every perfect network of that width is node identifiable (its
  only perfect mask is the full one), and exactly one of its masks is minimal perfect.

Every gate is some `gateOf t₀₀ t₀₁ t₁₀ t₁₁` (`gate_eq_gateOf`), so the table covers all sixteen. -/
theorem gate_table (t₀₀ t₀₁ t₁₀ t₁₁ : Bool) :
    IsLeast (perfectWidths relu (gateOf t₀₀ t₀₁ t₁₀ t₁₁)) (gateWidth t₀₀ t₀₁ t₁₀ t₁₁) ∧
      IsLeast (perfectWidths heaviside (gateOf t₀₀ t₀₁ t₁₀ t₁₁)) (gateWidth t₀₀ t₀₁ t₁₀ t₁₁) ∧
      ∀ {σ : ℝ → ℝ}, Monotone σ → ∀ N : OneLayerNet (gateWidth t₀₀ t₀₁ t₁₀ t₁₁),
        N.Perfect σ Finset.univ (gateOf t₀₀ t₀₁ t₁₀ t₁₁) →
          N.NodeIdentifiable σ (gateOf t₀₀ t₀₁ t₁₀ t₁₁) ∧
            N.UniqueMinimalPerfect σ (gateOf t₀₀ t₀₁ t₁₀ t₁₁) := by
  rw [← widthBound_gateOf]
  exact ⟨isLeast_perfectWidths_relu _, isLeast_perfectWidths_heaviside _,
    fun hσ N h ↦ N.nodeIdentifiable_of_width_eq hσ rfl h⟩

/-- **Sanity check of the hypotheses of `gate_table`.** Every gate has a perfect ReLU network of
its table width, so the identifiability entry is never vacuous. -/
theorem gate_table_hypotheses (t₀₀ t₀₁ t₁₀ t₁₁ : Bool) :
    ∃ N : OneLayerNet (gateWidth t₀₀ t₀₁ t₁₀ t₁₁),
      N.Perfect relu Finset.univ (gateOf t₀₀ t₀₁ t₁₀ t₁₁) :=
  (gate_table t₀₀ t₀₁ t₁₀ t₁₁).1.1

/-! ## Transport along an involution of the inputs -/

variable {w : ℕ}

/-- **Perfect masks move with an involution of the inputs.** Let `N'` compute, on every mask and
input `x`, the logit of `N` on `τ x`, for an involution `τ`. Then a mask is perfect for `g ∘ τ`
in `N'` exactly when it is perfect for `g` in `N`. -/
theorem perfect_comp_iff {σ : ℝ → ℝ} {τ : Input → Input} (hτ : Function.Involutive τ)
    {N N' : OneLayerNet w} (h : ∀ M x, N'.logit σ M x = N.logit σ M (τ x))
    (M : Finset (Fin w)) (g : Gate) : N'.Perfect σ M (g ∘ τ) ↔ N.Perfect σ M g := by
  simp only [OneLayerNet.Perfect, h, Function.comp]
  exact (hτ.surjective.forall (p := fun y ↦ outputBit (N.logit σ M y) = g y)).symm

/-- Node identifiability moves with an involution of the inputs, under the same hypothesis. -/
theorem nodeIdentifiable_comp_iff {σ : ℝ → ℝ} {τ : Input → Input} (hτ : Function.Involutive τ)
    {N N' : OneLayerNet w} (h : ∀ M x, N'.logit σ M x = N.logit σ M (τ x)) (g : Gate) :
    N'.NodeIdentifiable σ (g ∘ τ) ↔ N.NodeIdentifiable σ g := by
  simp only [OneLayerNet.NodeIdentifiable, perfect_comp_iff hτ h]

/-- **The computable widths move with an involution of the inputs.** If every network `N` has a
partner `T N` of the same width whose logit on `x` is the logit of `N` on `τ x`, then `g ∘ τ` and
`g` are computable at the same widths. -/
theorem perfectWidths_comp {σ : ℝ → ℝ} {τ : Input → Input} (hτ : Function.Involutive τ)
    (T : ∀ {w : ℕ}, OneLayerNet w → OneLayerNet w)
    (hT : ∀ {w : ℕ} (N : OneLayerNet w) M x, (T N).logit σ M x = N.logit σ M (τ x)) (g : Gate) :
    perfectWidths σ (g ∘ τ) = perfectWidths σ g := by
  have hgg : (g ∘ τ) ∘ τ = g := by rw [Function.comp_assoc, hτ.comp_self, Function.comp_id]
  ext w
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨T N, hgg ▸ (perfect_comp_iff hτ (hT N) Finset.univ (g ∘ τ)).2 hN⟩
  · rintro ⟨N, hN⟩
    exact ⟨T N, (perfect_comp_iff hτ (hT N) Finset.univ g).2 hN⟩

/-! ## Swapping the inputs -/

/-- The input with its two bits swapped. -/
def swapBits (x : Input) : Input := ![x 1, x 0]

/-- Swapping twice gives the input back. -/
theorem swapBits_involutive : Function.Involutive swapBits := fun x ↦ by
  funext j
  fin_cases j <;> rfl

namespace OneLayerNet

/-- The network whose hidden neurons read the inputs in the other order: the weights from the two
inputs trade places. -/
def swapInputs (N : OneLayerNet w) : OneLayerNet w :=
  { N with inWeight := fun i ↦ ![N.inWeight i 1, N.inWeight i 0] }

/-- With the inputs swapped, a neuron's pre-activation on `x` is its old one on `swapBits x`. -/
theorem preact_swapInputs (N : OneLayerNet w) (i : Fin w) (x : Input) :
    N.swapInputs.preact i x = N.preact i (swapBits x) := by
  simp only [preact_eq, swapInputs, swapBits, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- With the inputs swapped, every masked logit on `x` is the old one on `swapBits x`. -/
theorem logit_swapInputs (σ : ℝ → ℝ) (N : OneLayerNet w) (M : Finset (Fin w)) (x : Input) :
    N.swapInputs.logit σ M x = N.logit σ M (swapBits x) := by
  simp only [logit, contribution, preact_swapInputs]
  rfl

end OneLayerNet

/-- **Swapping the inputs is an exact symmetry.** A mask is perfect for `g ∘ swapBits` in the
swapped network exactly when it is perfect for `g` in the original. -/
theorem perfect_swapInputs_iff (σ : ℝ → ℝ) (N : OneLayerNet w) (M : Finset (Fin w)) (g : Gate) :
    N.swapInputs.Perfect σ M (g ∘ swapBits) ↔ N.Perfect σ M g :=
  perfect_comp_iff swapBits_involutive (N.logit_swapInputs σ) M g

/-- Swapping the inputs keeps node identifiability. -/
theorem nodeIdentifiable_swapInputs_iff (σ : ℝ → ℝ) (N : OneLayerNet w) (g : Gate) :
    N.swapInputs.NodeIdentifiable σ (g ∘ swapBits) ↔ N.NodeIdentifiable σ g :=
  nodeIdentifiable_comp_iff swapBits_involutive (N.logit_swapInputs σ) g

/-- Swapping the inputs keeps the computable widths, for every activation. -/
theorem perfectWidths_comp_swapBits (σ : ℝ → ℝ) (g : Gate) :
    perfectWidths σ (g ∘ swapBits) = perfectWidths σ g :=
  perfectWidths_comp swapBits_involutive OneLayerNet.swapInputs
    (fun N ↦ N.logit_swapInputs σ) g

/-! ## Negating one input -/

/-- The input with bit `j` negated. -/
def flipBit (j : Fin 2) (x : Input) : Input := Function.update x j (!x j)

/-- Negating the same bit twice gives the input back. -/
theorem flipBit_involutive (j : Fin 2) : Function.Involutive (flipBit j) := fun x ↦ by
  funext k
  by_cases hk : k = j
  · subst hk
    simp [flipBit]
  · simp [flipBit, Function.update_of_ne hk]

/-- The value of a negated bit is `1` minus the value of the bit. -/
theorem bitValue_not (b : Bool) : bitValue (!b) = 1 - bitValue b := by
  cases b <;> norm_num

namespace OneLayerNet

/-- The network whose hidden neurons read bit `j` negated. Since `a (1 - x) = a - a x`, the weight
from input `j` changes sign and its old value moves into the bias. -/
def flipInput (j : Fin 2) (N : OneLayerNet w) : OneLayerNet w :=
  { N with
    inWeight := fun i k ↦ if k = j then -N.inWeight i k else N.inWeight i k
    inBias := fun i ↦ N.inBias i + N.inWeight i j }

/-- With input `j` negated, a neuron's pre-activation on `x` is its old one on `flipBit j x`. -/
theorem preact_flipInput (j : Fin 2) (N : OneLayerNet w) (i : Fin w) (x : Input) :
    (N.flipInput j).preact i x = N.preact i (flipBit j x) := by
  fin_cases j <;>
    simp [preact_eq, flipInput, flipBit, bitValue_not, Function.update_of_ne] <;> ring

/-- With input `j` negated, every masked logit on `x` is the old one on `flipBit j x`. -/
theorem logit_flipInput (j : Fin 2) (σ : ℝ → ℝ) (N : OneLayerNet w) (M : Finset (Fin w))
    (x : Input) : (N.flipInput j).logit σ M x = N.logit σ M (flipBit j x) := by
  simp only [logit, contribution, preact_flipInput]
  rfl

end OneLayerNet

/-- **Negating an input is an exact symmetry.** A mask is perfect for `g ∘ flipBit j` in the
network with input `j` negated exactly when it is perfect for `g` in the original. -/
theorem perfect_flipInput_iff (j : Fin 2) (σ : ℝ → ℝ) (N : OneLayerNet w) (M : Finset (Fin w))
    (g : Gate) : (N.flipInput j).Perfect σ M (g ∘ flipBit j) ↔ N.Perfect σ M g :=
  perfect_comp_iff (flipBit_involutive j) (N.logit_flipInput j σ) M g

/-- Negating an input keeps node identifiability. -/
theorem nodeIdentifiable_flipInput_iff (j : Fin 2) (σ : ℝ → ℝ) (N : OneLayerNet w) (g : Gate) :
    (N.flipInput j).NodeIdentifiable σ (g ∘ flipBit j) ↔ N.NodeIdentifiable σ g :=
  nodeIdentifiable_comp_iff (flipBit_involutive j) (N.logit_flipInput j σ) g

/-- Negating an input keeps the computable widths, for every activation. -/
theorem perfectWidths_comp_flipBit (j : Fin 2) (σ : ℝ → ℝ) (g : Gate) :
    perfectWidths σ (g ∘ flipBit j) = perfectWidths σ g :=
  perfectWidths_comp (flipBit_involutive j) (OneLayerNet.flipInput j)
    (fun N ↦ N.logit_flipInput j σ) g

/-! ## Negating the output -/

namespace OneLayerNet

/-- The network with `d` added to its output bias. -/
def shiftOut (N : OneLayerNet w) (d : ℝ) : OneLayerNet w := { N with outBias := N.outBias + d }

/-- Adding `d` to the output bias adds `d` to every masked logit. -/
theorem logit_shiftOut (σ : ℝ → ℝ) (N : OneLayerNet w) (d : ℝ) (M : Finset (Fin w))
    (x : Input) : (N.shiftOut d).logit σ M x = N.logit σ M x + d := by
  simp only [logit, contribution, preact, shiftOut]
  ring

/-- **A perfect mask has room below its positive logits.** There is a `δ > 0` below the masked
logit on every input where `g` is `1`. It exists because there are finitely many inputs. -/
theorem exists_gap {σ : ℝ → ℝ} {N : OneLayerNet w} {M : Finset (Fin w)} {g : Gate}
    (hp : N.Perfect σ M g) : ∃ δ > 0, ∀ x, g x = true → δ < N.logit σ M x := by
  set f : Input → ℝ := fun x ↦ if g x then N.logit σ M x else 1 with hf
  have hpos : ∀ x, 0 < f x := fun x ↦ by
    have hx := hp x
    cases hg : g x
    · simp [hf, hg]
    · simpa [hf, hg] using hx
  obtain ⟨x₀, -, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨f x₀ / 2, half_pos (hpos x₀), fun x hx ↦ ?_⟩
  have hle := hmin x (Finset.mem_univ x)
  have hfx : f x = N.logit σ M x := by simp [hf, hx]
  linarith [hpos x₀]

/-- **Negating the output, after a shift.** If a mask is perfect for `g`, the same mask of another
network of the same width is perfect for `¬g`: shift the output bias down by the gap of
`exists_gap`, then negate the output. This holds for every activation. -/
theorem exists_perfect_compl {σ : ℝ → ℝ} {N : OneLayerNet w} {M : Finset (Fin w)} {g : Gate}
    (hp : N.Perfect σ M g) : ∃ N' : OneLayerNet w, N'.Perfect σ M (fun x ↦ !g x) := by
  obtain ⟨δ, hδ, hgap⟩ := exists_gap hp
  refine ⟨(N.shiftOut (-δ)).negOut, fun x ↦ ?_⟩
  rw [logit_negOut, logit_shiftOut]
  change _ = !g x
  have hx := hp x
  cases hg : g x
  · rw [hg, outputBit_eq_false_iff] at hx
    rw [Bool.not_false, outputBit_eq_true_iff]
    linarith
  · have := hgap x hg
    rw [Bool.not_true, outputBit_eq_false_iff]
    linarith

end OneLayerNet

/-- **Negating the output keeps the computable widths**, for every activation. -/
theorem perfectWidths_compl (σ : ℝ → ℝ) (g : Gate) :
    perfectWidths σ (fun x ↦ !g x) = perfectWidths σ g := by
  ext w
  constructor
  · rintro ⟨N, hN⟩
    obtain ⟨N', hN'⟩ := OneLayerNet.exists_perfect_compl hN
    exact ⟨N', by simpa using hN'⟩
  · rintro ⟨N, hN⟩
    exact OneLayerNet.exists_perfect_compl hN

/-- **Plain negation needs the open orthant.** A mask is perfect for `g` in `N` and for `¬g` in
the negated network exactly when its logit vector lies in the open orthant of `g`: every masked
logit is nonzero, with the sign `g` asks for. -/
theorem perfect_and_perfect_negOut_iff (σ : ℝ → ℝ) (N : OneLayerNet w) (M : Finset (Fin w))
    (g : Gate) : N.Perfect σ M g ∧ N.negOut.Perfect σ M (fun x ↦ !g x) ↔
      InOpenOrthant g (fun x ↦ N.logit σ M x) := by
  simp only [OneLayerNet.Perfect, InOpenOrthant, OneLayerNet.logit_negOut, ← forall_and]
  refine forall_congr' fun x ↦ ?_
  cases g x
  · simp only [outputBit_eq_false_iff, Bool.not_false, outputBit_eq_true_iff, Left.neg_pos_iff,
      Bool.false_eq_true, IsEmpty.forall_iff, forall_const, true_and, and_iff_right_iff_imp]
    exact le_of_lt
  · simp only [outputBit_eq_true_iff, Bool.not_true, outputBit_eq_false_iff, Left.neg_nonpos_iff,
      and_comm, forall_const, Bool.true_eq_false, IsEmpty.forall_iff, true_and,
      and_iff_right_iff_imp]
    exact le_of_lt

/-- **Plain negation can fail.** `zeroLogitNet` computes XOR with a logit equal to `0`, so its
negation does not compute XNOR. -/
theorem zeroLogitNet_negOut :
    zeroLogitNet.Perfect relu Finset.univ xorGate ∧
      ¬ zeroLogitNet.negOut.Perfect relu Finset.univ xnorGate := by
  refine ⟨zeroLogitNet_perfect, fun h ↦ zeroLogitNet_not_inOpenOrthant ?_⟩
  exact (perfect_and_perfect_negOut_iff relu zeroLogitNet Finset.univ xorGate).1
    ⟨zeroLogitNet_perfect, h⟩

/-- **Sanity check of `OneLayerNet.exists_perfect_compl`.** Its hypothesis holds for
`zeroLogitNet`, where plain negation fails. Shifting first still gives a width-two XNOR network. -/
theorem zeroLogitNet_compl : ∃ N : OneLayerNet 2, N.Perfect relu Finset.univ xnorGate :=
  OneLayerNet.exists_perfect_compl zeroLogitNet_perfect

/-! ## The least width is constant on each symmetry class -/

/-- Swapping the inputs keeps the least width. We derive it from the symmetry and the uniqueness of
a least element, using `isLeast_perfectWidths_relu`. -/
theorem widthBound_comp_swapBits (g : Gate) : widthBound (g ∘ swapBits) = widthBound g :=
  (isLeast_perfectWidths_relu _).unique
    ((perfectWidths_comp_swapBits relu g).symm ▸ isLeast_perfectWidths_relu g)

/-- Negating an input keeps the least width. -/
theorem widthBound_comp_flipBit (j : Fin 2) (g : Gate) :
    widthBound (g ∘ flipBit j) = widthBound g :=
  (isLeast_perfectWidths_relu _).unique
    ((perfectWidths_comp_flipBit j relu g).symm ▸ isLeast_perfectWidths_relu g)

/-- Negating the output keeps the least width. -/
theorem widthBound_compl (g : Gate) : widthBound (fun x ↦ !g x) = widthBound g :=
  (isLeast_perfectWidths_relu _).unique
    ((perfectWidths_compl relu g).symm ▸ isLeast_perfectWidths_relu g)

/-- How the symmetries act on truth tables. Swapping the inputs trades `t₀₁` and `t₁₀`. Negating
input `0` trades the rows `x₀ = 0` and `x₀ = 1`. Negating input `1` trades the columns. Negating
the output negates every entry. -/
theorem gateOf_symmetries (t₀₀ t₀₁ t₁₀ t₁₁ : Bool) :
    gateOf t₀₀ t₀₁ t₁₀ t₁₁ ∘ swapBits = gateOf t₀₀ t₁₀ t₀₁ t₁₁ ∧
      gateOf t₀₀ t₀₁ t₁₀ t₁₁ ∘ flipBit 0 = gateOf t₁₀ t₁₁ t₀₀ t₀₁ ∧
      gateOf t₀₀ t₀₁ t₁₀ t₁₁ ∘ flipBit 1 = gateOf t₀₁ t₀₀ t₁₁ t₁₀ ∧
      (fun x ↦ !gateOf t₀₀ t₀₁ t₁₀ t₁₁ x) = gateOf (!t₀₀) (!t₀₁) (!t₁₀) (!t₁₁) := by
  refine ⟨funext ?_, funext ?_, funext ?_, funext ?_⟩ <;> rw [Input.forall_iff] <;>
    simp [gateOf, swapBits, flipBit, Function.update_of_ne]

/-! ## Width zero -/

/-- The constant gate `0`. -/
def falseGate : Gate := fun _ ↦ false

/-- The constant gate `1`. -/
def trueGate : Gate := fun _ ↦ true

/-- A network of width `0` has the output bias as its logit, on every mask and input. -/
theorem logit_width_zero (σ : ℝ → ℝ) (N : OneLayerNet 0) (M : Finset (Fin 0)) (x : Input) :
    N.logit σ M x = N.outBias := by
  rw [Subsingleton.elim M ∅, N.logit_empty]

/-- **The constant `0` at width `0` needs a bias `c ≤ 0`.** A logit equal to `0` gives the bit
`0`. -/
theorem perfect_falseGate_width_zero_iff (σ : ℝ → ℝ) (N : OneLayerNet 0) (M : Finset (Fin 0)) :
    N.Perfect σ M falseGate ↔ N.outBias ≤ 0 := by
  simp [OneLayerNet.Perfect, logit_width_zero, falseGate]

/-- **The constant `1` at width `0` needs a bias `c > 0`.** -/
theorem perfect_trueGate_width_zero_iff (σ : ℝ → ℝ) (N : OneLayerNet 0) (M : Finset (Fin 0)) :
    N.Perfect σ M trueGate ↔ 0 < N.outBias := by
  simp [OneLayerNet.Perfect, logit_width_zero, trueGate]

/-- **Node identifiability at width `0` only asks for a perfect network.** There is one mask, the
empty one. -/
theorem nodeIdentifiable_width_zero_iff (σ : ℝ → ℝ) (N : OneLayerNet 0) (g : Gate) :
    N.NodeIdentifiable σ g ↔ N.Perfect σ Finset.univ g :=
  ⟨fun ⟨M, hM, _⟩ ↦ Subsingleton.elim M Finset.univ ▸ hM,
    fun h ↦ ⟨Finset.univ, h, fun M _ ↦ Subsingleton.elim M Finset.univ⟩⟩

/-- **The two constants are not symmetric at width `0`.** Take the width-zero network with output
bias `0`: `constNet false` has bias `-1`, and we shift it up by `1`. It computes the constant `0`.
Its negation also has bias `0`, so it does not compute the constant `1`. -/
theorem width_zero_negOut_asymmetry (σ : ℝ → ℝ) :
    ((constNet false).shiftOut 1).Perfect σ Finset.univ falseGate ∧
      ¬ ((constNet false).shiftOut 1).negOut.Perfect σ Finset.univ trueGate := by
  rw [perfect_falseGate_width_zero_iff, perfect_trueGate_width_zero_iff]
  norm_num [constNet, OneLayerNet.shiftOut, OneLayerNet.negOut]

end BooleanCircuits
