import LeanInterp.BooleanCircuits.ToyStudy

/-!
# All Heaviside XOR networks of width two

With the Heaviside step every hidden neuron outputs a bit. Hidden neuron `i` computes the
threshold gate `hᵢ(x) = [aᵢ · x + bᵢ > 0]`, and the output computes the threshold gate
`f(p, q) = [c + u₀ p + u₁ q > 0]` of the two hidden bits. So a Heaviside network of width two
computes `f(h₀(x), h₁(x))` (`OneLayerNet.outputBit_logit_heaviside`).

We describe exactly which hidden layers can be completed to an XOR network. A gate **isolates the
corner** `x₀` when it takes one value at `x₀` and the other value at the three other inputs. AND,
OR, NAND, NOR and the four gates `x₀ ∧ ¬x₁`, `¬x₀ ∧ x₁`, `x₀ ∨ ¬x₁`, `¬x₀ ∨ x₁` each isolate one
corner. The two **diagonals** are the inputs where XOR is `0` and the inputs where XOR is `1`.

**Theorem** (`OneLayerNet.heaviside_xor_completable_iff`). Some output layer turns the hidden
layer into a perfect XOR network exactly when the two hidden neurons isolate two distinct corners
on the same diagonal.

The proof reduces to a statement about truth tables (`xor_decomposition_iff`), which we check by
evaluating all cases. The witness `xorStepNet`, with hidden gates OR and AND, isolates the corners
`(0, 0)` and `(1, 1)` (`xorStepNet_isolates_corners`).

## Main declarations

* `IsolatesCorner`, `xor_decomposition_iff`: the truth-table statement.
* `OneLayerNet.hiddenGate`, `OneLayerNet.outputGate`, `OneLayerNet.outputBit_logit_heaviside`.
* `OneLayerNet.heaviside_xor_completable_iff`: the exact description.
-/

namespace BooleanCircuits

/-! ## The truth-table statement -/

/-- A gate `h` **isolates the corner** `x₀` when it takes the same value at the three inputs other
than `x₀`, and the other value at `x₀`. -/
def IsolatesCorner (h : Gate) (x₀ : Input) : Prop := ∀ x, x ≠ x₀ → h x = !h x₀

/-- Some input satisfies `P` exactly when one of the four pairs of bits does. -/
theorem Input.exists_iff {P : Input → Prop} :
    (∃ x, P x) ↔ P ![false, false] ∨ P ![false, true] ∨ P ![true, false] ∨ P ![true, true] := by
  rw [← not_iff_not]
  simp only [not_exists, not_or]
  exact Input.forall_iff

/-- Some gate satisfies `P` exactly when some truth table does. -/
theorem exists_gate_iff {P : Gate → Prop} :
    (∃ g, P g) ↔ ∃ t₀₀ t₀₁ t₁₀ t₁₁, P (gateOf t₀₀ t₀₁ t₁₀ t₁₁) := by
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨_, _, _, _, gate_eq_gateOf g ▸ hg⟩, fun ⟨_, _, _, _, h⟩ ↦ ⟨_, h⟩⟩

/-- Two truth tables give the same gate exactly when they agree entry by entry. -/
theorem gateOf_eq_gateOf_iff {a b c d a' b' c' d' : Bool} :
    gateOf a b c d = gateOf a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl, rfl, rfl⟩ ↦ rfl⟩
  have h00 := congrFun h ![false, false]
  have h01 := congrFun h ![false, true]
  have h10 := congrFun h ![true, false]
  have h11 := congrFun h ![true, true]
  simp only [gateOf, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true,
    ite_false, ite_true] at h00 h01 h10 h11
  exact ⟨h00, h01, h10, h11⟩

/-- A gate given by its truth table is XOR-like exactly when the table is `0110` or `1001`. -/
theorem isXorLike_gateOf_iff {a b c d : Bool} :
    IsXorLike (gateOf a b c d) ↔ (a = false ∧ b = true ∧ c = true ∧ d = false) ∨
      (a = true ∧ b = false ∧ c = false ∧ d = true) := by
  rw [IsXorLike, ← gateOf_xor, ← gateOf_xnor, gateOf_eq_gateOf_iff, gateOf_eq_gateOf_iff]

set_option synthInstance.maxSize 4096 in
/-- **XOR as a threshold gate of two threshold gates.** For two gates `h₀`, `h₁` that are not
XOR-like, some gate `f` that is not XOR-like has `f(h₀(x), h₁(x)) = XOR(x)` exactly when `h₀` and
`h₁` isolate two distinct corners on the same diagonal. We check all truth tables. -/
theorem xor_decomposition_iff {h₀ h₁ : Gate} (hx₀ : ¬ IsXorLike h₀) (hx₁ : ¬ IsXorLike h₁) :
    (∃ f : Gate, ¬ IsXorLike f ∧ ∀ x, f ![h₀ x, h₁ x] = xorGate x) ↔
      ∃ x₀ x₁, x₀ ≠ x₁ ∧ xorGate x₀ = xorGate x₁ ∧ IsolatesCorner h₀ x₀ ∧
        IsolatesCorner h₁ x₁ := by
  rw [gate_eq_gateOf h₀] at hx₀ ⊢
  rw [gate_eq_gateOf h₁] at hx₁ ⊢
  generalize h₀ ![false, false] = a at hx₀ ⊢
  generalize h₀ ![false, true] = b at hx₀ ⊢
  generalize h₀ ![true, false] = c at hx₀ ⊢
  generalize h₀ ![true, true] = d at hx₀ ⊢
  generalize h₁ ![false, false] = a' at hx₁ ⊢
  generalize h₁ ![false, true] = b' at hx₁ ⊢
  generalize h₁ ![true, false] = c' at hx₁ ⊢
  generalize h₁ ![true, true] = d' at hx₁ ⊢
  rw [isXorLike_gateOf_iff] at hx₀ hx₁
  simp only [exists_gate_iff, isXorLike_gateOf_iff, Input.forall_iff, Input.exists_iff,
    IsolatesCorner, gateOf, xorGate, Matrix.cons_val_zero, Matrix.cons_val_one,
    Bool.false_eq_true, ite_true, ite_false, ne_eq, Matrix.vecCons_inj, and_true, true_and,
    and_false, false_and, not_true, not_false_eq_true, Bool.xor_false, Bool.xor_true,
    Bool.not_false, Bool.not_true, true_implies, false_implies, Bool.true_eq_false]
  revert a b c d a' b' c' d'
  decide

/-! ## Heaviside networks of width two -/

/-- On any number, the Heaviside step is the real value of the output bit. -/
theorem heaviside_eq_bitValue (z : ℝ) : heaviside z = bitValue (outputBit z) := by
  by_cases h : 0 < z <;> simp [heaviside, outputBit, bitValue, h]

namespace OneLayerNet

variable {w : ℕ}

/-- The threshold gate `x ↦ [aᵢ · x + bᵢ > 0]` of hidden neuron `i`. With the Heaviside step this
is the bit the neuron outputs. -/
noncomputable def hiddenGate (N : OneLayerNet w) (i : Fin w) : Gate :=
  fun x ↦ outputBit (N.preact i x)

/-- The threshold gate `(p, q) ↦ [c + u₀ p + u₁ q > 0]` that the output applies to the two hidden
bits. -/
noncomputable def outputGate (N : OneLayerNet 2) : Gate :=
  fun p ↦ outputBit (affine (N.outWeight 0) (N.outWeight 1) N.outBias p)

/-- A hidden gate is a threshold gate. -/
theorem hiddenGate_isThresholdGate (N : OneLayerNet w) (i : Fin w) :
    IsThresholdGate (N.hiddenGate i) :=
  ⟨_, _, _, fun x ↦ by rw [hiddenGate, N.preact_eq_affine]⟩

/-- The output gate is a threshold gate. -/
theorem outputGate_isThresholdGate (N : OneLayerNet 2) : IsThresholdGate N.outputGate :=
  ⟨_, _, _, fun _ ↦ rfl⟩

/-- **A Heaviside network of width two computes `f(h₀(x), h₁(x))`**, where `h₀`, `h₁` are its
hidden gates and `f` its output gate. -/
theorem outputBit_logit_heaviside (N : OneLayerNet 2) (x : Input) :
    outputBit (N.logit heaviside Finset.univ x) =
      N.outputGate ![N.hiddenGate 0 x, N.hiddenGate 1 x] := by
  simp only [logit, contribution, Fin.sum_univ_two, heaviside_eq_bitValue, outputGate,
    hiddenGate, affine, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  ring

/-- The network with the same hidden layer and the output weights `u₀`, `u₁` and output bias
`c`. -/
def withOutput (N : OneLayerNet 2) (u₀ u₁ c : ℝ) : OneLayerNet 2 :=
  { N with outWeight := ![u₀, u₁], outBias := c }

/-- Changing the output layer does not change the hidden gates. -/
@[simp] theorem hiddenGate_withOutput (N : OneLayerNet 2) (u₀ u₁ c : ℝ) (i : Fin 2) :
    (N.withOutput u₀ u₁ c).hiddenGate i = N.hiddenGate i := rfl

/-- Putting back a network's own output layer gives the network. -/
theorem withOutput_self (N : OneLayerNet 2) :
    N.withOutput (N.outWeight 0) (N.outWeight 1) N.outBias = N := by
  cases N with
  | mk a b u c =>
    simp only [withOutput, mk.injEq, true_and, and_true]
    funext i
    fin_cases i <;> rfl

/-- **The exact description of Heaviside XOR networks of width two.** A hidden layer of two
Heaviside neurons can be completed by some output layer to a perfect XOR network exactly when its
two hidden gates isolate two distinct corners on the same diagonal. -/
theorem heaviside_xor_completable_iff (N : OneLayerNet 2) :
    (∃ u₀ u₁ c, (N.withOutput u₀ u₁ c).Perfect heaviside Finset.univ xorGate) ↔
      ∃ x₀ x₁, x₀ ≠ x₁ ∧ xorGate x₀ = xorGate x₁ ∧ IsolatesCorner (N.hiddenGate 0) x₀ ∧
        IsolatesCorner (N.hiddenGate 1) x₁ := by
  rw [← xor_decomposition_iff (N.hiddenGate_isThresholdGate 0).not_xorLike
    (N.hiddenGate_isThresholdGate 1).not_xorLike]
  constructor
  · rintro ⟨u₀, u₁, c, hp⟩
    refine ⟨(N.withOutput u₀ u₁ c).outputGate,
      (outputGate_isThresholdGate _).not_xorLike, fun x ↦ ?_⟩
    rw [← hiddenGate_withOutput N u₀ u₁ c 0, ← hiddenGate_withOutput N u₀ u₁ c 1,
      ← outputBit_logit_heaviside, hp x]
  · rintro ⟨f, hf, hfx⟩
    obtain ⟨u₀, u₁, c, hfeq⟩ := isThresholdGate_of_not_xorLike hf
    refine ⟨u₀, u₁, c, fun x ↦ ?_⟩
    rw [outputBit_logit_heaviside, hiddenGate_withOutput, hiddenGate_withOutput, ← hfx x,
      hfeq]
    rfl

end OneLayerNet

/-- **Sanity check: the hypotheses hold.** The perfect Heaviside network `xorStepNet` has hidden
gates that isolate two distinct corners on one diagonal. -/
theorem xorStepNet_isolates_corners :
    ∃ x₀ x₁, x₀ ≠ x₁ ∧ xorGate x₀ = xorGate x₁ ∧
      IsolatesCorner (xorStepNet.hiddenGate 0) x₀ ∧ IsolatesCorner (xorStepNet.hiddenGate 1) x₁ :=
  (xorStepNet.heaviside_xor_completable_iff).1
    ⟨_, _, _, by rw [OneLayerNet.withOutput_self]; exact xorStepNet_perfect⟩

end BooleanCircuits
