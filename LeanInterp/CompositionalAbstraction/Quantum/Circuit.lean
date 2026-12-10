import LeanInterp.CompositionalAbstraction.Quantum.FStochEmbedding

/-!
# Quantum circuit models (Lorenz and Tull, Example 58)

A **quantum circuit model** from classical inputs `X` to classical outputs `Y` encodes the input
into a quantum system `H` with an encoder `E`, applies a unitary circuit `U` on `H`, and measures
with `N`. Its overall channel `N ∘ U ∘ E` is a classical channel, so a stochastic matrix
(`circuit_prob_nonneg`, `circuit_sum_prob`).

In practice the unitary `U` is implemented by lower-level gates, such as `V`, `W` and `T` in the
paper's figure. Running the gates one after another has the same meaning as running `U` when
`U = T W V` (`circuit_eq_gates`). This is the equation that makes the implementation a strict
component-level abstraction: each high-level box means exactly what its lower-level diagram
means. We prove the equation for sequential gates. We do not build the paper's four-qubit
figure, whose gates also act side by side on chosen qubits.

## Main declarations

* `QC.unitaryGate_mul`, `QC.unitaryGate_one`: unitary gates compose by multiplying matrices.
* `QC.circuit`: the circuit model `N ∘ U ∘ E`.
* `QC.circuit_eq_gates`: implementing `U` by gates does not change the circuit.
-/

namespace CompositionalAbstraction.Quantum

open CategoryTheory
open scoped ComplexOrder

namespace QC

variable {n X Y : Type} [Fintype n] [DecidableEq n] [Fintype X] [DecidableEq X] [Fintype Y]
  [DecidableEq Y]

/-- The matrix of a unitary gate is its Kraus superoperator, with the trivial classical label
added. -/
theorem unitaryGate_mat (G : Matrix.unitaryGroup n ℂ) :
    (unitaryGate G).mat =
      (Superop.kraus (G : Matrix n n ℂ)).submatrix (Equiv.punitProd _) (Equiv.punitProd _) :=
  rfl

/-- **Gates in sequence**: applying `V` and then `U` is applying the product `U V`. -/
theorem unitaryGate_mul (U V : Matrix.unitaryGroup n ℂ) :
    unitaryGate (U * V) = unitaryGate V ≫ unitaryGate U := by
  ext1
  rw [comp_mat, unitaryGate_mat, unitaryGate_mat, unitaryGate_mat, Matrix.submatrix_mul_equiv,
    Superop.kraus_mul]
  rfl

/-- The identity gate does nothing. -/
theorem unitaryGate_one : unitaryGate (1 : Matrix.unitaryGroup n ℂ) = 𝟙 (ofQuantum n) := by
  ext1
  rw [id_mat, unitaryGate_mat, OneMemClass.coe_one, Superop.kraus_one,
    Matrix.submatrix_one_equiv]

/-- **A quantum circuit model** (Example 58): encode with `E`, apply the unitary `U`, and
measure with `N`. -/
def circuit (E : ofClassical X ⟶ ofQuantum n) (U : Matrix.unitaryGroup n ℂ)
    (N : ofQuantum n ⟶ ofClassical Y) : ofClassical X ⟶ ofClassical Y :=
  E ≫ unitaryGate U ≫ N

/-- The outputs of a circuit have nonnegative probabilities. -/
theorem circuit_prob_nonneg (E : ofClassical X ⟶ ofQuantum n) (U : Matrix.unitaryGroup n ℂ)
    (N : ofQuantum n ⟶ ofClassical Y) (x : X) (y : Y) : 0 ≤ prob (circuit E U N) x y :=
  prob_nonneg _ x y

/-- The output probabilities of a circuit add up to one. -/
theorem circuit_sum_prob (E : ofClassical X ⟶ ofQuantum n) (U : Matrix.unitaryGroup n ℂ)
    (N : ofQuantum n ⟶ ofClassical Y) (x : X) : ∑ y, prob (circuit E U N) x y = 1 :=
  sum_prob _ x

/-- **Example 58, implementation by gates.** If the unitary is the product `T W V` of three
gates, running the gates one after another gives the same circuit. -/
theorem circuit_eq_gates (E : ofClassical X ⟶ ofQuantum n) (U V W T : Matrix.unitaryGroup n ℂ)
    (N : ofQuantum n ⟶ ofClassical Y) (hU : U = T * W * V) :
    circuit E U N = E ≫ unitaryGate V ≫ unitaryGate W ≫ unitaryGate T ≫ N := by
  rw [circuit, hU, unitaryGate_mul, unitaryGate_mul, Category.assoc, Category.assoc]

/-- **Sanity check for `circuit_eq_gates`** with arbitrary gates: a circuit whose unitary is a
product `T W V` runs as the three gates in sequence. -/
theorem circuit_product_gates (E : ofClassical X ⟶ ofQuantum n) (V W T : Matrix.unitaryGroup n ℂ)
    (N : ofQuantum n ⟶ ofClassical Y) :
    circuit E (T * W * V) N = E ≫ unitaryGate V ≫ unitaryGate W ≫ unitaryGate T ≫ N :=
  circuit_eq_gates E _ V W T N rfl

/-- Encoding in a basis, doing nothing, and measuring in the same basis is the identity
channel. -/
theorem circuit_basis : circuit prepareBasis 1 measureBasis = 𝟙 (ofClassical n) := by
  rw [circuit, unitaryGate_one, Category.id_comp, prepareBasis_comp_measureBasis]

/-- **A second check of `circuit_eq_gates`.** The hypothesis `U = T W V` holds with `V = G`,
`W = G⁻¹` and `T = 1` for every unitary `G`, so the gates `G`, `G⁻¹`, `1` implement the circuit
that encodes and measures in one basis. -/
theorem circuit_basis_gates (G : Matrix.unitaryGroup n ℂ) :
    prepareBasis ≫ unitaryGate G ≫ unitaryGate G⁻¹ ≫ unitaryGate 1 ≫ measureBasis =
      𝟙 (ofClassical n) := by
  rw [← circuit_eq_gates prepareBasis 1 G G⁻¹ 1 measureBasis (by simp), circuit_basis]

end QC

end CompositionalAbstraction.Quantum
