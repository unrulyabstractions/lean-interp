import LeanInterp.ConstructiveAbstraction.Linear.Basic
import LeanInterp.ConstructiveAbstraction.Linear.Theorem2
import LeanInterp.ConstructiveAbstraction.Linear.Theorem3

/-!
# The linear case (Zhu, Garrido Mejia and Janzing, Section 5)

The micro model is linear, `x = A x + n`, and the aggregation is a linear map `P`. We look for a
linear macro noise `q(x, n)` such that the macro state `x̄ = P x` and the macro noise `n̄ = q(x, n)`
satisfy a linear macro model `x̄ = Ā x̄ + n̄` (Equation 1).

* **Proposition 1.** The macro noise must be `q(x, n) = (P A - Ā P) x + P n` (Equation 3).
  We read Equation (1) as the structural macro equation, holding for every `(x, n)` (the linear
  instance of Equation 4). Then the form of `q` is forced (`macroEquation_iff`). The paper derives
  it through the kernel condition of Equation (2). We prove that Equation (2) holds exactly when
  `P (A x + n) = B (P x) + C q(x, n)` for some linear maps `B`, `C`, and that `C` is then
  invertible when `P` is onto (`kernelCondition_iff_exists`, `noiseCoefficient_bijective`).
  Equation (2) together with Equation (1) at solutions only does not force the form of `q`
  (`proposition1_needs_structural_reading`).
* **Theorem 2.** With this `q`, every implementation of a macro intervention has the macro effect
  predicted by the macro model. As for Theorem 4, the proof needs the intervened macro equation to
  have at most one solution. For shift interventions this holds when `I - Ā` is injective, and the
  macro effect is `(I - Ā) x̄ = q(s(n), n) + c̄` (`theorem2_shift`). Without macro uniqueness
  the conclusion fails, already for a linear model (`Theorem2Counterexample`).
* **Theorem 3.** Under Assumption 4, every macro shift has an implementation that is a micro shift.
  We prove it under the literal reading (all `2 k̄` rows independent, `theorem3`) and under a
  weaker reading (the two row spaces meet only in zero, `theorem3_of_disjoint`). Assumption 3
  (`k ≥ 2 k̄`) is not needed: it follows from the literal Assumption 4
  (`assumption4_implies_assumption3`).
* **Remark 2.** Theorems 2 and 3 make the linear macro model a well-defined macro causal model
  for the class of shift interventions (`remark2`).

We work with linear maps over any field `K`. The paper uses `ℝ`, matrices, `k = dim X` and
`k̄ = dim X̄`. A matrix `P ∈ ℝ^{k̄ × k}` of full rank `k̄` is a linear map that is onto. The micro
noise lives in the micro state space and the macro noise in the macro state space, as in the
paper.

The formalization is split into three files.

* `Linear/Basic.lean`: the linear model, the macro noise and Proposition 1.
* `Linear/Theorem2.lean`: solutions of the linear model and Theorem 2.
* `Linear/Theorem3.lean`: Theorem 3 and Remark 2.

## Main declarations

* `linearSCM`: the linear SCM `x = A x + n`.
* `canonicalNoise`, `macroNoise`: Equation (3).
* `macroEquation_iff`: Proposition 1.
* `KernelCondition`, `kernelCondition_iff_exists`, `noiseCoefficient_bijective`,
  `kernelCondition_canonicalNoise`: Equation (2) and the proof of Proposition 1.
* `scaledAlternativeNoise`, `proposition1_needs_structural_reading`: Equation (2) alone does not
  force Equation (3).
* `linear_factorization`, `theorem2`, `theorem2_wellDefined`, `theorem2_shift`: Theorem 2.
* `Theorem2Counterexample.theorem2_needs_macro_uniqueness`: Theorem 2 fails without macro
  uniqueness.
* `isImplementation_shift_iff`: Equations (9) and (10).
* `theorem3`, `theorem3_of_disjoint`, `assumption4_implies_assumption3`: Theorem 3.
* `remark2`: Remark 2.
-/
