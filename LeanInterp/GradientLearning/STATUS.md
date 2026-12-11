# Status: gradient-based learning

Two papers, one folder.

* **FST**: Fong, Spivak and Tuyéras, *Backprop as Functor* (arXiv:1711.10455).
* **Cruttwell**: Cruttwell, Gavranović, Ghani, Wilson and Zanasi, *Categorical Foundations of
  Gradient-Based Learning* (arXiv:2103.01931).

No `sorry`, no new axiom. Names live in `LeanInterp.GradientLearning`. Status words: **proved**,
**counterexample**, **sanity check**, **open**.

## Hypotheses we add

* Morphisms of `Para` are smooth (`ContDiff ℝ ∞`) maps between finite-dimensional real inner
  product spaces (`Euclid`), where FST ask for differentiable maps.
* `Para` is quotiented by **isometric** reparametrisation (`ParaMap.Equiv`). FST use a
  differentiable bijection. That relation does not give a functor (`not_learner_equiv_of_rescaling`).
* The error function is an `ErrorFn`: differentiable, and the gradient in the first argument is
  a bijection in the second, as FST need for the request. Monoidality needs `ErrorFn.Additive`.
* The Mathlib `Functor.Monoidal` packaging of the gradient-descent functor is open. We state
  monoidality on representatives (`learner_tensor`, `learner_swap`).

## FST

| Item | Lean name | File | Status |
|---|---|---|---|
| Learner `(P, I, U, r)`, equivalence of learners | `Learner`, `Learner.Equiv` | `Learner.lean` | proved |
| Series composition, identity, tensor (Section II a to c) | `Learner.comp`, `Learner.id`, `Learner.tensor`, `Learner.comp_congr`, `Learner.tensor_congr` | `Learner.lean` | proved |
| Category `Learn` (Prop. II.4) | `Learn`, `Learn.instCategory` | `LearnCategory.lean` | proved |
| `Learn` is symmetric monoidal (Prop. II.4) | `Learn.instMonoidalCategory`, `Learn.instSymmetricCategory` | `LearnMonoidal.lean`, `LearnSymmetric.lean` | proved |
| Category `Para` (Def. III.1), reparametrisation laws | `ParaMap`, `ParaMap.id_comp_equiv`, `ParaMap.comp_id_equiv`, `ParaMap.comp_assoc_equiv`, `EuclidPara.instCategory` | `Para.lean`, `ParaCategory.lean` | proved |
| Gradient-descent learner of a parametrised map (Thm. III.2) | `ParaMap.learner` | `GradientDescent.lean` | defined |
| **Backpropagation**: update and request of a composite | `ParaMap.update_comp`, `ParaMap.request_comp` | `GradientDescent.lean` | proved |
| **Gradient descent preserves composition** | `ParaMap.learner_comp`, `EuclidPara.gradientDescent_map_comp` | `GradientDescent.lean`, `GradientDescentFunctor.lean` | proved |
| Preserves identities and respects equivalence | `ParaMap.learner_id`, `ParaMap.learner_equiv` | `GradientDescentRespects.lean` | proved |
| **The functor** `Para → Learn` (Thm. III.2) | `EuclidPara.gradientDescent` | `GradientDescentFunctor.lean` | proved |
| Monoidality: tensor and swap | `ParaMap.learner_tensor`, `ParaMap.learner_swap` | `GradientDescentTensor.lean` | proved on representatives; packaging as a monoidal functor open |
| Quadratic and inner-product error (Example III.4, Remark V.2) | `ErrorFn.quadratic`, `ErrorFn.innerProduct`, `ErrorFn.quadratic_additive`, `ErrorFn.innerProduct_additive` | `ErrorFn.lean`, `ErrorFnAdditive.lean` | sanity check |
| One-weight network (Example V.3) | `ParaMap.scalarMul_update`, `ParaMap.scalarMul_request`, `ParaMap.scalarMul_comp_update` | `GradientDescentExamples.lean` | sanity check |
| The paper's equivalence of parametrised maps does not give a functor (Cruttwell, Sec. 6) | `ParaMap.not_learner_equiv_of_rescaling` | `GradientDescentCounterexample.lean` | counterexample |
| Layers and networks as `Para` (Sec. IV, Prop. IV.2) | `layerMap`, `NNet`, `NNet.paraMap`, `NNet.paraMap_append` | `NeuralNet.lean` | proved |
| A concatenated network trains as the composite | `NNet.learner_append` | `NeuralNet.lean` | proved |
| The functor is faithful and injective on objects (Thm. III.2) | none | none | open |
| Printed formulas of Section VI (indices, stray `σ`, `ε` in `r_A`) | none | none | open: not checked in Lean |

## Cruttwell

| Item | Lean name | File | Status |
|---|---|---|---|
| Smooth maps form a cartesian category | `Euclid` as `SmoothCat`, `SmoothCat.instCartesianMonoidalCategory` | `Smooth.lean` | proved |
| `Para(C)`, composition and reparametrisation (Def. 2.1, 2.3) | `ParaCell`, `ParaCell.comp_assoc`, `ParaCell.id_comp`, `ParaCell.comp_id`, `ParaCell.reparam_comp` | `ParaCell.lean` | proved up to isomorphism of parameters; no bicategory instance |
| `Lens(C)` is a category (Def. 2.4) | `Lens`, `Lens.instCategory` | `Lens.lean` | proved |
| `Lens(C)` is monoidal | `Lens.instMonoidalCategory` | `LensMonoidal.lean` | proved; symmetry open |
| Reverse derivative axioms RD.1 to RD.5 | `ReverseDerivativeCore`, `ReverseDerivative`, `reverse_add`, `reverse_zero`, `reverse_fst`, `reverse_snd`, `reverse_lift`, `reverse_toUnit`, `reverse_id`, `reverse_comp` | `CRDC.lean`, `SmoothCRDC.lean` | proved for smooth maps |
| RD.6, RD.7 | none | none | open |
| `R : C → Lens(C)` (Prop. 2.7) | `ReverseDerivativeCore.functor`, `rLens` | `CRDC.lean`, `SmoothCRDC.lean` | proved |
| `Para(R)` (Eq. 8) | `paraR` | `ParaLens.lean` | defined |
| Learning rate and update lenses (Def. 3.8 to 3.11) | `rateLens`, `updateLens` | `ParaLens.lean` | defined |
| Put map of supervised learning (Example 4.1) | `reparam_put`, `supervisedPut` | `ParaLens.lean` | partial: the update-lens step is proved, the full composite is not |
| Reverse derivatives of quadratic error and dot product (Examples 3.4, 3.7) | `quadraticError_reverse`, `dotProduct_reverse` | `QuadraticErrorCheck.lean` | proved |
| Momentum (Ex. 3.15), deep dreaming (Ex. 4.5) | none | none | open |
| FST functor equals `Para(R)` followed by a translation | none | none | open |

## Paper errors

* Cruttwell Example 3.4 prints `R[e](b_t, b_p, α) = α (b_p − b_t, b_t − b_p)`. The components are
  swapped: `quadraticError_reverse` proves `α (b_t − b_p, b_p − b_t)`, and
  `quadraticError_reverse_ne_printed` gives a witness. Example 4.1 uses the correct sign.
  See `docs/FINDINGS.md`.

## Shared code and bridges

`Euclid.lean` is shared by both halves. `ParaFn.lean` records the composition of Definition III.1
on plain types. `Bridges/GradientLearningTransformer.lean` shows that the forward pass of a
`ResidualLM` is a composite of parametrised layers (`ParametrisedLM.stage_eq_chainFn`); it does
not prove that the layers are smooth, so the training theorem is not instantiated there.
