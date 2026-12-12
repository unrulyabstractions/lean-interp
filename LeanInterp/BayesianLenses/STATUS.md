# Status: Smithe, Bayesian lenses (arXiv:2212.12538, arXiv:2006.01631)

This folder formalizes the core of Toby St Clere Smithe, *Mathematical Foundations for a
Compositional Account of the Bayesian Brain* (DPhil thesis, Oxford 2023, arXiv:2212.12538), and of
the companion paper *Bayesian Updates Compose Optically* (arXiv:2006.01631), cited as "Smithe 2020".
Every result marked proved has a complete Lean proof. The files contain no placeholder proofs and no
new axioms.

All of it lives in `DStoch` (`Common/DStoch.lean`), the Kleisli category of `PMF`. A `PMF` has
countable support, so `DStoch` is slightly more general than the finitely-supported `Kl(D)` of the
thesis.

## How to read this formalization

Start with `Inversion.lean` (Bayesian inversion), then `Composition.lean` (the main theorem), then
`Lens.lean` (the lens categories) and `Games.lean` (the relative-entropy loss). `Examples.lean` is a
noisy channel on `Bool`.

## Encoding choices

* **Inversion as the product rule.** A Bayesian inversion of `c : X ⟶ Y` at the prior `π` is a
  channel `c'` with `π(x) c(y | x) = (c ∘ π)(y) c'(x | y)` for all `x, y` (thesis Equation (4.5),
  Smithe 2020 Equation (8)). `isInversion_iff_joint` shows this is the equality of two joint states.
* **Every channel has an inversion.** The thesis assumes `c ∘ π` has full support (Remark 4.1.22).
  We drop that: the canonical inversion returns the prior at an observation of probability zero.
  So `DStoch` admits inversion with respect to every prior.
* **Lenses as pairs of maps, not optics.** The thesis defines `BayesLens` as the Grothendieck
  lenses of the state-indexed category `Stat` (Definition 4.3.8, Proposition 4.2.23), and Smithe 2020
  as profunctor optics. We formalize the Grothendieck form directly, with `PMF X` as the states. We
  do not formalize the coend or Yoneda translation to optics.
* **Almost-equality is a relation, not a quotient.** We keep the chosen inversion in the lens and
  state functoriality up to strong equivalence, as in the thesis's "almost sure section".

## Thesis, Chapter 4 (compositional structure of Bayesian inference)

| Item | Lean name | File | Status |
|---|---|---|---|
| Def. 4.1.21 / Smithe 2020 Def. 2.3: Bayesian inversion | `IsInversion` | `Inversion.lean` | proved (defined) |
| Eq. (4.2)–(4.3): Bayes' formula for the canonical inversion | `bayesInverse`, `bayesInverse_apply` | `Inversion.lean` | proved |
| Every channel admits inversion at every prior | `isInversion_bayesInverse` | `Inversion.lean` | proved |
| Eq. (4.5) as equality of joint states | `jointState`, `jointState_apply`, `isInversion_iff_joint` | `Inversion.lean` | proved |
| Remark 2.1 (Smithe 2020): the Bayesian update | `bayesUpdate` | `Inversion.lean` | defined |
| Def. 4.1.25: almost-equality (equivalence relation) | `AlmostEq`, `AlmostEq.refl`, `.symm`, `.trans` | `Inversion.lean` | proved |
| Prop. 4.1.29: Bayesian inverses are almost-equal | `IsInversion.almostEq` | `Inversion.lean` | proved |
| Prop. 4.1.26: composition preserves almost-equality | `AlmostEq` is pointwise, so `f ∘ c` follows by `congrArg` | | not stated separately (immediate) |
| (our addition) inverting a function conditions the prior on its fibre | `bayesInverse_ofFun_apply`, `support_bayesInverse_ofFun`, `tsum_bayesInverse_ofFun` | `Deterministic.lean` | proved |
| Def. 4.2.23: Grothendieck lenses; Def. 4.3.2 and 4.3.8: state-dependent lenses | `StatObj`, `StatLens`, the `Category` instance | `Lens.lean` | proved (category laws) |
| Def. 4.3.13: exact Bayesian lens | `ExactLens` | `Lens.lean` | defined; requires the product rule at every prior, as Smithe 2020 Def. 5.1 does (in `DStoch`, `c ∘ π` always has nonempty support), where the thesis requires it only for full-support `c ∘ π` |
| **Theorem 4.3.14 / Smithe 2020 Theorem 5.2: Bayesian updates compose optically** | `IsInversion.comp`, `bayes_updates_compose`, `bayesInverse_comp`, `bayesUpdate_comp` | `Composition.lean` | proved |
| Theorem 4.3.14, closure of exact lenses under lens composition | `ExactLens.comp`, the `Category BayesObj` instance | `Lens.lean` | proved |
| The identity channel is its own inversion | `IsInversion.id` | `Composition.lean` | proved |
| Cor. 4.3.15, Rem. 4.3.16: almost sure section `C† → BayesLens`, landing in the exact lenses `BayesObj` (there is no functor `BayesObj ⥤ StatObj`) | `ExactLens.canonical`, `ExactLens.canonical_comp`, `ExactLens.canonical_id`, `ExactLens.forget`, `ExactLens.forget_full` | `Lens.lean` | proved |
| Rem. 4.3.16: strong equivalence; same forward channel implies it | `ExactLens.StronglyEquiv`, `ExactLens.stronglyEquiv_of_fwd_eq` | `Lens.lean` | proved |
| Rem. 4.3.17: in finite support, inversions are equal over the support | `IsInversion.almostEq` (the equality is on the support) | `Inversion.lean` | proved |

## Thesis, Chapter 5 (statistical games), the relative-entropy case

| Item | Lean name | File | Status |
|---|---|---|---|
| Variant of Def. 5.3.20 and Prop. 5.3.22: loss of an approximate inversion `E_y KL(c†_π(y) ‖ b(y))`. The thesis uses the reverse direction `KL(b(y) ‖ c†_π(y))`, per observation; ours is averaged over `y ∼ c ∘ π` and has the exact posterior first | `inferenceLoss`, `posteriorLoss` | `Games.lean` | defined, on finite types; not the thesis's loss (reverse KL) |
| Gibbs' inequality for the loss | `inferenceLoss_nonneg` | `Games.lean` | proved, assuming `b` has full support (our hypothesis, needed by `klDiv`) |
| The loss is zero at an exact inversion | `inferenceLoss_eq_zero_of_isInversion`, `inferenceLoss_eq_zero_of_almostEq` | `Games.lean` | proved |
| The loss is zero only at the exact inversion, up to almost-equality | `inferenceLoss_eq_zero_iff`, `almostEq_of_inferenceLoss_eq_zero` | `Games.lean` | proved, `b` of full support |
| Sec. 5.1: chain rule for relative entropy when the marginals agree: the loss is the KL divergence of the true joint from the approximate joint | `trueJoint`, `approxJoint`, `inferenceLoss_eq_klDiv_joint` | `Games.lean` | proved |
| Our conjecture, in the spirit of Sec. 5.1 (which proves the chain rule as an equality only for copy-composition): the loss of a composite is bounded by the sum of the losses | `ChainRuleBound`, `chainRuleBound_of_ne_zero`, `klDiv_triple`, `not_chainRuleBound_flip`, `chainRuleBound_ignoreObservation` (sanity: positive loss) | `Games.lean`, `ChainRule.lean` | proved for inversions `b₁`, `b₂` of full support (chain rule on the triple `(x, y, z)` plus data processing, from `KLChain`); false without full support (counterexample: identity channels, fair prior, `b₁` flips, `b₂` noisy) |

### Sanity instances

| Statement | Lean name | File |
|---|---|---|
| Two distinct inversions exist, so almost-equality cannot be improved to equality | `not_unique_example` | `Composition.lean` |
| Noisy channel on `Bool` with a fair prior: posterior is `3/4`, not the prior | `noisy_posterior`, `noisy_posterior_ne_prior` | `Examples.lean` |
| Theorem 4.3.14 on `noisy ≫ noisy`, equal at every observation | `noisy_comp_two_step` | `Examples.lean` |
| The loss is zero at the exact inversion and positive at a wrong one of full support | `noisy_exact_loss`, `ignoreObservation_loss_pos` | `Examples.lean` |

## Not formalized

| Item | Reason |
|---|---|
| Thesis Ch. 2 and 3 (basic category theory, algebraic connectomics, circuits, polynomial functors) | Background and neuroscience-specific constructions. Out of scope. |
| Sec. 4.1.3–4.1.5 (density functions, s-finite kernels, quasi-Borel spaces) | Measure-theoretic settings. `DStoch` is the discrete case, which Smithe 2020 proves directly (Section 5.1). Out of scope. |
| Sec. 4.2 (general indexed categories, the Grothendieck construction) | We use only the one instance `Stat`, defined by hand. Out of scope. |
| Smithe 2020 Def. 4.3, Prop. 4.2, Def. 4.7: optic form via coends and the Yoneda embedding; mixed lenses | The Grothendieck form (above) is the thesis's own Definition 4.3.8. Not formalized. |
| Prop. 4.3.11, Rem. 4.3.18: the monoidal structure of `BayesLens`, and non-monoidality of `†` | Not formalized. |
| Def. 4.3.19, Prop. 4.3.20 (Smithe 2020 Sec. 6): lens laws (GetPut and others) | Not formalized. |
| Ch. 5 except the relative-entropy case above: monoidal and coparameterized games, copy-composition, lax sections, maximum likelihood, free energy, Laplace approximation | Needs fibrations of games, bicategories and Gaussian channels. Not formalized. |
| Ch. 6 (open dynamical systems, coalgebra, cilia) | Different subject (dynamics, polynomial functors). Out of scope. |
| Ch. 7 (approximate inference doctrines, predictive coding, Hebb–Laplace) | Builds on Ch. 5 and Gaussian channels. Out of scope. |
| Ch. 8, Appendix A | Future directions and multicategory background. Out of scope. |

## Shared code and bridges

This folder imports `Common/DStoch.lean` and `Common/Information.lean` only. The bridges are in
`Bridges/BayesianLensesLorenzTull.lean`, `Bridges/BayesianLensesTextMagnitude.lean` and
`Bridges/BayesianLensesHomogenization.lean`, listed in `Bridges/STATUS.md`. The comparison with
`ValueIterationOptics` is an analogy (listed there).
