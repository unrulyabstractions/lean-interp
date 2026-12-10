# Status: D'Acunto, Di Lorenzo and Barbarossa, Networks of Causal Abstractions (arXiv:2509.25236)

The Lean files contain no placeholder proofs and no new axioms. Results we could not prove are named
`def … : Prop` statements with docstrings, listed below as **stated-open**.

## How to read

Start with the root module `LeanInterp/AbstractionNetworks.lean`, which lists the files in reading
order. Each file opens with a module docstring that names the paper sections, the idea and the main
declarations. Every declaration has a docstring that cites the paper's numbering.

The files, in order:

1. `GaussianMixture.lean`: Gaussian mixtures by their parameters (Section 4).
2. `MCM.lean`: mixture causal models and their category-theoretic form (Sections 3 and 6.1).
3. `CLCA.lean`: constructive linear causal abstraction, Stiefel matrices, Lemmas 6 and 22,
   Corollary 24.
4. `NetworkSheaf.lean`: network sheaves with real stalks in general (Section 6.3).
5. `CAN.lean`: the causal abstraction network as a network sheaf (Sections 6.1 to 6.5).
6. `Examples.lean`: small networks with explicit matrices and the counterexamples to
   Theorems 16 and 17.
7. `Diffusion.lean`: linear diffusion, the step-size criterion and Theorem 25 (Sections 6.5, 6.6).
8. `CK.lean`: diffusion of causal knowledge as probability measures, Lemma 18, Theorems 19, 20.
9. `Smoothness.lean`: Sections 6.7 and 6.8.
10. `Learning.lean`: the problem statement of Section 7.
11. `Bridge.lean`: the bridge from CLCA to Zhu et al.'s linear constructive abstraction.
12. `Sanity.lean`: the hypotheses of the main theorems hold in non-degenerate examples.

Two levels appear throughout. The **vector level** works with the means: vectors in
`ℝ^{d_i}` at each node and the linear sheaf Laplacian. The **measure level** works with the
causal knowledge itself: probability measures at each node, mixed by convex combinations. The
paper states Theorems 19 and 20 at the measure level and proves them through the vector level.
We keep the two apart, because some statements hold at one level and fail at the other.

## Paper items

Status values: **proved**, **stated-open** (a named `Prop`, not proved), **counterexample** (the
paper's statement is false and the Lean file proves its negation or a refuting instance),
**sanity** (an instance showing hypotheses hold), **out of scope** (with the reason).

### Section 3, 4 and 6.1: mixture causal models and CLCA

| Paper | Lean name | File | Status |
|---|---|---|---|
| Eqs. (3), (4), (5): mixture, mean, covariance | `GaussianMixture`, `GaussianMixture.mean`, `GaussianMixture.covariance`, `covariance_posSemidef` | `GaussianMixture.lean` | defined by parameters; covariance PSD proved |
| Eq. (78): moments of a pushforward | `GaussianMixture.mean_map`, `GaussianMixture.covariance_map` | `GaussianMixture.lean` | proved |
| Def. 1 (MCM) | `MixtureCausalModel`, `activationLaw`, `configModel`, `mixingFunction` | `MCM.lean` | defined |
| Eq. (6): mixing function solves the configuration's equations | `mixingFunction_spec`, `eq_mixingFunction` | `MCM.lean` | proved |
| Eq. (9): endogenous law | `MixtureCausalModel.endogenousLaw`, `endogenousLaw_isProbability` | `MCM.lean` | proved |
| Eq. (7), the category `CSprob` | `ProbabilityMeasure.cc`, `AffineProbMap`, `CSprob` | `MCM.lean` | defined |
| Def. 2 (categorical MCM) | `MixtureFamily.pushMixture`, `pushMixture_cc`, `toHom`, `toFunctor`, `MixtureCausalModel.toMixtureFamily_pushMixture` | `MCM.lean` | defined; affinity proved |
| Def. 4, Eq. (10): category of MCMs | `MCMCategory`, `MCMCategory.square` | `MCM.lean` | defined; naturality square proved |
| Remark 3 | none | | out of scope: an informal remark on indexing |
| Eq. (1), SEP: Stiefel embeddings | `IsStiefel`, `IsStiefel.mul`, `IsStiefel.one`, `IsStiefel.le`, `IsStiefel.transpose_mulVec_mulVec` | `CLCA.lean` | defined, basic facts proved |
| CLCA (Sec. 4) | `CLCA`, `CLCA.structureMatrix`, `CLCA.abstract_apply`, `CLCA.AbstractsMixture` | `CLCA.lean` | defined |
| Remark 5 | none | | out of scope: describes possible generalizations |
| Lemma 6, Eq. (60) | `CLCA.comp`, `comp_abstract`, `comp_structure`, `comp_isStiefel`, `AbstractsMixture.comp` | `CLCA.lean` | proved |
| Defs. 7, 8 (abstraction and embedding functors) | none | | out of scope as functors: we give a network by its edges and their embeddings (`CausalAbstractionNetwork`); the functoriality along paths is what fails in the diamond |
| Defs. 9, 10, Remark 11 | `CausalAbstractionNetwork`, `CausalAbstractionNetwork.toSheaf`, `NetworkSheaf.graph` | `CAN.lean`, `NetworkSheaf.lean` | defined, in matrix form |

### Sections 6.2 to 6.4: network sheaf, Laplacian, consistency

| Paper | Lean name | File | Status |
|---|---|---|---|
| Def. 12 (network sheaf, vector level) | `NetworkSheaf`, `coboundary`, `globalSections`, `laplacian` | `NetworkSheaf.lean` | defined |
| Eq. (18): CAN restriction maps | `CausalAbstractionNetwork.toSheaf` | `CAN.lean` | defined |
| global sections = ker δ = ker L | `globalSections` (by definition ker δ), `ker_laplacian` | `NetworkSheaf.lean` | proved |
| L symmetric, PSD, `⟨x, Lx⟩ = ‖δx‖²` | `laplacian_isSymmetric`, `inner_laplacian_self`, `inner_laplacian_self_eq_sum`, `eigenvalues_nonneg` | `NetworkSheaf.lean` | proved |
| dim ker L = multiplicity of eigenvalue 0 | `finrank_globalSections_eq_card_zero_eigenvalues`, `exists_ne_zero_globalSection_iff` | `NetworkSheaf.lean` | proved |
| Eq. (16): `L = BBᵀ` in operator form | `NetworkSheaf.laplacian_apply` | `NetworkSheaf.lean` | proved |
| Eq. (25): `L = D - A` for a consistent CAN | `CausalAbstractionNetwork.laplacian_apply_of_consistent` | `CAN.lean` | proved |
| Eq. (27) (vector level) | `CausalAbstractionNetwork.mem_globalSections_iff` | `CAN.lean` | proved |
| Def. 13 (cosheaf) | `ckLaplacian` (the dual coboundary, Eq. 20, with transposed maps) | `CK.lean` | defined inside the Laplacian, not as a separate functor |
| Eqs. (19)–(22): coboundary, dual coboundary, CK Laplacian | `ckCoboundary`, `ckLaplacian`, `laplacian_univ` | `CK.lean` | defined; L preserves probability cochains (proved) |
| Remarks 14, 15 | none | | out of scope: informal remarks |
| Thm. 16, edge by edge | `CausalAbstractionNetwork.isConsistent_iff` | `CAN.lean` | proved |
| Thm. 16, the loop claim of its proof (Eq. 61) | `Examples.Diamond.composites_not_inverse` | `Examples.lean` | counterexample |
| Thm. 17, "reachable ⇒ m(µ₀) = h" | `Examples.Diamond.reachable_from_top`, `Examples.Diamond.finrank_globalSections_eq_zero` | `Examples.lean` | counterexample |
| Thm. 17, "m(µ₀) = h ⇒ reachable" | `Examples.Unreachable.not_reachable`, `Examples.Unreachable.finrank_globalSections_eq_one` | `Examples.lean` | counterexample |
| Thm. 17, corrected | `CausalAbstractionNetwork.finrank_globalSections_eq_dim_iff`, `NetworkSheaf.finrank_globalSections_eq_iff_frame` | `CAN.lean`, `NetworkSheaf.lean` | proved |
| dim ker L ≤ h | `NetworkSheaf.finrank_globalSections_le`, `CausalAbstractionNetwork.finrank_globalSections_le` | `NetworkSheaf.lean`, `CAN.lean` | proved |

### Section 6.5: diffusion of causal knowledge and global sections

| Paper | Lean name | File | Status |
|---|---|---|---|
| Eq. (27) (measure level) | `CausalAbstractionNetwork.IsGlobalSection` | `CK.lean` | defined |
| Eq. (28): the update | `ckStep`, `IsFixed` | `CK.lean` | defined |
| Lemma 18 with `λ_i < 1` | `lemma18`, `lemma18_of_isProbability` | `CK.lean` | proved |
| Lemma 18 at `λ_i = 1` | `TwoNodesCK.lemma18_fails_at_one`, `isFixed_of_update_one` | `CK.lean` | counterexample |
| Thm. 19, `Γ ⊆ Fix` | `isFixed_of_isGlobalSection`, `ckLaplacian_of_isGlobalSection` | `CK.lean` | proved |
| Thm. 19, `Fix ⊆ Γ` at `α_e = 1` | `TwoNodesCK.fixed_not_section`, `ckLaplacian_of_smooth` | `CK.lean` | counterexample |
| Thm. 19, `Fix ⊆ Γ` with `α_e < 1`, `λ_i < 1` | `Theorem19Converse` | `CK.lean` | stated-open |
| Thm. 20, `Fix ≠ ∅ ⇒ 0 < dim ker L` | `Theorem20Forward`, `not_theorem20Forward`, `Examples.Diamond.dirac_zero_isFixed`, `isGlobalSection_dirac_zero` | `CK.lean` | counterexample |
| Thm. 20 at the vector level | `CausalAbstractionNetwork.exists_ne_zero_globalSection_iff` with `finrank_globalSections_le` | `CAN.lean` | proved |
| Remark 21 (k components) | none | | not formalized |
| Lemma 22 | `charpoly_conj_stiefel` | `CLCA.lean` | proved |
| Ostrowski / Cauchy interlacing (cited for Eq. 2) | `CauchyInterlacing`, `Interlace` | `CLCA.lean` | stated-open: Mathlib has no Courant–Fischer theorem |
| Cor. 24, Eqs. (2), (31) | `Corollary24Statement`, `corollary24_of_cauchyInterlacing` | `CLCA.lean` | stated-open; reduction to `CauchyInterlacing` proved |

### Section 6.6: convergence

| Paper | Lean name | File | Status |
|---|---|---|---|
| Heat diffusion in the eigenbasis | `diffusionStep`, `diffusionStep_pow_eigenvector`, `diffusionStep_pow_apply`, `starProjection_ker_eq` | `Diffusion.lean` | proved |
| Convergence to the orthogonal projection onto ker L, under `γ λ_i < 2` | `tendsto_diffusion`, `tendsto_diffusion_of_largest`, `NetworkSheaf.tendsto_diffusion` | `Diffusion.lean` | proved |
| The step-size condition is necessary | `abs_lt_of_tendsto_diffusion`, `tendsto_diffusion_iff` | `Diffusion.lean` | proved |
| Eqs. (33), (34): mixing shares | `CausalAbstractionNetwork.MeanWeights` | `Diffusion.lean` | defined by Eq. (34); Eq. (33) not used |
| Eqs. (82)–(84): mean dynamics `µ(t+1) = Mµ(t)` | `CausalAbstractionNetwork.meanStep` | `Diffusion.lean` | defined |
| Global sections are fixed by M (corrected Eq. 91) | `meanStep_apply_of_mem` | `Diffusion.lean` | proved |
| M = I − γL for heat shares; fixed points = global sections | `heatWeights`, `meanStep_heatWeights`, `meanStep_heatWeights_eq_self_iff` | `Diffusion.lean` | proved |
| Thm. 25, means, heat shares | `meanStep_tendsto` | `Diffusion.lean` | proved (limit = orthogonal projection onto the global sections) |
| Thm. 25, means, general shares | `MeanDynamicsConverges` | `Diffusion.lean` | stated-open (convergence only) |
| Eq. (37): normalized Laplacian | `NetworkSheaf.degree`, `NetworkSheaf.normalizedLaplacian` | `Diffusion.lean` | defined |
| Eqs. (36), (91): limit means from ker L̃ | `PathOfThree.normalizedLaplacian_u`, `PathOfThree.u_not_mem`, `PathOfThree.u_not_fixed` | `Diffusion.lean` | counterexample |
| Thm. 25, covariances (Eq. 38) | none | | not formalized: the claim is built on the false Eq. (36) |
| Example 5 | `Examples.Example5.network`, `Examples.Example5.consistent`, `Examples.Example5.connected`, `Examples.Example5.finrank_globalSections`, `Examples.Example5.finrank_le_sanity` | `Examples.lean`, `Sanity.lean` | proved, with exact matrices |

### Sections 6.7 and 6.8

| Paper | Lean name | File | Status |
|---|---|---|---|
| "λ_i → 1: CK tends to be stationary" | `isFixed_of_update_one` | `CK.lean` | proved at `λ_i = 1` |
| "zeroing α_e and β for an edge amounts to removing that edge" | `removeEdges`, `CKParams.removeEdges`, `ckLaplacian_removeEdges` | `Smoothness.lean` | proved; zero assimilation weights suffice |
| Other remarks of Sec. 6.7 (α, β → 0 or 1 as limits, controller use) | none | | out of scope: qualitative |
| Eq. (41): smoothness functional | `Discrepancy`, `smoothness`, `smoothness_eq_zero_iff` | `Smoothness.lean` | defined; vanishing characterized |
| Remark 26, Eq. (42): global section ⇒ smooth | `smoothness_eq_zero_of_isGlobalSection` | `Smoothness.lean` | proved |
| Remark 26: smooth ⇏ global section | `TwoNodesCK.smooth_not_section` | `Smoothness.lean` | proved |

### Section 7

| Paper | Lean name | File | Status |
|---|---|---|---|
| Eq. (12): couplings `Π(w_i, w_j)` | `Coupling`, `productCoupling_mem` | `Learning.lean` | defined; non-empty |
| Problem (P1) and its reduction to local problems | `P1Feasible`, `p1_solution` | `Learning.lean` | proved |
| Compositionality used by the search (Sec. 7.1) | `pushforward_comp`, `CLCA.AbstractsMixture.comp`, `CLCA.comp_isStiefel` | `Learning.lean`, `CLCA.lean` | proved |
| Eq. (43) (W₂ between Gaussians), Eq. (44) (MPW₂), Problem (P2) | none | | out of scope: matrix square roots and optimal transport |
| Secs. 7.1, 7.2 (search, local solver), Secs. 8, 9 (experiments, finance) | none | | out of scope: algorithms and experiments |

### Teaching examples

| Example | Lean name | What it shows |
|---|---|---|
| Two nodes | `Examples.TwoNodes` | one-dimensional global sections (`finrank_globalSections_eq_one`) |
| Example 5, exact | `Examples.Example5` | one-dimensional global sections, below the smallest stalk dimension |
| Diamond | `Examples.Diamond` | consistent, connected, every node reachable, only the zero global section |
| Unreachable | `Examples.Unreachable` | maximal global sections with an unreachable node |
| Path of three | `PathOfThree` | kernel vectors of `L̃` that are neither sections nor fixed points |
| Reversed chain | `ReversedChain` | same Gaussian law, different interventions |

### Sanity theorems

| Main theorem | Sanity theorem |
|---|---|
| `tendsto_diffusion`, `NetworkSheaf.tendsto_diffusion` | `exists_step_size` |
| `meanStep_tendsto` | `Examples.TwoNodes.meanStep_tendsto_sanity` |
| `finrank_globalSections_eq_dim_iff` | `Examples.TwoNodes.finrank_globalSections_eq_one`, `Examples.Unreachable.finrank_globalSections_eq_one` |
| `CausalAbstractionNetwork.finrank_globalSections_le` | `Examples.Example5.finrank_le_sanity` |
| `isFixed_of_isGlobalSection`, `smoothness_eq_zero_of_isGlobalSection`, `lemma18_of_isProbability` | `TwoNodesCK.sectionCochain_sanity` |
| `ckLaplacian_removeEdges` | `ParallelEdges.removeEdges_sanity` |
| `CLCA.abstract_solution`, `CLCA.abstractsMixture_solution` | `BridgeSanity.keepFirst_sanity` |
| `PathOfThree.u_not_fixed` (Theorem 25's hypotheses hold) | `PathOfThree.consistent`, `PathOfThree.connected`, `PathOfThree.heatWeights_keep_pos` |
| `not_theorem20Forward` (Theorem 20's hypotheses hold) | `Examples.Diamond.consistent`, `Examples.Diamond.connected`, `Examples.Diamond.params` |

## Bridge theorems

* **MCM → Geiger et al.** Each configuration of an MCM is a Geiger `CausalModel`
  (`MixtureCausalModel.configModel`). It is recursive for the paper's parent order
  (`configModel_isRecursiveFor`), and the mixing function of Eq. (6) is Geiger's unique solution
  (`mixingFunction`, `mixingFunction_spec`, `eq_mixingFunction`).
* **MCM → Lorenz and Tull's `DStoch`.** A finite mixture family is a morphism of `DStoch`
  (`MixtureFamily.channel`), and pushing a mixture of distributions through the family is Kleisli
  composition with that channel (`MixtureFamily.bind_channel`).
* **CLCA → Zhu et al. (linear case).** With a Stiefel embedding, the abstraction `Vᵀ` is onto, the
  full-rank aggregation that Zhu et al. assume (`CLCA.abstract_surjective`). Under the structural
  condition `Vᵀ A = Ā Vᵀ`, Zhu's canonical macro noise is `Vᵀ n` (`CLCA.macroNoise_eq_abstract`).
  With `I − A`, `I − Ā` invertible, solving commutes with abstracting
  (`CLCA.abstract_solution`, via `isSolution_iff`), so the paper's CLCA holds on observational
  laws (`CLCA.abstractsMixture_solution`).
* **Where the notions differ.** The paper's CLCA constrains observational laws only. A chain
  `X₁ → X₂` and the reversed chain have the same Gaussian law, so the identity CLCA relates them
  (`ReversedChain.abstractsMixture`), but `do(X₁ = c)` gives different results
  (`ReversedChain.interventions_differ`) and the structural condition fails
  (`ReversedChain.not_structurallyCommutes`). So the paper's CLCA does not imply Zhu's structural
  macro model, nor a constructive abstraction in the sense of Geiger et al. or Lorenz and Tull,
  which both constrain interventions.
* **Not done.** We did not prove a theorem landing in Geiger et al.'s
  `CausalAbstraction.IsConstructiveAbstraction` or in Lorenz and Tull's constructive abstractions
  (`CompositionalAbstraction`). The faithful bridge from CLCA goes through Zhu's linear
  models above; the reversed chain shows that no bridge from the paper's observational CLCA alone
  can exist.

## Errors in the paper

1. **The loop claim in the proof of Theorem 16 (Eq. 61).** The proof says: "Let V′ij and V′′ij be
   the Stiefel embeddings obtained by composition along two paths from j to i … V′ijᵀ = V′′ijᵀ (by
   Lem. 6), V′ijᵀ V′′ij = V′′ijᵀ V′ij = Idj (by SEP)". Lemma 6 composes along one path; it does not
   make two paths agree. In the diamond both composites are Stiefel but `V′ᵀ V′′ = e₁ᵀ e₂ = 0`
   (`Examples.Diamond.composites_not_inverse`). Theorem 16 itself holds edge by edge
   (`isConsistent_iff`).
2. **Theorem 17, "⇐".** "L has null eigenvalue µ0 with multiplicity m(µ0) = h ⇐⇒ every MCMi is
   reachable from MCMN via an oriented path." In the diamond every node is reachable from the
   one-dimensional top node, yet `dim ker L = 0` (`Examples.Diamond.finrank_globalSections_eq_zero`).
3. **Theorem 17, "⇒".** In `Examples.Unreachable` the side node is not reachable from the coarsest
   node, yet `dim ker L = 1 = h` (`Examples.Unreachable.finrank_globalSections_eq_one`). The proof
   uses Lemma 28 to produce a Stiefel map between the side node and the coarsest node and assumes
   the network contains that relation; a network given by its edges need not. The corrected
   statement replaces reachability by compatible composite embeddings
   (`finrank_globalSections_eq_dim_iff`).
4. **Lemma 18 at λ_i = 1.** "Let χ ∈ Fix (ccλ (id, L)), with λ ∈ [0, 1]^N. Then, χ = L(χ)." With
   `λ_i = 1` the update is the identity, so every cochain is fixed
   (`TwoNodesCK.lemma18_fails_at_one`). It holds for `λ_i < 1` (`lemma18`).
5. **Theorem 19, "Fix ⊆ Γ".** "Fix (ccλ (id, L)) = Γ (G; E), with λ ∈ [0, 1]^N." With aggregation
   `α_e = 1`, the two-node cochain `(δ_{(0,1)}, δ_0)` is fixed for every `λ` but is not a global
   section (`TwoNodesCK.fixed_not_section`). The direction `Γ ⊆ Fix` holds
   (`isFixed_of_isGlobalSection`).
6. **Theorem 20, "⇒".** "Fix (ccλ (id, L)) ≠ ∅ ⇐⇒ 0 < dim (ker L) ≤ h." The Dirac cochain at the
   origin is a global section of every network (`isGlobalSection_dirac_zero`), hence fixed in every
   consistent network. On the diamond `dim ker L = 0` (`not_theorem20Forward`). The proof says
   "Since χ is a non-trivial global section", an assumption the statement does not make.
7. **Equation (33)** (a reading, not formalized). The formula for `a_ii` sums over `⋆(i)^-` twice; the second sum should run
   over `⋆(i)^+`. After Eq. (35) the paper says C has "entries bij"; it should be `cij`. We use the
   shares only through Eq. (34) (`MeanWeights`).
8. **Theorem 25 and Equation (91).** The proof sets `ui = D^{1/2} vi` for kernel vectors `vi` of L
   and then states "for each i ∼ j ∈ E, it holds ui = Vij uj", concluding that `u` is fixed by M.
   On a path of three agents `u = D^{1/2}(1, 1, 1) = (1, √2, 1)` lies in ker L̃ but is neither a
   global section nor a fixed point (`PathOfThree.u_not_mem`, `PathOfThree.u_not_fixed`). The
   Gerschgorin bound of Eqs. (85)–(88) bounds eigenvalues of the non-symmetric M but does not give
   convergence by itself; we prove convergence for heat shares (`meanStep_tendsto`) and leave the
   general case open (`MeanDynamicsConverges`). We also note, without formalizing it, that Eq. (38)
   places each limit covariance in a finite set of matrices rather than in their span.
9. **Example 5, Equation (39).** The printed matrices are not Stiefel: the rows `(0.83, 0, 0.56)`
   and `(0, 0.29, 0.96)` have squared norms `1.0025` and `1.0057`. We use the exact pair
   `(3/5, 4/5)` (`Examples.Example5.v12`, `Examples.Example5.v13`). The paper's conclusion "m(µ0) = 1" then holds
   (`Examples.Example5.finrank_globalSections`).
10. **Section 6.7, edge removal.** "Zeroing both the aggregation and assimilation parameters for a
    certain edge amounts to removing that edge." Zeroing the assimilation weights alone suffices
    (`ckLaplacian_removeEdges`).

## Hypotheses and choices beyond the paper

1. Gaussian mixtures are given by their parameters (weights, means, covariances), not as
   measures (`GaussianMixture`). The measure-level CK of Section 6.5 uses arbitrary measures
   (`CKCochain`).
2. `MixtureCausalModel.endogenousLaw` assumes measurable mixing functions.
3. Morphisms of `CSprob` are affine maps of probability measures; we drop the paper's
   measurability requirement on them.
4. A network is given by its edges and their embeddings (`CausalAbstractionNetwork`), not built
   from the transitive reduction of a poset of abstractions. Embeddings respect no partition
   structure at the network level.
5. Consistency is the Stiefel condition on every edge (`IsConsistent`).
6. Lemma 18 needs `λ_i < 1` and a finite measure at node `i` (`lemma18`); for probability
   cochains the finiteness is automatic (`lemma18_of_isProbability`).
7. CK parameters are in `ℝ≥0` with `α_e ≤ 1`, `λ_i ≤ 1`, and assimilation weights split by the
   role of the node on the edge, summing to one over each star (`CKParams`).
8. The convergence theorem for the mean dynamics uses heat shares `a_ii = 1 − γ deg(i)`,
   `b_e = c_e = γ`, with `0 < γ` and `γ λ < 2` for every Laplacian eigenvalue (`meanStep_tendsto`).
9. The degree in the normalized Laplacian counts edge ends (`NetworkSheaf.degree`); for a
   consistent CAN this is the diagonal block of L (Eq. 25).
10. The bridge to Zhu et al. assumes the structural condition `Vᵀ A = Ā Vᵀ` and invertible
    `I − A`, `I − Ā`.
11. Smoothness uses any `Discrepancy` that vanishes exactly on equal measures.
12. Corollary 24 assumes `CauchyInterlacing`, which is stated and not proved.
13. Example 5 uses exact Stiefel matrices in place of the printed decimals.
