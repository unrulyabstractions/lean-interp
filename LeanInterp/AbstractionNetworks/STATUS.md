# Status: D'Acunto, Di Lorenzo and Barbarossa, Networks of Causal Abstractions (arXiv:2509.25236)

Work in progress. This file is completed as the formalization lands. The files contain no
placeholder proofs and no new axioms.

## Landed so far

| Paper | Lean name | File | Status |
|---|---|---|---|
| Eqs. (3), (4), (5) (Gaussian mixture, mean, covariance) | `GaussianMixture`, `GaussianMixture.mean`, `GaussianMixture.covariance`, `covariance_posSemidef` | `GaussianMixture.lean` | defined by parameters; covariance PSD proved |
| Eq. (78) | `GaussianMixture.mean_map`, `GaussianMixture.covariance_map` | `GaussianMixture.lean` | proved |
| Def. 1 (MCM) | `MixtureCausalModel`, `activationLaw`, `mixingFunction`, `mixingFunction_spec` | `MCM.lean` | defined; Eq. (6) proved |
| Eq. (9) | `MixtureCausalModel.endogenousLaw`, `endogenousLaw_isProbability` | `MCM.lean` | proved, assuming measurable mixing functions |
| Eq. (7), `CSprob` | `ProbabilityMeasure.cc`, `AffineProbMap`, `CSprob` | `MCM.lean` | defined; measurability of morphisms dropped |
| Def. 2 | `MixtureFamily.pushMixture`, `pushMixture_cc`, `toHom`, `toFunctor` | `MCM.lean` | defined; affinity proved |
| Def. 4, Eq. (10) | `MCMCategory`, `MCMCategory.square` | `MCM.lean` | defined; square proved |
| Eq. (1), SEP | `IsStiefel`, `IsStiefel.mul`, `IsStiefel.transpose_mulVec_mulVec` | `CLCA.lean` | defined, basic facts proved |
| CLCA (Sec. 4) | `CLCA`, `CLCA.abstract_apply` | `CLCA.lean` | defined |
| Lemma 6, Eq. (60) | `CLCA.comp`, `comp_abstract`, `comp_structure`, `comp_isStiefel`, `AbstractsMixture.comp` | `CLCA.lean` | proved |
| Lemma 22 | `charpoly_conj_stiefel` | `CLCA.lean` | proved |
| Cor. 24, Eq. (2) | `CauchyInterlacing`, `Corollary24Statement`, `corollary24_of_cauchyInterlacing` | `CLCA.lean` | stated-open; the mixture step is proved |
| Def. 12 (linear case) | `NetworkSheaf`, `coboundary`, `globalSections`, `laplacian` | `NetworkSheaf.lean` | defined |
| ker L = ker δ, spectrum | `ker_laplacian`, `finrank_globalSections_eq_card_zero_eigenvalues` | `NetworkSheaf.lean` | proved |
| Eq. (16) | `NetworkSheaf.laplacian_apply` | `NetworkSheaf.lean` | proved |
| Defs. 9, 10, Eq. (18) | `CausalAbstractionNetwork`, `toSheaf` | `CAN.lean` | defined |
| Thm. 16 (edge by edge) | `CausalAbstractionNetwork.isConsistent_iff` | `CAN.lean` | proved |
| Thm. 17 (corrected) | `CausalAbstractionNetwork.finrank_globalSections_eq_dim_iff` | `CAN.lean` | proved |
| Thm. 20 (vector level) | `finrank_globalSections_le`, `exists_ne_zero_globalSection_iff` | `CAN.lean` | proved |
