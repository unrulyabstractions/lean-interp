# Status: Sutter, Minder, Hofmann and Pimentel, *The Non-Linear Representation Dilemma* (NeurIPS 2025)

This folder formalizes the theory of the paper: the definitions of Sections 2 and 3, the
assumptions of Section 4 and Appendix F, and Theorem 1 with its proof. The experiments are out of
scope.

Every file builds with no placeholder proofs and no new axioms.

Status words: **proved** (a theorem or construction that typechecks), **defined** (a definition
with no claim attached), **stated, open** (a named `Prop`, not proved), **out of scope** (with the
reason).

## How to read this formalization

Start with `Abstraction.lean` (what it means for an algorithm to abstract a network), then
`Assumptions.lean` (what Theorem 1 assumes), then `Theorem1.lean` (the statement and the top of
the proof). `Construction.lean` and `Invariants.lean` hold the proof's machinery.

## Sections 2 and 3: definitions

| Paper | Lean name | Status |
|---|---|---|
| Algorithm `A` as a causal model on a DAG (Sec. 2.1, App. B) | `Algorithm` | defined |
| Algorithm interventions, Eq. (2) | `AlgIntervention`, `Algorithm.runNodes`, `Algorithm.runNodes_eq` | defined; structural equations proved |
| `f_A(x)`, `f_A(x, I)` | `Algorithm.compute`, `Algorithm.output`, `Algorithm.state` | defined |
| Deep network `N` with layers `f^0, …, f^L` (Sec. 2.2) | `Network` | defined |
| `f^{ℓ:}`, `p_N(· ∣ x)` | `Network.rest`, `Network.outputScores` | defined |
| `f^{:ℓ}(x)`, Eq. (17) | `Network.hidden` | defined |
| Partition `ψ^ϕ_η`, `ψ^ϕ_⊥` (Sec. 3.2) | `IsPartition` | defined |
| Distributed interventions through `ϕ` | `NetIntervention`, `Network.patch`, `Network.interv`, `Network.run` | defined |
| Distributed abstraction map `τ` | `DistributedMap`, `DistributedMap.tau` | defined |
| Eq. (4), the intervention map `ω_τ` | `DistributedMap.OmegaRel` | defined |
| Eq. (5), derived network interventions | `DistributedMap.derivedNet` | defined |
| Def. 1, `τ`-abstraction | `IsTauAbstraction`, `DistributedMap.IsTauAbstractionOn` | defined |
| Strong `τ`-abstraction | `IsStrongTauAbstraction` | defined |
| Def. 2, constructive abstraction | `IsConstructiveAbstraction` | defined |
| Def. 6, distributed abstraction | `IsDistributedAbstraction` | defined |
| Constructive implies distributed (Fig. 6) | `IsConstructiveAbstraction.isDistributedAbstraction` | proved |
| Input-restricted interventions (Sec. 3.2) | `InputRestricted`, `DistributedMap.algInputRestricted`, `DistributedMap.netInputRestricted` | defined |
| Def. 7, input-restricted distributed abstraction (Alternative Def. 1, App. F.2) | `IsInputRestrictedTauAbstraction`, `IsInputRestrictedDistributedAbstraction` | defined |
| `V`-abstraction, linear abstraction (Sec. 3.2) | `IsInputRestrictedVAbstraction`, `IsInputRestrictedLinearAbstraction` | defined |
| `V`-abstraction implies distributed (Fig. 6) | `IsInputRestrictedVAbstraction.isInputRestrictedDistributedAbstraction` | proved |
| `ω_τ` on block-wise interventions | `DistributedMap.mapIntervention`, `DistributedMap.omegaRel_mapIntervention` | proved |
| `τ` surjective when every `τ_η` and `argmax` are | `DistributedMap.tau_surjective` | proved |
| Def. 7 reduces to Eq. (6) | `DistributedMap.isInputRestrictedTauAbstraction_of_correspond` | proved |

## Section 4 and Appendix F: Theorem 1

| Paper | Lean name | Status |
|---|---|---|
| Assumption 1, countable inputs | `[Countable X]` | hypothesis |
| Assumption 2, input-injectivity | `InputInjective` | defined |
| Def. 10, strict surjectivity | `StrictlySurjective` | defined |
| Assumption 3, strict output-surjectivity | `StrictOutputSurjective` | defined |
| Assumption 4, matchable partial orderings | `MatchableOrdering` | defined |
| Assumption 5, the network solves the task | `SolvesTask`, `Algorithm.Computes` | defined |
| `argmax` returns strict maximisers | `IsArgmax`, `IsArgmax.surjective` | defined; surjectivity proved |
| Added: every layer map injective | `LayerInjective`, `LayerInjective.inputInjective` | defined; implies Assumption 2 (proved) |
| Added: node values nonempty, at most continuum many | `ValueBound` | defined |
| Lemma 3, countably many input-restricted interventions | `InputRestricted.countable` | proved |
| Lemmas 4 and 5, countably many reachable states | `Algorithm.reach_countable` | proved |
| Def. 9 and the existence of fresh activations | `MatchableOrdering.fresh`, `MatchableOrdering.exists_freshSpec`, `MatchableOrdering.fresh_spec` | proved |
| Condition ③, activations separate configurations | `MatchableOrdering.cPre_cPost_inj` | proved |
| Eqs. (29) and (34), the alignment map | `MatchableOrdering.phiC`, `MatchableOrdering.phiC_spec` | proved |
| Condition ②, activations predict the right class | `MatchableOrdering.argmax_rest_cPost` | proved |
| The network follows the construction | `MatchableOrdering.post_eq_cPost`, `MatchableOrdering.post_eq_cPost_of_mem` | proved |
| Eq. (6) for the construction | `MatchableOrdering.tau_netRun_of_post` | proved |
| **Theorem 1** | `theorem1` | proved, with `LayerInjective`, `ValueBound`, and uncountably many activations per class as hypotheses |

## Out of scope

* The experiments of Section 5 and Appendices H and I (training networks, distributed alignment
  search with non-linear maps, interchange intervention accuracy curves). They are empirical.
* Definitions 3 to 5 (the hypotheses an interpretation should support). The paper states them
  informally.
