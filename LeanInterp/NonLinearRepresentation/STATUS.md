# Status: Sutter, Minder, Hofmann and Pimentel, *The Non-Linear Representation Dilemma* (NeurIPS 2025)

This folder formalizes the theory of the paper: the definitions of Sections 2 and 3, the
assumptions of Section 4 and Appendix F, and Theorem 1 with its proof. The experiments are out of
scope.

Every file builds with no placeholder proofs and no new axioms. Every formal result of the paper
in scope is proved. One question stays open: whether Theorem 1 holds when network interventions
may fix any subset of the latent variables (see "Reading of Definition 7" under Findings).

Status words: **proved** (a theorem or construction that typechecks), **defined** (a definition
with no claim attached), **stated, open** (a named `Prop`, not proved), **out of scope** (with the
reason).

## How to read this formalization

Start with `Abstraction.lean` (what it means for an algorithm to abstract a network), then
`Assumptions.lean` (what Theorem 1 assumes), then `Theorem1.lean` (the statement and the top of
the proof). `Construction.lean`, `Invariants.lean` and `Lemma6.lean` hold the proof's machinery.
`Sanity.lean` shows all hypotheses holding at once.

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
| Def. 7, input-restricted distributed abstraction (Alternative Def. 1, App. F.2) | `IsInputRestrictedTauAbstraction`, `IsInputRestrictedDistributedAbstraction` | defined, with network interventions on whole node blocks and the output only (see "Reading of Definition 7") |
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
| `argmax` returns strict maximisers (Def. 10, "no matter how ties are broken") | `IsArgmax`, `IsArgmax.surjective` | defined; surjectivity proved |
| Continuity of the network (used in the proof of Lemma 6) | `LayersContinuous` | defined |
| Added: node values nonempty, at most continuum many | `ValueBound` | defined |
| What the proof uses of Lemma 6 | `FreshRoom`, `freshRoom_of_continuous` | defined; derived from continuity, Assumptions 2 and 3 (proved) |
| `f^{:ℓ}(x)`, Eq. (17); `f^{ℓ:L}` | `Network.hidden`, `Network.fwd`, `Network.rest_eq_rest_fwd`, `Network.fwd_hidden` | defined; identities proved |
| Lemmas 1 and 2 (post-intervention activations keep conditions ① and ③) | `MatchableOrdering.post_eq_cPost` | superseded: our proof replaces the paper's layer induction by one induction over interventions; this theorem carries the content of both lemmas |
| Lemma 3, countably many input-restricted interventions | `InputRestricted.countable` | proved |
| Lemmas 4 and 5, countably many reachable states | `Algorithm.reach_countable` | proved, as countably many reachable configurations, for countable `X` and finitely many nodes |
| Lemma 6, uncountably many activations per class | `lemma6` | proved, for a continuous network with finitely many classes and a nonempty layer |
| Def. 8 and Def. 9, the partial maps `ϕ` | `MatchableOrdering.enc`, `MatchableOrdering.fresh`, `MatchableOrdering.exists_freshSpec`, `MatchableOrdering.fresh_spec` | proved; fresh activations are chosen so that their images in the last hidden layer are new |
| Condition ③, activations separate configurations | `MatchableOrdering.cPre_cPost_inj` | proved |
| Eqs. (29) and (34), the alignment map | `MatchableOrdering.phiC`, `MatchableOrdering.phiC_spec` | proved, with `Cardinal.extend_function_of_lt` in place of Fig. 7 |
| Fig. 7, `extract_unused_rep` | `BackwardChainDiverges`, `extractUnusedRep_diverges` | counterexample in `ℝ` (width 1): the loop never stops on `D = {1, 2, …}`, `ϕ(r) = r - 1`, start `0`; the lift to `ℝ^d` is argued, not formalized (see Findings) |
| Condition ②, activations predict the right class | `MatchableOrdering.argmax_rest_cPost` | proved |
| Eq. (6) for the construction | `MatchableOrdering.post_eq_cPost_of_mem`, `MatchableOrdering.tau_netRun_of_post` | proved |
| **Theorem 1** | `theorem1` | proved, with `IsArgmax`, `ValueBound`, `LayersContinuous` and `Finite Y` as hypotheses; interventions on node blocks only (see Findings) |
| Theorem 1, general form | `theorem1_of_freshRoom` | proved, with `FreshRoom` (or at most one input) in place of continuity and Assumption 3; interventions on node blocks only |
| A non-degenerate instance of every hypothesis | `Sanity.copy_isInputRestrictedDistributedAbstraction` | sanity check: two inputs, two nodes in two layers, two classes |

## Are the hypotheses needed?

| Hypothesis | Lean name | Status |
|---|---|---|
| `ValueBound`: the conclusion of Def. 1 forces it (for a nonempty input set) | `valueBound_of_isTauAbstractionOn` | proved |
| An algorithm whose nodes are all valued in sets of reals is never abstracted (with an input and a node); one such node suffices by `valueBound_of_isTauAbstractionOn` | `not_isTauAbstractionOn_setReal`, `not_isInputRestrictedDistributedAbstraction_setReal` | counterexample |
| Assumption 5: the conclusion forces it | `solvesTask_of_isInputRestrictedTauAbstraction` | proved |
| Assumptions 1 to 4, continuity | none | not checked |

## Appendix G: Theorem 2

| Paper | Lean name | Status |
|---|---|---|
| Lemma 10 | `AppendixG.lemma10` | proved |
| Lemma 11 | `AppendixG.lemma11`, `AppendixG.lemma11_measure` | proved |
| Lemma 7, random embeddings are injective a.s. | `AppendixG.prob_eq_eq_zero_of_indepFun`, `AppendixG.lemma7` | proved, for token embeddings whose first coordinates are pairwise independent with atomless laws; Eq. (55) applies it position by position |
| Lemmas 8 and 9, Theorem 2 | none | out of scope: they need a model of MLP and attention blocks with layer norm |

## Findings

* **Proof gap in steps (23), (30a-b) and (32) of Appendix F.** The paper applies Assumption 2 to
  hidden states produced by interventions. Each step builds a partial inverse of a layer map on
  such states, citing that `f^{:ℓ}` is injective. Assumption 2 covers only the states of actual
  inputs. We close the gap by choosing fresh activations whose images in the last hidden layer
  are new (`FreshSpec`). Then Assumption 2 is needed only at the last hidden layer. Theorem 1
  holds with Assumptions 1 to 5 as printed, plus continuity, finitely many classes, bounded node
  values and `IsArgmax`, under the reading of Definition 7 below.
* **Figure 7 can loop forever** (`extractUnusedRep_diverges`). The extension it builds exists by a
  cardinality argument (`Cardinal.extend_function_of_lt`). The formal example is set in `ℝ`, a layer
  of width 1. Assumption 4 rules out width 1 at a layer that holds a node, since such a layer also
  keeps an unused neuron. The example lifts to `ℝ^d` along the diagonal, for instance
  `D = {(n, n) | n ≥ 1}`, `ϕ(n, n) = (n - 1, n - 1)`, start `(0, 0)`. We argue this lift on paper
  and do not formalize it.
* **Implicit hypotheses.** `theorem1` adds four hypotheses to Assumptions 1 to 5. First, every
  node value set is nonempty and at most of continuum cardinality (`ValueBound`); the conclusion
  forces it. The paper's Figure 6 draws node values as real vectors, which satisfy it. Second and
  third, Lemma 6 needs continuity and finitely many classes, which the paper uses in the proof.
  Fourth, `argmax` returns the strict maximiser when there is one (`IsArgmax`), the paper's "no
  matter how ties are broken".
* **Reading of Definition 7.** Network interventions act on whole blocks of nodes and on the
  output. Alternative Definition 1 as printed also allows interventions on any subset of the latent
  variables, including `ψ⊥` and parts of blocks. Lemma 2 of the paper says the proof never
  intervenes on `ψ⊥`, and we follow it. Whether Theorem 1 holds under the literal reading is not
  settled here.

## Differences between the arXiv and NeurIPS versions

The NeurIPS proceedings PDF equals arXiv:2507.08802v2 (12 November 2025) plus the NeurIPS
checklist. arXiv v1 (11 July 2025) differs: its Definition 1 lacks the third condition (Equation 6
with the input map `τ_{η_x}`), which the acknowledgments of v2 call a mistake in the original
Definition 1; it says `ω_τ` is "uniquely defined"; it writes `η_all` for `η_int`; `τ` maps all
states rather than inner states; and it lacks Appendix F.2 (Alternative Definition 1). We formalize
v2.

## Out of scope

* The experiments of Section 5 and Appendices H and I (training networks, distributed alignment
  search with non-linear maps, interchange intervention accuracy curves). They are empirical.
* Definitions 3 to 5 (the hypotheses an interpretation should support). The paper states them
  informally.
* Lemmas 8 and 9 and Theorem 2 (see Appendix G above).

## Shared code and bridges

* `LeanInterp/Bridges/NonLinearGeiger.lean` (rows in `LeanInterp/Bridges/STATUS.md`): algorithms
  are recursive Geiger causal models with the same runs; input-restricted interventions are
  recursive interchange interventions; Theorem 1 restated with Geiger's solutions.
