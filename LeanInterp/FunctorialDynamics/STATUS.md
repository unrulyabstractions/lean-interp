# Status: Dynamical Systems as Functorial Realisations of Abstract Evolution Shapes

Paper: Bangxin Wang, arXiv 2607.17455 ("W" below). No `sorry`, no new axiom. Built on Mathlib
category theory, `Common.DStoch`, `Common.MDP` and `Common.LanguageModel`.

**Encoding.** A system is a functor `X : S ⥤ C`. Neighbourhoods are Mathlib `Subobject`s, so they
are invariant under isomorphism. `Type`-valued examples use sublevel sets in the model space, not
`TopCat`.

**Paper errors.** None found. We checked that morphisms out of the terminal object are monic, the nonempty cosieves of
Ex 3.13, the filter of Ex 3.18, Lemma 4.4, Theorems 4.9 and 4.11.

| Item | Lean name | File | Status |
|---|---|---|---|
| Closed system, subsystem, invariant subsystem/state (W 2.1, 3.1) | `DynSys`, `Subsystem`, `InvariantSubsystem`, `InvariantState` | `Basic.lean` | defined |
| Equilibrium, state identification | `StateIdent`, `IsEquilibrium`, `EquilibriumSubsystem` | `Basic.lean` | defined |
| Fixed point of a `B M` system is an invariant state | `InvariantSubsystem.ofFixed` | `Basic.lean` | proved |
| Invariant subsystems factor monically through `lim X` (Eq 3.25 to 3.33) | `exists_unique_lift_to_limit`, `mono_lift_to_limit`, `ofMonoToLimit` | `Basic.lean` | proved |
| Orbits as colimit classes | `orbitClass`, `orbit_eq_iff` | `Basic.lean` | proved |
| Autonomous, semiflow, word, non-autonomous, switched systems (W 2.2 to 2.4) | `autonomous`, `semiflow`, `wordSystem`, `nonAutonomous`, `switched` | `Examples.lean` | proved/defined |
| Autonomous is non-autonomous, only elapsed time matters (Eq 2.51) | `autonomousAsNonAutonomous_map` | `Examples.lean` | proved |
| Switched example: non-trivial trajectory | `switchedExample_trajectory` | `Examples.lean` | proved |
| Markov chain as a functor into `DStoch` (W 2.5) | `markovChain` | `Stochastic.lean` | defined |
| Stationary distribution = invariant state | `state_fixed_iff_isStationary`, `stationaryInvariant` | `Stochastic.lean` | proved |
| Flip chain: stationary fair coin, non-stationary point mass | `flipChain_stationary`, `flipChain_not_stationary` | `Stochastic.lean` | proved |
| Cosieves, eventuality filters, eventual properties (Def 3.9 to 3.11) | `Cosieve`, `EventualityFilter`, `Eventually`, `EventuallyAbsorbed` | `Eventuality.lean` | defined |
| Tail filter on `B ℕ`; absorption is eventual containment (Ex 3.13) | `cosieve_mem_of_le_BN`, `eventuallyAbsorbed_BN_iff` | `Eventuality.lean` | proved |
| Neighbourhood filters, convergence (Def 3.14 to 3.17) | `StagewiseNbhd`, `NbhdFilter`, `Converges` | `Convergence.lean` | defined |
| Absorption implies convergence | `EventuallyAbsorbed.converges` | `Convergence.lean` | proved |
| Convergence is the open-neighbourhood form of `Tendsto` in a topological space (Ex 3.18) | `converges_iff_tendsto` | `TopConvergence.lean` | proved |
| Stability, forward invariance, Lyapunov basis (Def 4.1 to 4.3) | `LyapunovStable`, `StagewiseNbhd.ForwardInvariant`, `LyapunovBasis` | `Lyapunov.lean` | defined |
| Lemma 4.4: a basis gives stability | `lyapunovStable_of_basis` | `Lyapunov.lean` | proved |
| Measurement datum, Lyapunov function (Def 4.5, 4.7) | `MeasurementDatum`, `LyapunovData`, `LyapunovFunction` | `Lyapunov.lean` | defined |
| Theorem 4.9: sublevels are a Lyapunov basis, and so stability | `LyapunovFunction.lyapunovBasis`, `LyapunovFunction.stable` | `Lyapunov.lean` | proved |
| Theorem 4.11: Lyapunov decay implies convergence | `converges_of_lyapunovDecay` | `Lyapunov.lean` | proved |
| Ex 4.12 on the halving map: stable, converges, not absorbed, proper nbhds | `halving_stable`, `halving_converges`, `halving_not_absorbed`, `halving_initial_outside` | `LyapunovExample.lean` | proved |
| **Bridge** MDP policy chain is a `B ℕ ⥤ DStoch` system; `n`-step kernel is the matrix power; start distributions give `stateDistribution`; fixed distribution is an invariant subsystem; two-state example | `policySystem`, `iterate_stateChannel_apply`, `iterate_state_apply`, `policyInvariant`, `uniformTwo_fixed`, `startAtZero_not_fixed` | `Bridges/FunctorialDynamicsMDP.lean` | proved |
| **Bridge** `ResidualLM` is a non-autonomous system, layer index as time; logits are a readout; constant past depth; trajectories absorbed; causal masking is a natural transformation; toy example | `transformerSystem`, `logits_eq_readout`, `stage_eq_of_depth_le`, `transformerSystem_absorbed`, `restrictPosition`, `stage_congr_of_restrict`, `toyLM_transition` | `Bridges/FunctorialDynamicsTransformer.lean` | proved |
| **Bridge** Ames `DiscreteLyapunov` is Wang `LyapunovData`; sublevels and metric balls are cofinal (`sublevel_contains_ball`, `sublevel_inside_ball`). Stability for the sublevel filter alone holds for any Lyapunov data, even `V = 0`, so these lemmas carry the content; Ames stability gives Wang stability; metric convergence gives Wang convergence | `lyapunovData`, `ames_stable_gives_wang_stable`, `wang_converges_of_dist` | `Bridges/FunctorialDynamicsLyapunov.lean` | proved |

Note on Ex 4.12: the sublevel filter equals the usual neighbourhood filter only when `L` is positive definite. The `LyapunovExample` uses `[0, ε)` where Ex 4.6 writes `[0, ε]`.

## Open and not formalized

| Item | Reason |
|---|---|
| Ex 2.10 hybrid systems, Ex 4.13 guarded hybrid Lyapunov function | Needs a category of partial maps and a quotient shape. Not formalized. |
| Converse of the Ames bridge: Wang stability plus a global bound gives Ames stability | Open (`def` not stated). Wang's stability is local, Ames's is global. The map that is the identity on `|x| ≤ 1` and `x ↦ 2x` outside is `ε`-`δ` stable at `0` but has no class K bound. We have not formalized this counterexample. |
| Wang's neighbourhoods in `TopCat`-valued systems | We use sublevel sets in `Type` instead. |

## UNVERIFIED

The independent `verifier` agent had not run when this was written.

## Shared code and bridges

* `Bridges/FunctorialDynamicsSpectral.lean`: Dhor and Chen's depth recurrence is a
  `nonAutonomous` system, and a finite Koopman realisation is a natural transformation to the
  lifted linear recurrence.
