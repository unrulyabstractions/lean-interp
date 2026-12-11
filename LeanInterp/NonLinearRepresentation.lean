import LeanInterp.NonLinearRepresentation.Algorithm
import LeanInterp.NonLinearRepresentation.Network
import LeanInterp.NonLinearRepresentation.InputRestricted
import LeanInterp.NonLinearRepresentation.Abstraction
import LeanInterp.NonLinearRepresentation.InterventionMap
import LeanInterp.NonLinearRepresentation.Assumptions
import LeanInterp.NonLinearRepresentation.Construction
import LeanInterp.NonLinearRepresentation.Invariants
import LeanInterp.NonLinearRepresentation.Lemma6
import LeanInterp.NonLinearRepresentation.Theorem1
import LeanInterp.NonLinearRepresentation.Necessity
import LeanInterp.NonLinearRepresentation.ExtractUnusedRep
import LeanInterp.NonLinearRepresentation.Sanity
import LeanInterp.NonLinearRepresentation.AppendixG

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# The non-linear representation dilemma (Sutter, Minder, Hofmann and Pimentel, NeurIPS 2025)

This is the root of the formalization. Each module covers part of the paper.

* `Algorithm`: algorithms as causal models on a DAG and their interventions (Section 2.1, App. B).
* `Network`: deep networks, their layers, partitions of latent variables, and distributed
  interventions through an alignment map (Sections 2.2 and 3.2).
* `InputRestricted`: input-restricted interventions, and Lemma 3 (there are countably many).
* `Abstraction`: abstraction maps, `ω_τ` (Equation 4), Definitions 1, 2, 6 and 7, and the
  `V`-abstractions of Section 3.2.
* `InterventionMap`: how `ω_τ` acts on block-wise interventions, and a reduction of Definition 7
  to Equation (6).
* `Assumptions`: Assumptions 1 to 5, Definition 10, and the hypotheses we add.
* `Lemma6`: Lemma 6, and the room for fresh activations that the proof of Theorem 1 uses.
* `Construction`: the alignment map built in the proof of Theorem 1 (Appendix F).
* `Invariants`: why the construction works (Definition 9, conditions ① to ③).
* `Theorem1`: Theorem 1.
* `Necessity`: the conclusion of Theorem 1 forces bounded node values and Assumption 5.
* `ExtractUnusedRep`: the procedure of Figure 7 can loop forever.
* `Sanity`: a non-degenerate instance meeting every hypothesis of Theorem 1.
* `AppendixG`: Lemmas 7, 10 and 11 of Appendix G (random embeddings are injective almost surely).

See `LeanInterp/NonLinearRepresentation/STATUS.md` for a map from the paper to the Lean names.
-/
