import LeanInterp.CategoricalPhenomenology.QNetwork
import LeanInterp.CategoricalPhenomenology.Invertible
import LeanInterp.CategoricalPhenomenology.CycleTable
import LeanInterp.CategoricalPhenomenology.WeightedComposition
import LeanInterp.CategoricalPhenomenology.Similarity
import LeanInterp.CategoricalPhenomenology.CliqueCategory
import LeanInterp.CategoricalPhenomenology.Components
import LeanInterp.CategoricalPhenomenology.Nerve
import LeanInterp.CategoricalPhenomenology.Examples
import LeanInterp.CategoricalPhenomenology.Table2
import LeanInterp.CategoricalPhenomenology.StringDiagram
import LeanInterp.CategoricalPhenomenology.TotalCategory

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Categorical AI phenomenology

Prentner, "Categorical AI phenomenology: A first-person approach" (arXiv 2608.20420v1, 2026;
Journal of Artificial Intelligence and Consciousness). Q-networks and their deterministic kernels,
the cycle-type count of Table 1, weighted composition, cosine similarity graphs, the inclusion
category of cliques with its threshold functors, colimits, components and nerve, the motif table,
and the string-diagram rewrite of Fig. 11. See `LeanInterp/CategoricalPhenomenology/STATUS.md`.
-/
