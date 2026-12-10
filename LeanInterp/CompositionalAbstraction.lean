import LeanInterp.CompositionalAbstraction.Semantics
import LeanInterp.CompositionalAbstraction.Semantics.FStoch
import LeanInterp.CompositionalAbstraction.Semantics.CompactClosed
import LeanInterp.CompositionalAbstraction.Semantics.Rel
import LeanInterp.CompositionalAbstraction.Semantics.RelLemma75
import LeanInterp.CompositionalAbstraction.Free.Cartesian
import LeanInterp.CompositionalAbstraction.Free.CartesianMonoidal
import LeanInterp.CompositionalAbstraction.Free.CartesianUniversal
import LeanInterp.CompositionalAbstraction.Free.CartesianProducts
import LeanInterp.CompositionalAbstraction.Free.CartesianTypes
import LeanInterp.CompositionalAbstraction.Free.CausalGraph
import LeanInterp.CompositionalAbstraction.Free.Diagram
import LeanInterp.CompositionalAbstraction.Free.DiagramInterp
import LeanInterp.CompositionalAbstraction.Free.Pruning
import LeanInterp.CompositionalAbstraction.Free.Tree
import LeanInterp.CompositionalAbstraction.Free.Substitution
import LeanInterp.CompositionalAbstraction.Free.Partition
import LeanInterp.CompositionalAbstraction.Free.Mechanism
import LeanInterp.CompositionalAbstraction.Free.MechanismCD
import LeanInterp.CompositionalAbstraction.Free.MechanismAbstraction
import LeanInterp.CompositionalAbstraction.Free.Theorem51
import LeanInterp.CompositionalAbstraction.Free.TermGraph
import LeanInterp.CompositionalAbstraction.Free.TermGraphInterp
import LeanInterp.CompositionalAbstraction.Free.TermGraphDiagram
import LeanInterp.CompositionalAbstraction.Free.TermGraphComp
import LeanInterp.CompositionalAbstraction.Free.TermGraphCategory
import LeanInterp.CompositionalAbstraction.Free.TermGraphTensor
import LeanInterp.CompositionalAbstraction.Free.DAGModel
import LeanInterp.CompositionalAbstraction.Free.DAGModelCausal
import LeanInterp.CompositionalAbstraction.Free.DAGModelExample
import LeanInterp.CompositionalAbstraction.Model
import LeanInterp.CompositionalAbstraction.Abstraction
import LeanInterp.CompositionalAbstraction.Component
import LeanInterp.CompositionalAbstraction.ModelCategory
import LeanInterp.CompositionalAbstraction.Causal.OpenModel
import LeanInterp.CompositionalAbstraction.Causal.ExactTransformation
import LeanInterp.CompositionalAbstraction.Causal.Constructive
import LeanInterp.CompositionalAbstraction.Causal.ConstructiveConverse
import LeanInterp.CompositionalAbstraction.Causal.VariableSignature
import LeanInterp.CompositionalAbstraction.Causal.Bridge
import LeanInterp.CompositionalAbstraction.Causal.Interchange
import LeanInterp.CompositionalAbstraction.Causal.Counterfactual
import LeanInterp.CompositionalAbstraction.Causal.CounterfactualQueries
import LeanInterp.CompositionalAbstraction.Causal.Distributed
import LeanInterp.CompositionalAbstraction.Causal.DistributedIntervention
import LeanInterp.CompositionalAbstraction.Causal.InterchangeParallel
import LeanInterp.CompositionalAbstraction.Causal.IsoConstructive
import LeanInterp.CompositionalAbstraction.Causal.QueryMonoid
import LeanInterp.CompositionalAbstraction.Causal.InterventionMonoid
import LeanInterp.CompositionalAbstraction.Causal.MechanismLevel
import LeanInterp.CompositionalAbstraction.Examples.Toy
import LeanInterp.CompositionalAbstraction.Examples.InputMechanism
import LeanInterp.CompositionalAbstraction.Examples.SimpleNotExtraSimple
import LeanInterp.CompositionalAbstraction.Examples.InductionSanity
import LeanInterp.CompositionalAbstraction.Examples.IsoConstructiveSanity
import LeanInterp.CompositionalAbstraction.Examples.InterventionMonoidSanity
import LeanInterp.CompositionalAbstraction.Examples.FullNotEnough
import LeanInterp.CompositionalAbstraction.Examples.Petition
import LeanInterp.CompositionalAbstraction.Examples.NotSimple
import LeanInterp.CompositionalAbstraction.Quantum.Superoperator
import LeanInterp.CompositionalAbstraction.Quantum.QC
import LeanInterp.CompositionalAbstraction.Quantum.Monoidal
import LeanInterp.CompositionalAbstraction.Quantum.Processes
import LeanInterp.CompositionalAbstraction.Quantum.Classical
import LeanInterp.CompositionalAbstraction.Quantum.FStochEmbedding
import LeanInterp.CompositionalAbstraction.Quantum.Abstraction
import LeanInterp.CompositionalAbstraction.Quantum.DecisionModel
import LeanInterp.CompositionalAbstraction.Quantum.WireInterpretation
import LeanInterp.CompositionalAbstraction.Quantum.Geoguesser
import LeanInterp.CompositionalAbstraction.Quantum.Circuit

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Causal and compositional abstraction (Lorenz and Tull, arXiv:2602.16612)

Root of the formalization of *Causal and Compositional Abstraction* (Robin Lorenz and Sean Tull,
2026). See `LeanInterp/CompositionalAbstraction/STATUS.md` for a map from every definition and
result of the paper to its Lean name.

* `Semantics`: the semantics categories of Section 2. Copy-discard and Markov categories come from
  Mathlib; this file adds functions (`Type`) as a Markov category and sharp states.
* `Semantics.CompactClosed`: self-dual compact closed cd-categories and Lemma 75 (Appendix D).
* `Semantics.Rel`, `Semantics.RelLemma75`: relations as a compact closed cd-category, where every
  hypothesis of Lemma 75 holds.
* `Free.Cartesian`: the free Cartesian category `Cart(S)` on a causal signature, as a term model.
* `Free.CartesianMonoidal`, `Free.CartesianUniversal`, `Free.CartesianProducts`,
  `Free.CartesianTypes`: `Cart(S)` as a Mathlib Cartesian monoidal category, with concatenation
  of lists as the product; its universal property, by a functor that preserves finite products;
  and `interp` as the functor that the universal property gives in `Type`.
* `Free.CausalGraph`: the causal graph of a signature, and paths that avoid a set of variables.
* `Free.Diagram`: string diagrams on a causal signature as term graphs; equality in `CD(S)`;
  network diagrams, Definition 65 and Lemma 66.
* `Free.DiagramInterp`: the meaning of a string diagram in `Type`.
* `Free.Pruning`, `Free.Tree`: equality in `Markov(S)` and in `Cart(S)`.
* `Free.Substitution`: the functor `π^S` between free structure categories, by substituting a
  low-level diagram for each high-level box.
* `Free.Partition`: Do-query diagrams, partitions, and Definition 49 on signatures.
* `Free.Mechanism`, `Free.MechanismCD`: Proposition 67 in `Cart(S)` and `Markov(S)`, and in `CD(S)`.
* `Free.MechanismAbstraction`: models of signatures in `Type`, constructive abstraction and
  Equation (51).
* `Free.Theorem51`: Definition 50, Theorem 51 and Lemma 52.
* `Free.TermGraph`: term graphs whose boxes may have several outputs, and their isomorphism.
* `Free.TermGraphInterp`: the meaning of such a term graph in `Type`.
* `Free.TermGraphDiagram`: one-output diagrams embed as term graphs, keeping isomorphism and
  meaning.
* `Free.TermGraphComp`: composition and identities of term graphs, and functoriality of meaning.
* `Free.TermGraphCategory`: the free cd-category on a box signature, and its functor to `Type`.
* `Free.TermGraphTensor`: tensor, wirings, copying and discarding of term graphs, and their
  meanings.
* `Free.DAGModel`: the diagram `D(G, V_out)` of an open DAG and its compositional models
  (Section 7, Definition 59).
* `Free.DAGModelCausal`: Example 60, causal models as compositional models with copying `s_X`.
* `Free.DAGModelExample`: Example 60 on the chain `A → B → C`.
* `Model`: signatures, models of queries, compositional models, abstract queries (Section 3).
* `Abstraction`: type alignments, downward and upward abstractions, their composition, the
  natural-transformation reading, Propositions 17, 18 and 78 (Section 4, Appendix F.1).
* `Component`: component-level abstraction, Proposition 47, strict abstractions (Sections 6 and
  6.1).
* `ModelCategory`: the category `Model(C)` of Definition 81 and the spans of Equation (74)
  (Appendix F.3).
* `Causal.OpenModel`: deterministic open causal models on top of Geiger et al.'s causal models;
  input-output and Do-queries (Sections 3.1 and 3.2).
* `Causal.ExactTransformation`: exact transformations, Proposition 22, strong causal abstraction
  (Section 5.1).
* `Causal.Constructive`: disjoint variable alignments, constructive abstraction, Theorem 25 and
  Corollary 26 (Section 5.2).
* `Causal.ConstructiveConverse`: the converse of Theorem 25 from an arbitrary downward abstraction
  between Do-query models with list types (Appendix A).
* `Causal.VariableSignature`: Remark 20, disjoint variable alignments as downward abstractions
  over the signature `V*`.
* `Causal.Bridge`: L-T constructive abstraction against Geiger et al.'s Definition 33.
* `Causal.Interchange`: interchange interventions and queries, Definition 28, Proposition 29,
  Corollary 30, Remark 31 (Sections 3.2.4 and 5.3).
* `Causal.Counterfactual`: functional causal models and counterfactual abstraction in a concrete
  `PMF` encoding (Section 5.4).
* `Causal.Distributed`: parallel mechanism channels, Lemma 40, model induction, Proposition 43
  (Section 5.5.1).
* `Causal.DistributedIntervention`: Equation (39), distributed interventions and Equations (45)
  and (46) (Example 41, Section 5.5.2).
* `Causal.InterchangeParallel`: Equation (39) for interchange interventions (Example 41).
* `Causal.IsoConstructive`: Corollary 26 as an exact transformation and a strong causal
  abstraction; iso-constructive abstraction, Definition 44 and Proposition 45 (Section 5.5.2).
* `Causal.QueryMonoid`: monoid structure on query signatures, Definition 68 (Appendix B).
* `Causal.InterventionMonoid`: composing Do-interventions, Examples 69 and Proposition 70
  (Appendix B).
* `Causal.MechanismLevel`: the graph conditions of Definition 49 and the mechanism-by-mechanism
  equation of Remark 56 (Section 6.2).
* `Examples.Toy`: a downward abstraction between two tiny function models.
* `Examples.InputMechanism`: Geiger's constructive abstraction is strictly stronger than L-T's.
* `Examples.SimpleNotExtraSimple`: Example 54, a simple partition that is not extra-simple.
* `Examples.IsoConstructiveSanity`: an iso-constructive abstraction with a bijection that is not
  the identity (sanity check for Proposition 45).
* `Examples.InterventionMonoidSanity`: the hypotheses of Equations (39), (45), (46),
  Corollary 26 and Proposition 70 met in two-variable models, with a non-identity alignment.
* `Examples.FullNotEnough`: an extra-simple and full partition for which Proposition 67 fails in
  `CD(S)`.
* `Examples.Petition`: Examples 27 and 53, the petition: constructive and mechanism-level.
* `Examples.NotSimple`: Example 55, a constructive abstraction that is not simple.
* `Quantum.Superoperator`: superoperators, Kraus form and complete positivity (footnote 40).
* `Quantum.QC`: the category `QC` of controlled quantum instruments, and discarding (Example 57).
* `Quantum.Monoidal`: `QC` is a symmetric monoidal category (Example 57).
* `Quantum.Processes`: the processes of Figure 2; quantum channels are the CPTP maps and states
  are density matrices (Example 57).
* `Quantum.Classical`: copying classical systems; the classical part of `QC` is a Markov category.
* `Quantum.FStochEmbedding`: classical channels are stochastic matrices; `FStoch ↪ QC` is fully
  faithful (Example 57).
* `Quantum.Abstraction`: Definitions 14, 15 and 46 without determinism, for Section 7.
* `Quantum.DecisionModel`: quantum decision models and their classical reduction (Example 77).
* `Quantum.WireInterpretation`: opening and interchange queries, and reading a quantum wire as
  a classical variable (Examples 61 and 63).
* `Quantum.Geoguesser`: the quantum Geoguesser, with opening and interchange at one vertex
  (Example 64).
* `Quantum.Circuit`: quantum circuit models and their implementation by gates (Example 58).
-/
