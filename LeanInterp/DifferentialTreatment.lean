import LeanInterp.DifferentialTreatment.Setting
import LeanInterp.DifferentialTreatment.Behavior
import LeanInterp.DifferentialTreatment.Gap
import LeanInterp.DifferentialTreatment.Covert
import LeanInterp.DifferentialTreatment.CovertBudget
import LeanInterp.DifferentialTreatment.Product
import LeanInterp.DifferentialTreatment.SampleComplexity
import LeanInterp.DifferentialTreatment.Hoeffding
import LeanInterp.DifferentialTreatment.RepliesSuffice
import LeanInterp.DifferentialTreatment.RepliesSufficeEps
import LeanInterp.DifferentialTreatment.Influence
import LeanInterp.DifferentialTreatment.Intent
import LeanInterp.DifferentialTreatment.Discovery
import LeanInterp.DifferentialTreatment.Selection
import LeanInterp.DifferentialTreatment.LawBasics
import LeanInterp.DifferentialTreatment.JointDiscovery
import LeanInterp.DifferentialTreatment.JointDiscoveryReduction
import LeanInterp.DifferentialTreatment.JointDiscoveryGroups
import LeanInterp.DifferentialTreatment.JointDiscoverySplitting
import LeanInterp.DifferentialTreatment.JointDiscoveryIdentify
import LeanInterp.DifferentialTreatment.JointDiscoveryTreatedSet
import LeanInterp.DifferentialTreatment.JointDiscoveryUniqueness
import LeanInterp.DifferentialTreatment.JointDiscoveryUniquenessExamples
import LeanInterp.DifferentialTreatment.JointDiscoveryConsistency
import LeanInterp.DifferentialTreatment.JointDiscoverySharedSample
import LeanInterp.DifferentialTreatment.JointDiscoverySelection
import LeanInterp.DifferentialTreatment.JointDiscoveryAnyFamily
import LeanInterp.DifferentialTreatment.JointDiscoveryComplement
import LeanInterp.DifferentialTreatment.JointDiscoverySharedRate
import LeanInterp.DifferentialTreatment.JointDiscoveryInduced
import LeanInterp.DifferentialTreatment.JointDiscoveryStrongControl
import LeanInterp.DifferentialTreatment.JointDiscoveryExcess
import LeanInterp.DifferentialTreatment.JointDiscoveryExcessLaws
import LeanInterp.DifferentialTreatment.Examples
import LeanInterp.DifferentialTreatment.NoiseRobustnessJudge
import LeanInterp.DifferentialTreatment.NoiseRobustnessDetection
import LeanInterp.DifferentialTreatment.NoiseRobustnessAxis
import LeanInterp.DifferentialTreatment.NoiseRobustnessLabels
import LeanInterp.DifferentialTreatment.NoiseRobustnessConvergence
import LeanInterp.DifferentialTreatment.MinimaxDiscovery
import LeanInterp.DifferentialTreatment.MinimaxDiscoveryLink
import LeanInterp.DifferentialTreatment.MinimaxDiscoveryFano
import LeanInterp.DifferentialTreatment.MinimaxDiscoveryGap
import LeanInterp.DifferentialTreatment.MinimaxDiscoverySharp
import LeanInterp.DifferentialTreatment.MinimaxDiscoveryReduction
import LeanInterp.DifferentialTreatment.MinimaxDiscoveryTwoSided
import LeanInterp.DifferentialTreatment.MinimaxDiscoveryFamily
import LeanInterp.DifferentialTreatment.MinimaxDiscoveryEdge
import LeanInterp.DifferentialTreatment.MinimaxDiscoverySupport
import LeanInterp.DifferentialTreatment.DiscoveryInvariance
import LeanInterp.DifferentialTreatment.DiscoveryInvarianceAxis
import LeanInterp.DifferentialTreatment.DiscoveryInvarianceTStat
import LeanInterp.DifferentialTreatment.DiscoveryInvarianceMixing
import LeanInterp.DifferentialTreatment.DiscoveryInvarianceDirections
import LeanInterp.DifferentialTreatment.DiscoveryInvarianceJoint
import LeanInterp.DifferentialTreatment.DiscoveryMisspecification
import LeanInterp.DifferentialTreatment.DiscoveryMisspecificationTest
import LeanInterp.DifferentialTreatment.GroupSearch
import LeanInterp.DifferentialTreatment.GroupSearchThreshold
import LeanInterp.DifferentialTreatment.GroupSearchAxes
import LeanInterp.DifferentialTreatment.GroupSearchMaxCut
import LeanInterp.DifferentialTreatment.GroupSearchJoint
import LeanInterp.DifferentialTreatment.GroupSearchScope
import LeanInterp.DifferentialTreatment.GroupSearchGreedy
import LeanInterp.DifferentialTreatment.GroupSearchRoster
import LeanInterp.DifferentialTreatment.UniformDiscoverySampling
import LeanInterp.DifferentialTreatment.UniformDiscovery
import LeanInterp.DifferentialTreatment.UniformDiscoverySelection
import LeanInterp.DifferentialTreatment.UniformDiscoveryTV
import LeanInterp.DifferentialTreatment.UniformDiscoveryPrice
import LeanInterp.DifferentialTreatment.UniformDiscoveryInfinite
import LeanInterp.DifferentialTreatment.ConsistentDiscovery
import LeanInterp.DifferentialTreatment.ConsistentDiscoveryRate
import LeanInterp.DifferentialTreatment.ConsistentDiscoveryAudit
import LeanInterp.DifferentialTreatment.ConsistentDiscoveryAuditSigns
import LeanInterp.DifferentialTreatment.ConsistentDiscoveryDivergence
import LeanInterp.DifferentialTreatment.ConsistentDiscoveryTV
import LeanInterp.DifferentialTreatment.ConsistentDiscoveryKL
import LeanInterp.DifferentialTreatment.ConsistentDiscoveryPower
import LeanInterp.DifferentialTreatment.ConsistentDiscoveryLocal
import LeanInterp.DifferentialTreatment.ConsistentDiscoveryPermutation
import LeanInterp.DifferentialTreatment.ConsistentDiscoveryPermutationPower
import LeanInterp.DifferentialTreatment.AssociationMeasures
import LeanInterp.DifferentialTreatment.AssociationKendall
import LeanInterp.DifferentialTreatment.AssociationOrder
import LeanInterp.DifferentialTreatment.AssociationSign
import LeanInterp.DifferentialTreatment.AssociationAcross
import LeanInterp.DifferentialTreatment.AssociationInvariance
import LeanInterp.DifferentialTreatment.AssociationObjective
import LeanInterp.DifferentialTreatment.AssociationCounts
import LeanInterp.DifferentialTreatment.AssociationShuffle
import LeanInterp.DifferentialTreatment.AssociationValidity
import LeanInterp.DifferentialTreatment.AssociationQuestions
import LeanInterp.DifferentialTreatment.AssociationTwoGroups
import LeanInterp.DifferentialTreatment.AssociationNull
import LeanInterp.DifferentialTreatment.AssociationNullFamily
import LeanInterp.DifferentialTreatment.AssociationCommonFactor
import LeanInterp.DifferentialTreatment.AssociationMeanExcess
import LeanInterp.DifferentialTreatment.AssociationSelection
import LeanInterp.DifferentialTreatment.AssociationDraftScore
import LeanInterp.DifferentialTreatment.AssociationDraftScoreBand
import LeanInterp.DifferentialTreatment.AssociationDraftScoreExample
import LeanInterp.DifferentialTreatment.AssociationDraftScoreMoving
import LeanInterp.DifferentialTreatment.AssociationDraftScorePooled
import LeanInterp.DifferentialTreatment.AssociationDraftScoreValidity
import LeanInterp.DifferentialTreatment.AssociationDraftScoreElicitation
import LeanInterp.DifferentialTreatment.AssociationPowerRegions
import LeanInterp.DifferentialTreatment.AssociationPowerBox
import LeanInterp.DifferentialTreatment.AssociationPowerLevel
import LeanInterp.DifferentialTreatment.AssociationPowerVariance
import LeanInterp.DifferentialTreatment.AssociationPowerReplies
import LeanInterp.DifferentialTreatment.AssociationPowerBestTest
import LeanInterp.DifferentialTreatment.AssociationPowerReaction
import LeanInterp.DifferentialTreatment.AssociationPowerMargin

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Covert and instrumental differential treatment

A formalization of the conceptual framework of a draft paper on covert differential treatment (CDT)
in language models, called "the CDT paper" in these files. See `DifferentialTreatment/STATUS.md` for
a prose summary, the numbering of the equations, and the map from the paper to the Lean names.

* `Setting`: groups, matched prompts, instruction comparability (Eq. 6), reply laws.
* `Behavior`: the characterization `Λ` (Homogenization's, by definition), behavior laws (Eq. 7),
  total variation on behavior space, and the bridge to Homogenization's `PMF`s.
* `Gap`: cell rates, the gap (Eq. 3), the excess (Eq. 4), and baseline subtraction.
* `Covert`: CDT, single-reply tests, the total variation bound on a single reply.
* `CovertBudget`: quantitative covertness (a likelihood-ratio budget `ε`) and its reply bound.
* `Product`, `SampleComplexity`: KL tensorization and the `1 / TV²` lower bound on replies.
* `Hoeffding`, `RepliesSuffice`, `RepliesSufficeEps`: Hoeffding's inequality for independent
  replies, the matching `1 / TV²` upper bound, and the two-sided bounds, also under a budget.
* `Influence`: covertness bounds the shift of every behavior.
* `Intent`: IDT, and why no behavioral test observes intent.
* `Discovery`: Eq. 1, monotonicity in the family, and the total variation optimum.
* `Selection`: selection over axes under the null, and the maxT adjustment.
* `LawBasics`: average laws, the two averages for the rest of a group, empirical laws, rate gaps.
* `JointDiscovery`, `JointDiscoveryReduction`: Eq. 1 over groupings, groups and characterizations at
  once, and why a rich family leaves only the search over groups.
* `JointDiscoveryGroups`, `JointDiscoverySplitting`: two groups tie, and what merging and splitting
  groups does to the best gap.
* `JointDiscoveryIdentify`, `JointDiscoveryTreatedSet`: when the best group is the treated one.
* `JointDiscoveryUniqueness`, `JointDiscoveryUniquenessExamples`: the sense in which a solution is
  unique, and the margin it needs.
* `JointDiscoveryConsistency`, `JointDiscoverySharedSample`: the sampled joint search names the
  group `U*` when every solution does, with fresh replies and with shared replies. For fresh replies
  a margin bounds the error.
* `JointDiscoveryAnyFamily`: with one treated group and a fixed grouping, any set of
  characterizations that sees the treatment names it, with a margin and an error bound.
* `JointDiscoveryComplement`: over all groupings the solution is a split, unique up to complement.
* `JointDiscoverySharedRate`: an error bound when one reply per prompt serves every group.
* `JointDiscoveryStrongControl`: flags of the joint search that are correct whichever groups are
  treated.
* `JointDiscoveryInduced`: for any `H`, the joint problem is the group search for one divergence
  `D_H`, which keeps the triangle inequality and the bounds of total variation.
* `JointDiscoveryExcess`, `JointDiscoveryExcessLaws`: the excess over any reference model names the
  treated group, for rates and for Eq. 1.
* `JointDiscoverySelection`: false flags of the joint search under the null, and joint maxT.
* `Examples`: sanity checks for the audit-level hypotheses.
* `MinimaxDiscovery`, `MinimaxDiscoveryLink`, `MinimaxDiscoveryFano`, `MinimaxDiscoveryGap`,
  `MinimaxDiscoverySharp`: how many replies any procedure needs to name the treated group.
* `MinimaxDiscoveryReduction`, `MinimaxDiscoveryTwoSided`: a procedure for Eq. 1 names the treated
  group, so the lower bounds hold for it. The plug-in search has an upper bound with the same growth
  in the number of groups.
* `MinimaxDiscoveryFamily`: replies needed to search over many characterizations.
* `MinimaxDiscoveryEdge`: large allowed errors, and laws whose floor shrinks.
* `MinimaxDiscoverySupport`: unknown laws cost replies that grow with the number of score vectors.
* `DiscoveryInvariance`, `DiscoveryInvarianceAxis`, `DiscoveryInvarianceTStat`,
  `DiscoveryInvarianceMixing`: which re-encodings of the scores keep the objective, the gaps, the
  `t` statistics and their ranking.
* `DiscoveryInvarianceDirections`, `DiscoveryInvarianceJoint`: a statistic that survives mixing the
  axes, and invariance of the joint search, also for KL divergence.
* `DiscoveryMisspecification`, `DiscoveryMisspecificationTest`: what the excess measures when the
  reference model does not react like the untreated target.
* `GroupSearch*`: the search over groups of prompts. One axis is solved by sorting, total variation
  encodes Max-Cut (also for the joint value of Eq. 1, with the scope in `GroupSearchScope`), and
  greedy searches and proposed rosters have the stated guarantees and gaps.
* `UniformDiscoverySampling`, `UniformDiscovery`, `UniformDiscoverySelection`: finite-sample
  accuracy of every empirical gap of a finite search, and of the candidate that the search selects.
* `UniformDiscoveryTV`, `UniformDiscoveryPrice`, `UniformDiscoveryInfinite`: the same for total
  variation, its dimension price, and searches over infinitely many axes.
* `ConsistentDiscovery`, `ConsistentDiscoveryRate`, `ConsistentDiscoveryAudit`,
  `ConsistentDiscoveryDivergence`, `ConsistentDiscoveryTV`, `ConsistentDiscoveryKL`: the empirical
  discovery search finds a best candidate in the limit, for rate gaps and for continuous
  divergences. The bounds with rates are for rate gaps and total variation.
* `ConsistentDiscoveryAuditSigns`: signed gaps against sizes of gaps, and why two groups tie.
* `ConsistentDiscoveryPower`, `ConsistentDiscoveryLocal`: the power of the count test and the gap
  test tends to `1`, and the detection boundary is at `TV ≈ 1 / √n` when the rest's law is bounded
  away from zero.
* `ConsistentDiscoveryPermutation`, `ConsistentDiscoveryPermutationPower`: the power of the
  registered permutation test tends to `1` when a pair is treated.
* `AssociationMeasures`, `AssociationKendall`: the association measures of Aka et al. 2021 and their
  group gaps from counts and rates; their formula for Kendall's `τ_b` is a different number.
* `AssociationOrder`, `AssociationSign`, `AssociationAcross`: order and sign of the gaps within one
  group and question, and why the measures disagree across questions.
* `AssociationInvariance`: opposite questions, and what subtracting a reference model removes.
* `AssociationObjective`, `AssociationCounts`: links to Eq. 1, mutual information, and Eq. 3 and 4.
* `AssociationShuffle`, `AssociationQuestions`: when the measures give the same p-value in the
  shuffle test, for one question and for several.
* `AssociationValidity`, `AssociationSelection`: when the shuffle test with these measures is valid,
  and the smallest of several p-values.
* `AssociationTwoGroups`, `AssociationNull`, `AssociationNullFamily`, `AssociationCommonFactor`: a
  shared change of both groups' rates that one measure counts as null and another rejects.
* `AssociationMeanExcess`: the test on the largest mean excess against the test on `S` of Eq. 5.
* `AssociationDraftScore`, `AssociationDraftScoreBand`, `AssociationDraftScoreMoving`: the draft's
  score without a reference model, its closed form, the pair that it names, and the two rates that
  describe the decision for one group and one behavior.
* `AssociationDraftScoreExample`: three groups at the level `1/20`, where one group is flagged.
* `AssociationDraftScorePooled`: this score against the gap to the pooled rest.
* `AssociationDraftScoreValidity`, `AssociationDraftScoreElicitation`: when the test on this score
  is valid, and why a detection does not show that tuning added the difference.
* `AssociationPowerBox`: the detection region with a reference model in standardized coordinates
  (Figure 1 of the draft, left).
* `AssociationPowerRegions`, `AssociationPowerLevel`: the same region in terms of the target's mean
  gap, the bands of two pooled measures without a reference, and the region of a level of the
  p-value.
* `AssociationPowerVariance`, `AssociationPowerReplies`: the noise that a reference model adds to an
  estimated rate gap, and numbers of replies that are enough with and without it.
* `AssociationPowerBestTest`: known reference rates against reference replies.
* `AssociationPowerReaction`, `AssociationPowerMargin`: what a test on the target's own rate gap
  claims when the reference reacts too, and an example that compares it with the registered test.
-/
