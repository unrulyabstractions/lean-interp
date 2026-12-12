import LeanInterp.Homogenization.Behavior
import LeanInterp.Homogenization.Deviance
import LeanInterp.Homogenization.Profile
import LeanInterp.Homogenization.Axes
import LeanInterp.Homogenization.Binary
import LeanInterp.Homogenization.Examples
import LeanInterp.Homogenization.AppendixB
import LeanInterp.Homogenization.Escort
import LeanInterp.Homogenization.PlugIn
import LeanInterp.Homogenization.AxisProperties
import LeanInterp.Homogenization.AxisCovariance
import LeanInterp.Homogenization.AxisWhitening
import LeanInterp.Homogenization.AxisExamples
import LeanInterp.Homogenization.AxisTilt
import LeanInterp.Homogenization.Renyi
import LeanInterp.Homogenization.Dynamics
import LeanInterp.Homogenization.PopulationsVariance
import LeanInterp.Homogenization.PopulationsBudgets
import LeanInterp.Homogenization.PopulationsGroup
import LeanInterp.Homogenization.PopulationsDrift
import LeanInterp.Homogenization.PopulationsDriftLaw
import LeanInterp.Homogenization.PopulationsNorms
import LeanInterp.Homogenization.AxisPartitions
import LeanInterp.Homogenization.AxisPartitionRank
import LeanInterp.Homogenization.AxisPartitionExamples
import LeanInterp.Homogenization.AxisPseudoInverse
import LeanInterp.Homogenization.AxisEffective
import LeanInterp.Homogenization.AxisWhiteningPinv
import LeanInterp.Homogenization.AxisEffectiveBounds
import LeanInterp.Homogenization.AxisEffectiveExamples
import LeanInterp.Homogenization.Measurement
import LeanInterp.Homogenization.MeasurementBinary
import LeanInterp.Homogenization.MeasurementNoise
import LeanInterp.Homogenization.MeasurementNoiseMean
import LeanInterp.Homogenization.Simpson
import LeanInterp.Homogenization.JudgeError
import LeanInterp.Homogenization.JudgeErrorBinary
import LeanInterp.Homogenization.JudgeErrorRanking
import LeanInterp.Homogenization.JudgeErrorExamples
import LeanInterp.Homogenization.JudgeErrorConvergence
import LeanInterp.Homogenization.JudgeErrorTV
import LeanInterp.Homogenization.JudgeErrorHoeffding

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Formalization of Rios-Sialer, *The Homogenization Problem in LLMs*

This folder formalizes the formal core of the position paper: behavior characterization, default
behavior, deviance, the two symptoms of homogenization and the small checkable claims around
them. See `LeanInterp/Homogenization/STATUS.md` for the paper map, the gaps and the proposed
precise readings.

* `Behavior`: Eqs. 1 to 7.
* `Deviance`: Eqs. 8, 10, 11, 13 and the bounds on the deviance.
* `Profile`: Eq. 12, the entropy of the profile and `exp H`.
* `Axes`: duplicated and negated axes.
* `Binary`: median, mode, Gini-Simpson, and the toxicity example.
* `Examples`: four modes against a split, and the nurse case study.
* `Escort`: the escort power mean family of Appendix B.5.
* `PlugIn`: the plug-in estimate of the expected deviance is biased.
* `AppendixB`: consistency in the limit and the convex hull test.
* `AxisProperties`: linear and affine independence of the axes; invariances of the deviance and
  the profile entropy under negating, permuting and duplicating axes.
* `AxisCovariance`: covariance of axes, the covariance matrix and its rank.
* `AxisWhitening`: the whitened (Mahalanobis) deviance and its affine invariance.
* `AxisExamples`, `AxisTilt`: counterexamples on a few responses.
* `Renyi`: Appendix B.6, deviance as relative entropy.
* `Dynamics`: Appendix B.7, pull, drift, potential, currents, sinks and forking.
* `PopulationsVariance`, `PopulationsBudgets`, `PopulationsGroup`, `PopulationsDrift`,
  `PopulationsDriftLaw`,
  `PopulationsNorms`: Appendix B.9, from one model to a population of agents.
* `AxisPartitions`: affine independence up to the relations of declared partitions.
* `AxisPartitionRank`: covariance rank plus the dimension of the affine relations on the support
  is the number of axes.
* `AxisPartitionExamples`: the nurse partition, three blocks, and counterexamples.
* `AxisPseudoInverse`: the pseudo-inverse of a covariance matrix, the whitened spread, its trace
  and its participation ratio.
* `AxisEffective`: a graded, encoding-free effective number of axes against a reference model.
* `AxisWhiteningPinv`: the whitened deviance with a pseudo-inverse, invariant under duplication.
* `AxisEffectiveBounds`: the effective number of axes lies between `1` and the covariance rank;
  the graded count, the minimum of the whitened variance and the effective number.
* `AxisEffectiveExamples`: the even split and its duplicate; a tilt on three responses.
* `Measurement`: the pairwise identity, an unbiased U-statistic for `E[∂²]`, and the plug-in bias
  `1 - 1/N`.
* `MeasurementBinary`: the plug-in bias of `E[∂]` on a binary axis for every `N`.
* `MeasurementNoise`: a noisy judge adds the mean noise variance to `E[∂²]`; the two-judgment
  correction; clipping breaks both.
* `MeasurementNoiseMean`: bounds on the unsquared `E[∂]` under noise.
* `Simpson`: pooled prompts; the law of total variance (within plus between) and Simpson's
  reversal for homogenization.
* `JudgeError`: a judge as a channel; the exact effect of judge bias and variance on `E[∂²]`.
* `JudgeErrorBinary`: misclassification rates, the observed prevalence, Rogan-Gladen, a bound.
* `JudgeErrorRanking`: when judge error keeps or reverses the order of two models.
* `JudgeErrorExamples`: a judge can hide or invent homogenization; thresholding; clipping.
* `JudgeErrorConvergence`: `N` responses and `k` judgments; the bias floor; a corrected estimate.
* `JudgeErrorTV`: data processing through the judge, in total variation and KL divergence.
* `JudgeErrorHoeffding`: Hoeffding's inequality through a judge concentrates on `μ + E[b]`.
-/
