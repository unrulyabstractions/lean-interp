import LeanInterp.SpectralHomogenization.PromptField
import LeanInterp.SpectralHomogenization.FilterTransfer
import LeanInterp.SpectralHomogenization.KernelGD
import LeanInterp.SpectralHomogenization.FisherBias
import LeanInterp.SpectralHomogenization.RefitSpectrum
import LeanInterp.SpectralHomogenization.RefitProjection
import LeanInterp.SpectralHomogenization.TwoNameTiltMap
import LeanInterp.SpectralHomogenization.TwoNameTiltNormative
import LeanInterp.SpectralHomogenization.EscortLinearization
import LeanInterp.SpectralHomogenization.TiltPowerMethod
import LeanInterp.SpectralHomogenization.Eigenlearning
import LeanInterp.SpectralHomogenization.FreshDataResolvent
import LeanInterp.SpectralHomogenization.RetainedModes
import LeanInterp.SpectralHomogenization.PromptChain
import LeanInterp.SpectralHomogenization.PooledDrift
import LeanInterp.SpectralHomogenization.Malecot
import LeanInterp.SpectralHomogenization.EffectiveSize
import LeanInterp.SpectralHomogenization.ExchangeableMixing
import LeanInterp.SpectralHomogenization.SeparateFixation
import LeanInterp.SpectralHomogenization.MalecotSpectrum
import LeanInterp.SpectralHomogenization.ChainFilter
import LeanInterp.SpectralHomogenization.ReversibleSpectral
import LeanInterp.SpectralHomogenization.FilterRate
import LeanInterp.SpectralHomogenization.LearnedKernel
import LeanInterp.SpectralHomogenization.DoublyStochastic
import LeanInterp.SpectralHomogenization.ArrangementRefit
import LeanInterp.SpectralHomogenization.ArrangementSlots
import LeanInterp.SpectralHomogenization.ArrangementExamples
import LeanInterp.SpectralHomogenization.ArrangementOrderFour

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Spectral homogenization

This root file imports the spectral account of homogenization. See
`LeanInterp/SpectralHomogenization/STATUS.md`.

Retraining a model on its own outputs is a linear operator. So is smoothing a model across
prompts. Their spectra separate two symptoms of homogenization. Refitting on finite samples
makes each run peaky. A filter across prompts makes every prompt drift to one global default.

* `PromptField`: a model across prompts, and the split of pooled diversity into within and
  between.
* `FilterTransfer`: a stationary filter across prompts keeps the pooled diversity, moves it from
  between to within, and never makes a profile peakier.
* `KernelGD`: kernel gradient descent fits each eigenmode on its own clock; the residual is heat
  diffusion.
* `FisherBias`: linearized cross-entropy is kernel gradient descent with the Fisher matrix, so
  rare outputs are learned last.
* `RefitSpectrum`: refitting on `m` own samples multiplies the order-`d` diversity by
  `∏_{j<d} (1 - j/m)`, so higher-order diversity dies first.
* `RefitProjection`: iterated refitting converges to the vertex projection `∑ᵢ pᵢ f(δᵢ)` at the
  rate `(1 - 1/m)^t` times the Gini-Simpson index.
* `TwoNameTiltMap`, `TwoNameTiltNormative`: on two names the deviance tilt is the log-odds map
  `l ↦ l - β tanh(l/2)`. It returns to balance for `0 < β < 4`, flips between two peaks for
  `β > 4`, and kills diversity at the rate `e^{-|β| t}` for `β < 0`.
* `EscortLinearization`: filter, then sharpen with an escort power `r`. At the flat state the
  linearization is `r` times the filter, so the consensus mode grows first, exactly when `r > 1`.
* `TiltPowerMethod`: generate-then-tilt is the power method for `K diag(e^{β r})`, and every cycle
  bounds its spectral radius from below.
* `Eigenlearning`: with `n` training prompts and a ridge, a kernel learner has a total
  learnability budget of at most `n`.
* `FreshDataResolvent`: with a share of fresh data, the mean of the self-consuming chain
  converges to a resolvent filter of the data that keeps its global default.
* `RetainedModes`: retained-mode counts and powers of the map's own spectrum fall; graded
  measures of a behavior field need not.
* `PromptChain`: the self-consuming chain over prompts. Each prompt refits on `M` samples, then a
  filter mixes the prompts.
* `PooledDrift`: one round lowers the pooled `E[∂²]` by exactly `(1/M) ∑ₓ π(x)² V(x)`, for every
  characterization and every stationary filter.
* `Malecot`: the expected disagreement matrix follows the exact linear Malécot recursion.
* `EffectiveSize`: under Doeblin mixing the pooled diversity decays between two geometric rates,
  so one global norm forms.
* `ExchangeableMixing`: for the exchangeable filter, within and between evolve by an exact
  two-by-two matrix.
* `SeparateFixation`: without mixing, or with a periodic filter, local conventions persist.
* `MalecotSpectrum`: the spectrum of the Malécot operator, and its exact antisymmetric
  eigenvectors.
* `ChainFilter`: the chain's matrix filter is the field filter of `FilterTransfer`.
* `ReversibleSpectral`: a reversible kernel is symmetric in the weighted inner product, so it has
  a modal expansion, and its second eigenvalue bounds how fast it contracts mean-zero functions.
* `FilterRate`: a stationary filter shrinks between by `c^{2t}`, exactly mode by mode when it is
  reversible.
* `LearnedKernel`: a kernel learned with itself as learning kernel keeps the stationary law,
  shrinks every mode, and its powers erase prompt dependence; it can have negative entries.
* `DoublyStochastic`: doubly stochastic smoothing never lowers Gini-Simpson or Shannon
  diversity; a reversible kernel contracts KL and `χ²` toward its stationary law.
* `ArrangementRefit`, `ArrangementSlots`, `ArrangementExamples`, `ArrangementOrderFour`: laws on
  arrangements of shared components. Refitting keeps every marginal on average and lumps any set
  of tuples to a two-type chain. Joint structure of order two and three decays at the refit rate
  on average, and so does the classical order-four statistic. Recombination keeps the marginals,
  fades order-`s` structure by `ρ^s` and reaches unseen arrangements of seen atoms. Two laws can
  share every lower marginal and have disjoint supports.
-/
