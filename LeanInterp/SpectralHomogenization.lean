import LeanInterp.SpectralHomogenization.PromptField
import LeanInterp.SpectralHomogenization.FilterTransfer
import LeanInterp.SpectralHomogenization.KernelGD
import LeanInterp.SpectralHomogenization.FisherBias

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
-/
