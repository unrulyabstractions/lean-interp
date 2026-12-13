# Status: spectral homogenization

This folder gives a spectral account of homogenization. It builds on the Homogenization library
(retraining, the default behavior, the mean square deviance and its law of total variance), on
ModelCollapse, on the shared spectral tools in `Common`, and on the tilt bridges. The root module
`LeanInterp/SpectralHomogenization.lean` is imported from `LeanInterp.lean`.

Every file builds with no `sorry`, no new axiom and no `native_decide`.

## Summary

Retraining a model on its own outputs is a linear operator. Smoothing a model across prompts is
another. Their spectra separate two symptoms of homogenization that the paper groups together.

**Refitting** draws `M` samples from the model and fits the model to them. Its slow modes are the
low-degree statistics of the profile. The default behavior is the only part that survives
exactly. The order-`d` diversity decays by `∏_{j<d} (1 − j/M)` per round, so higher-order
diversity dies first. Each run becomes peaky, while the average over runs keeps its default.

A **linear filter across prompts** never makes anything peakier. A filter that keeps the prompt
weight keeps the pooled default and the pooled diversity. It moves diversity from between prompts
to within prompts. Its only effect is monoculture: every prompt drifts to one global default.

The **self-consuming chain over prompts** combines the two. The pooled diversity falls by an
exact amount each round, whatever the filter is. The filter decides only whether the peaks are
shared. A mixing filter forms one global norm. Without mixing, local conventions persist.

Peakier normativity needs finite-sample drift or a nonlinear selection, such as a tilt.

This summary states the design. The items table below records what the Lean proves so far.

## How to read

Start with `PromptField.lean`. A **prompt field** is a model across prompts: a weight on prompts
and a response law at each prompt. Its pooled diversity splits as **within** (diversity at single
prompts) plus **between** (disagreement of the per-prompt defaults). The other files read a
dynamics through this split.

* WP-A covers iterated maps on one model: the refit spectrum and selection.
* WP-B covers the self-consuming chain over prompts: drift plus filter.
* WP-C covers linear filters across prompts and kernel learning.

## Items

### WP-A: iterated maps on one model

| Statement | Lean | Status |
|---|---|---|

### WP-B: self-consuming chain over prompts

| Statement | Lean | Status |
|---|---|---|

### WP-C: linear filters and kernel learning

| Statement | Lean | Status |
|---|---|---|
| A prompt field, and its within, between and pooled terms | `PromptField`, `PromptField.within`, `PromptField.between`, `PromptField.pooled`, `PromptField.globalDefault` | definition |
| Pooled equals within plus between | `PromptField.pooled_eq_within_add_between` | proved (from `meanSqDeviance_bind_eq`) |
| Between is nonnegative; within is at most pooled | `PromptField.between_nonneg`, `PromptField.within_le_pooled` | proved |
| A field where within and between are both positive | `PromptField.coinField_split` | proved |

## Hypotheses added

Prompts and responses range over finite types.

## Open

Nothing yet.
