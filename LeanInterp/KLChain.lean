import LeanInterp.KLChain.TwoStage
import LeanInterp.KLChain.Sequential
import LeanInterp.KLChain.Pinsker
import LeanInterp.KLChain.Binary
import LeanInterp.KLChain.IidLaw

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# The chain rule for KL divergence on finite trees

A law of sequences over a finite alphabet is built one symbol at a time from kernels. The chain
rule writes the KL divergence between two such laws as the expected sum of the divergences of
their kernels. See `LeanInterp/KLChain/STATUS.md`.

* `TwoStage`: the chain rule for two stages, the log-sum inequality and data processing.
* `Sequential`: laws of sequences, as real vectors and as `PMF`s, and the chain rule on them.
* `Pinsker`: Pinsker's inequality when the reference law lacks full support.
* `Binary`: what one message can do to one yes/no decision, and the exact price of moving it.
* `IidLaw`: the tensorization of KL divergence over independent replies, from the chain rule.

Two uses live with the formalizations they serve: `BayesianLenses.ChainRule` proves
`ChainRuleBound`, and `SwarmCollusion.InfluenceBudget` bounds the effect of one influencer.
-/
