import LeanInterp.Bridges.CausalModelsLinear
import LeanInterp.Bridges.CausalModelsCLCA
import LeanInterp.Bridges.CausalModelsCLCASanity
import LeanInterp.Bridges.CausalModelsZhu

-- This file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Bridges between the causal models of the four papers

Four formalizations in this library define causal models. Geiger et al. (`CausalAbstraction`)
define a causal model as a family of mechanisms, and Lorenz and Tull (`CompositionalAbstraction`)
already build their open models on it. Zhu, Garrido Mejia and Janzing (`ConstructiveAbstraction`)
add an exogenous noise. D'Acunto, Di Lorenzo and Barbarossa (`AbstractionNetworks`) mix several
causal models and abstract them with linear maps. The linear models of the last two papers share
one definition, `LeanInterp.LinearSCM` in `LeanInterp/Common/LinearSCM.lean`.

The bridges are split by topic.

* `CausalModelsLinear`: a linear SCM with a frozen noise is a Geiger causal model, and the Geiger
  models with affine mechanisms are exactly these. Hard and soft interventions agree.
* `CausalModelsCLCA`: a CLCA of D'Acunto et al. is a Geiger alignment. With the abstracted noise,
  it is a Geiger constructive abstraction exactly when it commutes with the mechanisms,
  `Vᵀ A = Ā Vᵀ`. This holds configuration by configuration for linear MCMs. The reversed chain
  satisfies the CLCA on laws and is no constructive abstraction for any noise.
* `CausalModelsCLCASanity`: non-degenerate instances of every hypothesis.
* `CausalModelsZhu`: ZGJ models are noise-indexed families of Geiger models, and their
  interventions are Geiger interventionals. The three linear notions of abstraction coincide under
  a mechanism-level CLCA and differ on the reversed chain.
-/
