import LeanInterp.Bridges.LLMGeigerModel
import LeanInterp.Bridges.LLMGeigerMethods
import LeanInterp.Bridges.LLMGeigerAbstraction

-- The umbrella file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Bridge: the internals of a transformer as a Geiger causal model

* `LLMGeigerModel`: variables are activations, mechanisms are layers. The prompted model has one
  solution, the run of the transformer.
* `LLMGeigerMethods`: activation patching of a whole layer gives the source's logits, and
  steering the last stream vector multiplies next-symbol odds by a fixed factor.
* `LLMGeigerAbstraction`: an exact abstraction onto an algorithm fixes the next-symbol
  distribution on a prompt, and the text distance of Bradley and Vigneaux on the intervals where
  the abstraction is exact.
-/
