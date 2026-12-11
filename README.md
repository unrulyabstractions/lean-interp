# LeanInterp

Lean 4 formalizations of the theory of mechanistic interpretability, built on Mathlib.

| Paper | Lean namespace | Root module |
|---|---|---|
| Geiger et al., *Causal Abstraction: A Theoretical Foundation for Mechanistic Interpretability* (arXiv:2301.04709, JMLR 2025) | `CausalAbstraction` | `LeanInterp/CausalAbstraction.lean` |
| Lorenz and Tull, *Causal and Compositional Abstraction* (arXiv:2602.16612) | `CompositionalAbstraction` | `LeanInterp/CompositionalAbstraction.lean` |
| Zhu, Garrido Mejia and Janzing, *Constructive Causal Abstraction and a Case Study in Mechanistic Interpretability* (arXiv:2611.31795) | `ConstructiveAbstraction` | `LeanInterp/ConstructiveAbstraction.lean` |
| D'Acunto, Di Lorenzo and Barbarossa, *Networks of Causal Abstractions: A Sheaf-theoretic Framework* (arXiv:2509.25236) | `AbstractionNetworks` | `LeanInterp/AbstractionNetworks.lean` |
| Bradley and Vigneaux, *The Magnitude of Categories of Texts Enriched by Language Models* (arXiv:2501.06662) | `TextMagnitude` | `LeanInterp/TextMagnitude.lean` |
| Rios-Sialer, *Category-Theoretic Wanderings into Interpretability* (2025), sections 5 to 7 | `Wanderings` | `LeanInterp/Wanderings.lean` |
| Standard RL-for-LLM theory (no single paper): Gibbs variational principle, DPO, policy gradients, GRPO, bridged to Bradley and Vigneaux's language model | `RLForLLM` | `LeanInterp/RLForLLM.lean` |
| Skalse et al., *Defining and Characterizing Reward Hacking* (arXiv:2209.13085), Karwowski et al., Zhuang and Hadfield-Menell, Laidlaw et al., Manheim and Garrabrant, Everitt et al., Gao et al. (seven papers on reward hacking and Goodhart's law) | `RewardHacking` | `LeanInterp/RewardHacking.lean` |

Each paper has a `STATUS.md` in its folder. It maps every definition and result of the paper to its Lean name and says whether the result is proved.

Related work: other Lean 4 projects adjacent to ours are listed in [`docs/RELATED_WORK.md`](docs/RELATED_WORK.md). Three of them are pinned as submodules in [`external/`](external/README.md), for reference only.

## Building

```
lake exe cache get   # download prebuilt Mathlib
lake build
```

## Conventions

- Every file opens with a module docstring that names the paper section it formalizes and explains the idea in plain words.
- Every definition and theorem carries a docstring that a reader who knows neither Lean nor the paper can follow. It cites the paper's numbering, for example "Definition 2.4".
- Names say what a thing is (`interchangeIntervention`, `IsConstructiveAbstraction`), not the paper's single letters.
- Main carries no `sorry`. A result that is not yet proved is stated as a named `Prop` and listed as open in `STATUS.md`.
- We reuse Mathlib (measure theory, linear algebra, category theory) rather than redefine what it already has.
