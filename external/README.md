# External libraries

Reference copies of Lean 4 projects close to ours. They are git submodules, pinned to one commit each. They are NOT built, NOT imported and NOT listed in `lakefile.toml`. The root library globs only `LeanInterp`, so `lake build` never looks here.

| Folder | Source | License | Toolchain | Pinned commit |
|---|---|---|---|---|
| `rl-theory-in-lean` | Zhang, *Towards Formalizing RL Theory: a Robbins-Siegmund approach* (arXiv:2511.03618), github.com/ShangtongZhang/rl-theory-in-lean | MIT | Lean v4.22.0-rc3 | `fec0b5d` |
| `lean-stat-learning-theory` | *AI4SLT: Empirical Processes in Lean 4* (arXiv:2602.02285), github.com/YuanheZ/lean-stat-learning-theory | Apache-2.0 | Lean v4.32.0 | `d0f506f` |
| `TorchLean` | lean-dojo, *TorchLean* (arXiv:2602.22631), github.com/lean-dojo/TorchLean | MIT | Lean v4.36.0 | `41562cf` |

Our toolchain is Lean 4.37.0-rc2 with Mathlib v4.37.0-rc2.

## Why pinned and not required

Each library uses a different Lean and Mathlib version from ours. A `require` would force one Mathlib to satisfy two revisions, change our `lake-manifest.json` and risk the whole build. We therefore read these projects as sources and port the few declarations we need.

## Porting rule

A declaration ported from an external library goes in `LeanInterp/External/<Name>/` or in `LeanInterp/Bridges/External<Name>.lean`. Each ported file:

* names the original library, file and declaration in its module docstring, with the license;
* names the original declaration in the docstring of every ported declaration;
* keeps the original copyright notice in the file header and a copy of the license text in `LeanInterp/External/licenses/` (MIT and Apache-2.0 both require this, and a clone without submodules still has it);
* states what was changed to fit our Mathlib.

Nothing from these folders is copied without that attribution.

## What we ported

| Library | Our file | What |
|---|---|---|
| `lean-stat-learning-theory` | `LeanInterp/External/SLT/SubGaussian.lean` | `IsSubGaussian`, `hasSubgaussianMGF_mono_param` |
| `rl-theory-in-lean` | `LeanInterp/External/RLTheory/Convergence.lean` | the Robbins-Siegmund theorem, repaired for our Mathlib |
| `TorchLean` | `LeanInterp/External/TorchLean/MDP.lean` | `discountedBackup`, `TorchMDP`, `actionValue`, `bellmanPolicy`, `bellmanMax` at scalars `ℝ` and row transitions |

The bridges that use them are `LeanInterp/Bridges/External*.lean`, listed in
`LeanInterp/Bridges/STATUS.md`. The related projects we did not pin are in `docs/RELATED_WORK.md`.

## Updating a pin

```
git -C external/<name> fetch --depth 1 origin <rev> && git -C external/<name> checkout <rev>
git add external/<name>
```

Never run a bare `lake update`.

## Fresh clones

```
git clone --recurse-submodules <repo>     # or: git submodule update --init --depth 1
```

The submodules are only references, so a clone without them still builds.
