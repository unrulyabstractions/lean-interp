import LeanInterp.RewardHacking.Hackability
import LeanInterp.RewardHacking.Impossibility
import LeanInterp.RewardHacking.FinitePolicySets
import LeanInterp.RewardHacking.Skalse
import LeanInterp.RewardHacking.SkalseSanity
import LeanInterp.RewardHacking.Zhuang
import LeanInterp.RewardHacking.Goodhart
import LeanInterp.RewardHacking.GoodhartSanity
import LeanInterp.RewardHacking.Scaling
import LeanInterp.RewardHacking.RewardTampering
import LeanInterp.RewardHacking.RewardTamperingPaths
import LeanInterp.RewardHacking.RewardTamperingExample

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Reward hacking and Goodhart's law

Formalizations of the theory of reward hacking. Each file's module docstring names the paper
section it follows, and `RewardHacking/STATUS.md` lists every claim with its status.

* `Hackability`, `Impossibility`, `FinitePolicySets`, `Skalse`: Skalse et al. (2022),
  *Defining and Characterizing Reward Hacking*.
* `Zhuang`: Zhuang and Hadfield-Menell (2020), *Consequences of Misaligned AI*.
* `Goodhart`: Manheim and Garrabrant (2018), *Categorizing Variants of Goodhart's Law*.
* `RewardTampering*`: Everitt et al. (2021), *Reward Tampering Problems and Solutions in
  Reinforcement Learning: A Causal Influence Diagram Perspective*.
* `Scaling`: Gao, Schulman and Hilton (2022), *Scaling Laws for Reward Model
  Overoptimization*, empirical fits only.
-/
