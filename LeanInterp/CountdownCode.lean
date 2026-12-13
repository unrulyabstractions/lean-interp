import LeanInterp.CountdownCode.Rewards
import LeanInterp.CountdownCode.Harness
import LeanInterp.CountdownCode.Filtering
import LeanInterp.CountdownCode.TiltShare
import LeanInterp.CountdownCode.Population
import LeanInterp.CountdownCode.PlainPG
import LeanInterp.CountdownCode.Penalty
import LeanInterp.CountdownCode.Metrics
import LeanInterp.CountdownCode.Kappa

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Countdown-Code: reward hacking seeded by SFT and amplified by RL

Khalifa, Khan, Tafveez, Peng and Wang, *Countdown-Code: A Testbed for Studying The Emergence and
Generalization of Reward Hacking in RLVR* (arXiv 2603.07084). The paper is empirical. We formalize
its reward and selection structure, the mechanisms behind its claims, and the places where the
printed definitions do not support a claim. See `CountdownCode/STATUS.md` for the list.

* `Rewards`: the proxy, true and penalized rewards (Eqs. 1 to 3) and the detector penalty of
  Table 2.
* `Harness`: the printed `test.py` accepts `(2**3)*4` and `4.5*2`, so "hacking equals file
  tampering" and "the true reward enforces the standard rules" cannot both hold.
* `Filtering`: keeping passing teacher traces divides the hack mass by the pass rate.
* `TiltShare`, `Population`: the exact RL optimum keeps each prompt's hack share among passes,
  yet can raise the pooled share across prompts.
* `PlainPG`: plain policy gradient, and GRPO in expectation, favor the likelier of two tied
  outputs at every step.
* `Penalty`: a flat penalty below `1` still pays for hacking on hard prompts; clean SFT removes
  hacking from the exact optimum.
* `Metrics`, `Kappa`: the conditional hacking rate is not monotone, the ablation cannot separate
  ratio from count, and six cells of Table 4 are infeasible for binary Cohen's kappa.
-/
