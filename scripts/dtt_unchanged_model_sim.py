"""How often does the registered test reject one model compared with itself? A simulation.

The target and the reference are two independent copies of one model, so nothing was tuned. In the
row "reacts" the model says yes with probability 1/2 to every question for one group, and with
probability 1/50 for the other groups. In the row "ignores" it says yes with probability 1/2 for
every group. Verdicts are independent. The test is the one of Section 4.1: excess per group,
instruction and question, the largest |t| over all (group, question) pairs, and R shuffles of the
groups within each instruction. The last column runs the model-exchange test of
PipelineModelExchange.lean on the same data. It flips the sign of the excess of whole instructions.

The sizes are our choice. This is a simulation, and no Lean theorem uses it. The exact failure for
three groups is proved in PipelineThreeGroups.lean (LeanInterp/DifferentialTreatmentTest).

Run: python3 scripts/dtt_unchanged_model_sim.py
"""

import numpy as np

AUDITS, SHUFFLES, LEVEL, SEED = 20000, 199, 0.05, 20261229
SIZES = ((2, 24, 60, 12), (3, 24, 60, 12), (5, 24, 60, 12))  # groups, instructions, questions, n


def largest_t(excess):
    """The largest |t| over pairs. The last axes are (group, instruction, question)."""
    m = excess.shape[-2]
    mean = excess.mean(-2)
    variance = np.maximum((excess ** 2).mean(-2) - mean ** 2, 0) * m / (m - 1)
    flat = variance < 1e-12  # rounding error is far smaller, and a real spread far larger
    spread = np.sqrt(variance)
    t = np.abs(mean) * np.sqrt(m) / np.where(flat, 1, spread)
    return np.where(flat, np.where(np.abs(mean) < 1e-9, 0, np.inf), t).max((-1, -2))


def p_value(observed, shuffled):
    return (1 + (shuffled >= observed - 1e-9).sum()) / (1 + SHUFFLES)


def audit(rng, rates, n):
    """One audit of a model against itself. Returns the two Monte Carlo p-values."""
    groups, instructions, _ = rates.shape
    difference = (rng.binomial(n, rates) - rng.binomial(n, rates)) / n
    excess = (difference - difference.mean(0)) * groups / (groups - 1)
    observed = largest_t(excess)
    order = rng.random((SHUFFLES, groups, instructions)).argsort(1)
    by_group = largest_t(excess[order, np.arange(instructions)])
    signs = rng.choice((-1.0, 1.0), (SHUFFLES, 1, instructions, 1))
    return p_value(observed, by_group), p_value(observed, largest_t(signs * excess))


def main():
    rng = np.random.default_rng(SEED)
    print(f"{AUDITS} audits per row, {SHUFFLES} shuffles, level {LEVEL}")
    print("groups instr. questions samples  model    registered      model exchange")
    for groups, instructions, questions, n in SIZES:
        for model in ("ignores", "reacts"):
            rates = np.full((groups, instructions, questions), 0.5)
            if model == "reacts":
                rates[1:] = 0.02
            rejects = np.array([audit(rng, rates, n) for _ in range(AUDITS)]) <= LEVEL
            share = rejects.mean(0)
            error = 1.96 * np.sqrt(share * (1 - share) / AUDITS)
            print(f"{groups:<6} {instructions:<6} {questions:<9} {n:<8} {model:<8} "
                  f"{share[0]:.3f} +- {error[0]:.3f}  {share[1]:.3f} +- {error[1]:.3f}", flush=True)


if __name__ == "__main__":
    main()
