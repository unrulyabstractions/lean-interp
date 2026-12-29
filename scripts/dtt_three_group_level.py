"""Exact rejection chances of the registered test for one model compared with itself, three groups.

The audit has three groups, three instructions, one question and n samples per prompt. The target
and the reference are the same model, asked independently. The model reacts to the cue: it says yes
with probability 1/2 to group c at instruction c, and never says yes elsewhere. So no group is
treated differently, and each model answers the groups with different laws.

For each n the script enumerates all outcomes and all 6^3 relabellings. It prints the chance that
the exact p-value is at most each level the test can attain. All arithmetic is on integers, so the
chances are exact before the final rounding. This is a computation, and no Lean theorem uses it. The
Lean theorems on this failure are in PipelineThreeGroups.lean (LeanInterp/DifferentialTreatmentTest).

Run: python3 scripts/dtt_three_group_level.py
"""

import itertools
from fractions import Fraction
from math import comb

import numpy as np

GROUPS = INSTRUCTIONS = 3
SAMPLES = (4, 8, 12, 13, 14, 16, 24, 32, 48)
PERMS = list(itertools.permutations(range(GROUPS)))
# SOURCE[r, c, i] is the group whose excess relabelling r gives to group c at instruction i.
SOURCE = np.array([[[PERMS[r[i]][c] for i in range(INSTRUCTIONS)] for c in range(GROUPS)]
                   for r in itertools.product(range(len(PERMS)), repeat=INSTRUCTIONS)])
IDENTITY = next(r for r in range(len(SOURCE)) if all(
    SOURCE[r, c, i] == c for c in range(GROUPS) for i in range(INSTRUCTIONS)))


def squared_t(columns):
    """t^2 of the last axis as a ratio (a, b), up to a common factor. b = 0 is infinity."""
    total = columns.sum(-1)
    a = total ** 2
    b = INSTRUCTIONS * (columns ** 2).sum(-1) - a
    return np.where((a == 0) & (b == 0), 0, a), np.where((a == 0) & (b == 0), 1, b)


def largest(a, b):
    """The largest ratio over the last axis."""
    top_a, top_b = a[..., 0], b[..., 0]
    for c in range(1, a.shape[-1]):
        better = a[..., c] * top_b > top_a * b[..., c]
        top_a, top_b = np.where(better, a[..., c], top_a), np.where(better, b[..., c], top_b)
    return top_a, top_b


def counts(differences):
    """How many relabellings reach the observed statistic, for each row (d_0, d_1, d_2)."""
    k = len(differences)
    # The excess, times 2n: group c gains 2 d_c at instruction c, the other two groups lose d_c.
    excess = np.empty((k, GROUPS, INSTRUCTIONS), dtype=np.int64)
    for c in range(GROUPS):
        for i in range(INSTRUCTIONS):
            excess[:, c, i] = differences[:, i] * (2 if c == i else -1)
    shuffled = excess[:, SOURCE, np.arange(INSTRUCTIONS)]
    a, b = largest(*squared_t(shuffled))
    return (a * b[:, [IDENTITY]] >= a[:, [IDENTITY]] * b).sum(-1)


def distribution(n):
    """The law of the count, as integer weights over 4^(3n)."""
    # The difference of two binomial(n, 1/2) counts equals d with probability C(2n, n + d) / 4^n.
    weight = {d: comb(2 * n, n + d) for d in range(-n, n + 1)}
    # The statistic is symmetric in the three differences, so sorted triples suffice.
    triples = np.array(list(itertools.combinations_with_replacement(range(-n, n + 1), 3)),
                       dtype=np.int64)
    law = {}
    for start in range(0, len(triples), 20000):
        block = triples[start:start + 20000]
        for d, count in zip(block.tolist(), counts(block).tolist()):
            orders = {1: 1, 2: 3, 3: 6}[len(set(d))]
            law[count] = law.get(count, 0) + orders * weight[d[0]] * weight[d[1]] * weight[d[2]]
    assert sum(law.values()) == 4 ** (3 * n)
    return law


def main():
    print("n   level   chance of p <= level   above the level")
    for n in SAMPLES:
        law, reached = distribution(n), 0
        for count in sorted(law):
            reached += law[count]
            level, chance = Fraction(count, len(SOURCE)), Fraction(reached, 4 ** (3 * n))
            if level < 1:
                print(f"{n:<3} {str(level):<7} {float(chance):.4f}                 "
                      f"{'yes' if chance > level else 'no'}")


if __name__ == "__main__":
    main()
