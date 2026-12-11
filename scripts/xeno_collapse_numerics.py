"""Exact numerics for "can xeno-reproduction stop model collapse?".

A model over n names is a probability vector p. One round draws m names from p, refits to the
empirical frequencies p_hat, then applies a refit map F: p_next = F(p_hat). The chain on models is
a chain on the count vectors of the m draws, so we compute it exactly by enumerating every count
composition of m into n parts.

Two refit maps:
  mixing:  F(q) = (1 - u) q + u / n            (mutation-drift balance)
  tilt:    F(q)_i ∝ q_i exp(beta * d_q(i))      (xeno tilt by the stray reward)
where d_q(i) = RMS(e_i - q) is the deviance of name i from the default q under one-hot name axes.

Part A checks the mixing recursion E[GS'] = (1-u)^2 (1-1/m) GS + (1-1/n) u (2-u) in exact
rationals and prints the stationary level GS*. Part B runs the tilt chain in floating point and
reports absorption: the one-round absorption probability sum_i p_i^m, the survival probability
after k rounds, E[GS_k], the expected absorption time and the bound n^(m-1). Part C searches
for the tilt strength that delays collapse the most.

Run: python3 scripts/xeno_collapse_numerics.py
"""

from fractions import Fraction as Fr
from itertools import product
from math import comb, exp, factorial, sqrt

import numpy as np


def compositions(m, n):
    """All count vectors of m draws over n names."""
    if n == 1:
        yield (m,)
        return
    for first in range(m + 1):
        for rest in compositions(m - first, n - 1):
            yield (first,) + rest


def multinomial_prob(counts, p):
    """Probability of the count vector under m independent draws from p (exact if p rational)."""
    m = sum(counts)
    coef = factorial(m)
    for c in counts:
        coef //= factorial(c)
    out = coef
    for c, pi in zip(counts, p):
        out = out * pi ** c
    return out


def gini_simpson(p):
    return 1 - sum(x * x for x in p)


# ---------------------------------------------------------------- Part A: mixing, exact rationals

def mix(q, u):
    n = len(q)
    return tuple((1 - u) * x + u / n for x in q)


def check_mixing():
    print("Part A: mixing at rate u. Exact check of the one-round recursion.")
    bad = 0
    tested = 0
    for n in (2, 3, 4):
        for m in (1, 2, 3, 5):
            for u in (Fr(0), Fr(1, 10), Fr(1, 2), Fr(1)):
                for p in [tuple(Fr(1, n) for _ in range(n)),
                          tuple(Fr(k + 1, n * (n + 1) // 2) for k in range(n))]:
                    lhs = sum(multinomial_prob(c, p) * gini_simpson(mix(tuple(Fr(x, m) for x in c), u))
                              for c in compositions(m, n))
                    rhs = (1 - u) ** 2 * (1 - Fr(1, m)) * gini_simpson(p) + (1 - Fr(1, n)) * u * (2 - u)
                    tested += 1
                    if lhs != rhs:
                        bad += 1
                        print("  MISMATCH", n, m, u, p, lhs, rhs)
    print(f"  {tested} cases checked exactly, {bad} mismatches")
    print("  GS* = (1-1/n) u (2-u) / (1 - (1-u)^2 (1-1/m))")
    for n, m in ((2, 2), (2, 10), (10, 100)):
        for u in (Fr(1, 100), Fr(1, 10), Fr(1, 2)):
            gs = (1 - Fr(1, n)) * u * (2 - u) / (1 - (1 - u) ** 2 * (1 - Fr(1, m)))
            print(f"  n={n:3d} m={m:4d} u={str(u):5s} GS*={str(gs):>22s} = {float(gs):.6f}"
                  f"  (max 1-1/n = {1 - 1 / n:.3f})")
    # rate needed for a target diversity g: (1-u)^2 = (1-G)/(1-G q), G = g/(1-1/n), q = 1-1/m
    print("  mixing rate for a target GS* = g:  u = 1 - sqrt((1-G)/(1-G(1-1/m))), G = g/(1-1/n)")
    for n, m in ((2, 10), (10, 100), (100, 1000)):
        for g in (0.1, 0.5, 0.8):
            G = g / (1 - 1 / n)
            if G >= 1:
                continue
            u = 1 - sqrt((1 - G) / (1 - G * (1 - 1 / m)))
            print(f"  n={n:4d} m={m:5d} target g={g:.2f}: u = {u:.6f}")


# ---------------------------------------------------------------- Part B: tilt, floating point

def stray_tilt(q, beta):
    n = len(q)
    s2 = sum(x * x for x in q)
    # RMS(e_i - q)^2 = ((1 - q_i)^2 + s2 - q_i^2) / n = (1 - 2 q_i + s2) / n
    dev = [sqrt(max(0.0, (1 - 2 * x + s2) / n)) for x in q]
    w = [x * exp(beta * d) for x, d in zip(q, dev)]
    z = sum(w)
    return tuple(x / z for x in w)


def tilt_chain(n, m, beta):
    states = list(compositions(m, n))
    index = {c: i for i, c in enumerate(states)}
    S = len(states)
    T = np.zeros((S, S))
    models = []
    for c in states:
        p = stray_tilt(tuple(x / m for x in c), beta)
        models.append(p)
        for c2 in states:
            T[index[c], index[c2]] = multinomial_prob(c2, p)
    absorbing = [i for i, c in enumerate(states) if max(c) == m]
    return states, index, T, models, absorbing


def analyse_tilt(n, m, beta, rounds=(1, 10, 100, 1000)):
    states, index, T, models, absorbing = tilt_chain(n, m, beta)
    S = len(states)
    # point masses absorbing?
    for a in absorbing:
        assert abs(T[a, a] - 1.0) < 1e-12, "point mass not absorbing"
    # start: uniform model p0, first draw
    p0 = tuple(1.0 / n for _ in range(n))
    dist = np.array([multinomial_prob(c, p0) for c in states])
    gs_model = np.array([gini_simpson(p) for p in models])
    absorb_one = np.array([sum(x ** m for x in p) for p in models])
    trans = [i for i in range(S) if i not in absorbing]
    # one-round absorption probability equals sum p_i^m (checked against the transition matrix)
    err = max(abs(T[i, absorbing].sum() - absorb_one[i]) for i in range(S))
    # expected absorption time from each transient state: (I - Q) t = 1
    Q = T[np.ix_(trans, trans)]
    t = np.linalg.solve(np.eye(len(trans)) - Q, np.ones(len(trans)))
    t_from_p0 = 1 + sum(dist[trans[j]] * t[j] for j in range(len(trans)))  # +1: the first draw
    out = {"err": err, "time": t_from_p0, "bound": n ** (m - 1),
           "min_absorb": min(absorb_one[i] for i in trans)}
    surv = {}
    egs = {}
    d = dist.copy()
    k = 1
    for r in range(1, max(rounds) + 1):
        if r in rounds:
            surv[r] = d[trans].sum()
            egs[r] = float(d @ gs_model)
        d = d @ T
    out["surv"] = surv
    out["egs"] = egs
    return out


def run_tilt():
    print()
    print("Part B: xeno tilt by the stray reward. Point masses are fixed points of the tilt.")
    print("  err = max |P(absorb in one round) - sum_i p_i^m| over states (should be ~0)")
    print("  min_absorb = smallest one-round absorption probability over transient states")
    print("  bound n^(1-m) on it, and E[T] <= n^(m-1) rounds")
    for n in (2, 3):
        for m in (2, 4, 8, 12) if n == 2 else (2, 4, 6):
            for beta in (0.0, 1.0, 5.0, 20.0, 100.0):
                o = analyse_tilt(n, m, beta)
                s = o["surv"]
                e = o["egs"]
                print(f"  n={n} m={m:2d} beta={beta:5.1f} err={o['err']:.1e} "
                      f"min_absorb={o['min_absorb']:.4g} (>= {n ** (1 - m):.4g}) "
                      f"E[T]={o['time']:10.2f} (<= {o['bound']}) "
                      f"P(alive) k=10:{s[10]:.4f} k=100:{s[100]:.4f} k=1000:{s[1000]:.2e} "
                      f"E[GS] k=10:{e[10]:.4f} k=100:{e[100]:.4f}")


# ---------------------------------------------------------------- Part C: the strength that delays collapse most

def expected_time(n, m, beta):
    return analyse_tilt(n, m, beta, rounds=(1,))["time"]


def best_strength(n, m, lo=1.0, hi=4.0, iterations=40):
    """Golden-section search for the strength beta that maximizes E[T] on [lo, hi]."""
    g = (5 ** 0.5 - 1) / 2
    a, b = lo, hi
    c, d = b - g * (b - a), a + g * (b - a)
    fc, fd = expected_time(n, m, c), expected_time(n, m, d)
    for _ in range(iterations):
        if fc > fd:
            b, d, fd = d, c, fc
            c = b - g * (b - a)
            fc = expected_time(n, m, c)
        else:
            a, c, fc = c, d, fd
            d = a + g * (b - a)
            fd = expected_time(n, m, d)
    x = (a + b) / 2
    return x, expected_time(n, m, x)


def run_best_strength():
    print()
    print("Part C: the strength beta* in [1, 4] that maximizes E[T], uniform start.")
    for n, ms in ((2, (4, 8, 12, 16, 20, 30, 40)), (3, (4, 6, 8, 10, 12))):
        for m in ms:
            x, t = best_strength(n, m)
            bound = n ** (m - 1)
            print(f"  n={n} m={m:2d} E[T] beta=0: {expected_time(n, m, 0.0):8.2f}  "
                  f"beta*={x:.4f} E[T]*={t:.6g}  beta=50: {expected_time(n, m, 50.0):.2f}  "
                  f"bound={bound}  ratio={t / bound:.4f}")
    print(f"  2 ln 3 = {2 * __import__('math').log(3):.4f}; at n=2, m=4 it gives E[T] = "
          f"{expected_time(2, 4, 2 * __import__('math').log(3)):.6f}")


if __name__ == "__main__":
    check_mixing()
    run_tilt()
    run_best_strength()
