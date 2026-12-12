"""Checks for ui/trees/modelcollapse-discrete.json: recompute every number in each example.

The retraining chain is computed exactly with Fractions by enumerating all M-draw samples.
"""
from fractions import Fraction as F
from itertools import product


def step(p, m):
    """Distribution of the refitted model after one generation of m draws from p."""
    out = {}
    n = len(p)
    for z in product(range(n), repeat=m):
        w = F(1)
        for j in z:
            w *= p[j]
        if w == 0:
            continue
        q = tuple(F(z.count(i), m) for i in range(n))
        out[q] = out.get(q, 0) + w
    return out


def chain(p, m, k):
    d = {tuple(p): F(1)}
    for _ in range(k):
        nd = {}
        for q, w in d.items():
            for r, v in step(q, m).items():
                nd[r] = nd.get(r, 0) + w * v
        d = nd
    return d


def prob(d, pred):
    return sum((w for q, w in d.items() if pred(q)), F(0))


def gs(p):
    return 1 - sum(x * x for x in p)


def is_delta(q):
    return max(q) == 1


P0 = (F(1, 2), F(3, 10), F(1, 5))


def near(x, y, tol):
    assert abs(x - y) <= tol, (x, y, tol)


def check_discrete_model_collapse():
    assert gs(P0) == F(62, 100)
    d = chain(P0, 2, 10)
    nf = prob(d, lambda q: not is_delta(q))
    assert nf == F(62, 100) / 2 ** 9
    near(float(nf), 0.0012, 5e-5)
    # the limits stated: P(delta at 1) -> 0.5, P(state 3 lost) -> 1 - 0.2 = 0.8
    assert P0[0] == F(1, 2) and 1 - P0[2] == F(4, 5)


def check_refit():
    d = step(P0, 2)
    # ordered draw (1, 2) has probability 0.5 * 0.3
    assert P0[0] * P0[1] == F(15, 100)
    assert (F(1, 2), F(1, 2), F(0)) in d
    assert P0[0] * P0[0] == F(1, 4)
    assert d[(F(1), F(0), F(0))] == F(1, 4)


def check_expected_count():
    m, p = 2, (F(1, 2), F(1, 2))
    d = step(p, m)
    count = sum(w * m * q[0] for q, w in d.items())
    assert count == 1
    lost = prob(d, lambda q: q[0] == 0)
    assert lost == F(1, 4) and 1 - lost == F(3, 4)


def check_lost_stays_lost():
    d = step(P0, 2)
    assert prob(d, lambda q: q[2] == 0) == F(64, 100) == (1 - P0[2]) ** 2
    d2 = step((F(1, 2), F(1, 2), F(0)), 2)
    assert prob(d2, lambda q: q[2] == 0) == 1


def check_absorbing():
    delta = (F(0), F(1), F(0))
    assert step(delta, 2) == {delta: F(1)}
    d = step(P0, 2)
    assert d.get(P0, F(0)) == 0
    assert {x for q in d for x in q} <= {F(0), F(1, 2), F(1)}


def check_delta_absorbing():
    delta = (F(0), F(1), F(0))
    weights = []
    for z in product(range(3), repeat=2):
        w = delta[z[0]] * delta[z[1]]
        weights.append(w)
        if w:
            assert z == (1, 1)
            assert tuple(F(z.count(i), 2) for i in range(3)) == delta
    assert sum(weights) == 1 and sum(1 for w in weights if w == 0) == 8


def check_only_deltas():
    q = (F(1, 2), F(1, 2), F(0))
    d = step(q, 2)
    assert d[(F(1), F(0), F(0))] == F(1, 4)
    assert d[(F(0), F(1), F(0))] == F(1, 4)
    assert d[q] == F(1, 2)


def check_rate():
    assert gs(P0) == F(62, 100)
    m, k = 2, 3
    bound = F(m, 2) * (1 - F(1, m)) ** k * gs(P0)
    assert bound == F(62, 100) / 8 == F(775, 10000)
    d = chain(P0, m, k + 1)
    assert prob(d, lambda q: not is_delta(q)) == bound


def check_gini_decay():
    assert 1 - F(25, 100) - F(9, 100) - F(4, 100) == F(62, 100) == gs(P0)
    d = step(P0, 2)
    assert prob(d, lambda q: not is_delta(q)) == F(62, 100)
    assert all(gs(q) == F(1, 2) for q in d if not is_delta(q))
    e = sum(w * gs(q) for q, w in d.items())
    assert e == F(31, 100) == F(1, 2) * F(62, 100)


def check_gini_gap():
    m = 3
    gap = F(2 * (m - 1), m * m)
    assert gap == F(4, 9)
    assert gs((F(2, 3), F(1, 3), F(0))) == 1 - F(4, 9) - F(1, 9) == F(4, 9)
    assert gs((F(1, 3), F(1, 3), F(1, 3))) == F(2, 3)
    # every non-delta empirical vector of 3 draws on 3 states meets the gap
    for z in product(range(3), repeat=m):
        q = tuple(F(z.count(i), m) for i in range(3))
        if not is_delta(q):
            assert gs(q) >= gap
    factor = F(m * m, 2 * (m - 1)) * (1 - F(1, m))
    assert F(9, 4) * F(2, 3) == factor == F(3, 2) == F(m, 2)


def check_conclusion():
    d = chain(P0, 2, 10)
    nf = prob(d, lambda q: not is_delta(q))
    f1 = prob(d, lambda q: q[0] == 1)
    l3 = prob(d, lambda q: q[2] == 0)
    near(float(f1), 0.4995, 5e-5)
    near(float(l3), 0.7997, 5e-5)
    near(float(nf), 0.0012, 5e-5)
    near(float(2 * nf), 0.0024, 5e-5)
    assert abs(f1 - F(1, 2)) <= nf
    assert abs(l3 - F(4, 5)) <= 2 * nf
