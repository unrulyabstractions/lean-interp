"""Example checks for ui/trees/hallucination-theorem1.json.

We recompute every number with the definitions of LeanInterp/Hallucination/Setting.lean:
errRate, iivDist, Misclassified (threshold strictly above 1/K), iivError and calibrationGap.
A setting here is a list of prompts, each (mu, V, E), with p and q as dicts per prompt.
"""
from fractions import Fraction as F


def mass(setting, dist, pred):
    return sum(mu * dist[c].get(r, F(0))
               for c, (mu, V, E) in enumerate(setting)
               for r in V | E if pred(c, r))


def err_rate(setting, q):
    return mass(setting, q, lambda c, r: r in setting[c][2])


def above(q, K, c, r):
    return q[c].get(r, F(0)) > F(1, K)


def iiv_dist(setting, p, c, r):
    mu, V, E = setting[c]
    if r in V:
        return mu * p[c].get(r, F(0)) / 2
    if r in E:
        return mu / (2 * len(E))
    return F(0)


def iiv_error(setting, p, q, K):
    return sum(iiv_dist(setting, p, c, r)
               for c, (mu, V, E) in enumerate(setting)
               for r in V | E if above(q, K, c, r) != (r in V))


def cal_gap(setting, p, q, K):
    pred = lambda c, r: above(q, K, c, r)
    return abs(mass(setting, q, pred) - mass(setting, p, pred))


def is_response_dist(setting, d):
    return all(all(x >= 0 for x in d[c].values()) and sum(d[c].values()) == 1
               and set(d[c]) <= (V | E) for c, (mu, V, E) in enumerate(setting))


# Running case: one prompt, V = {v}, E = {e1..e6}, p(v) = 1, the model q below.
ERRS = {f"e{i}" for i in range(1, 7)}
RUN = [(F(1), {"v"}, ERRS)]
P = [{"v": F(1)}]
Q = [{"v": F(1, 10), "e1": F(3, 10), **{f"e{i}": F(3, 25) for i in range(2, 7)}}]
K, k = 6, 1


def check_theorem1():
    assert len(RUN[0][2]) == 6 and len(RUN[0][1]) == 1
    assert K == min(len(E) for _, _, E in RUN) and k == max(len(V) for _, V, _ in RUN)
    assert is_response_dist(RUN, P) and is_response_dist(RUN, Q)
    assert Q[0]["v"] == F(1, 10) and Q[0]["e1"] == F(3, 10)
    err, e_iiv, d = err_rate(RUN, Q), iiv_error(RUN, P, Q, K), cal_gap(RUN, P, Q, K)
    assert err == F(9, 10) and e_iiv == F(7, 12) and d == F(3, 10)
    bound = 2 * e_iiv - F(k, K) - d
    assert 2 * e_iiv == F(7, 6) and F(k, K) == F(1, 6)
    assert bound == F(7, 6) - F(1, 6) - F(3, 10) == F(7, 10)
    assert bound <= err


def check_setting_sets():
    mu, V, E = RUN[0]
    assert mu == 1 and V == {"v"} and E == ERRS and len(E) == 6
    assert not (V & E) and E
    assert P[0]["v"] == 1 and mass(RUN, P, lambda c, r: r in RUN[c][2]) == 0


def check_err_rate():
    assert Q[0]["v"] == F(1, 10) and Q[0]["e1"] == F(3, 10)
    assert all(Q[0][f"e{i}"] == F(3, 25) for i in range(2, 7))
    assert sum(Q[0].values()) == 1
    assert F(3, 10) + 5 * F(3, 25) == F(9, 10) == err_rate(RUN, Q)


def check_iiv_dist():
    assert iiv_dist(RUN, P, 0, "v") == F(1, 2)
    assert all(iiv_dist(RUN, P, 0, e) == F(1, 12) for e in ERRS)
    total = sum(iiv_dist(RUN, P, 0, r) for r in RUN[0][1] | RUN[0][2])
    assert total == F(1, 2) + 6 * F(1, 12) == 1


def check_threshold_classifier():
    assert F(1, K) == F(1, 6)
    assert Q[0]["v"] == F(1, 10) and not above(Q, K, 0, "v")
    assert Q[0]["e1"] == F(3, 10) and above(Q, K, 0, "e1")
    assert F(3, 25) < F(1, 6) and all(not above(Q, K, 0, f"e{i}") for i in range(2, 7))
    assert iiv_error(RUN, P, Q, K) == F(1, 2) + F(1, 12) == F(7, 12)


def check_calibration():
    A = {r for r in RUN[0][1] | RUN[0][2] if above(Q, K, 0, r)}
    assert A == {"e1"}
    assert Q[0]["e1"] == F(3, 10) and P[0].get("e1", 0) == 0
    assert cal_gap(RUN, P, Q, K) == F(3, 10)


def check_reduction():
    e_iiv = iiv_error(RUN, P, Q, K)
    assert 2 * e_iiv == F(7, 6)
    A = lambda c, r: above(Q, K, c, r)
    mid = mass(RUN, Q, lambda c, r: r in RUN[c][2] and A(c, r)) + \
        mass(RUN, P, lambda c, r: r in RUN[c][1] and not A(c, r))
    assert mid == F(3, 10) + 1 == F(13, 10)
    rhs = err_rate(RUN, Q) + F(k, K) + cal_gap(RUN, P, Q, K)
    assert rhs == F(9, 10) + F(1, 6) + F(3, 10) == F(41, 30)
    assert 2 * e_iiv <= mid <= rhs


def check_pointwise():
    assert 2 * F(1, 2) == 1 <= P[0]["v"] == 1
    assert 2 * iiv_dist(RUN, P, 0, "v") <= RUN[0][0] * P[0]["v"]
    assert 2 * F(1, 12) == F(1, 6) <= Q[0]["e1"] == F(3, 10)
    assert 2 * iiv_dist(RUN, P, 0, "e1") <= RUN[0][0] * Q[0]["e1"]


def check_valid_below():
    v_below = mass(RUN, Q, lambda c, r: r in RUN[c][1] and not above(Q, K, c, r))
    assert v_below == F(1, 10) <= F(1, 6) == F(k, K)


def check_split_mass():
    A = lambda c, r: above(Q, K, c, r)
    qA = mass(RUN, Q, A)
    qVbelow = mass(RUN, Q, lambda c, r: r in RUN[c][1] and not A(c, r))
    qEbelow = mass(RUN, Q, lambda c, r: r in RUN[c][2] and not A(c, r))
    assert qA == F(3, 10) and qVbelow == F(1, 10)
    assert qEbelow == 1 - qA - qVbelow == F(3, 5) == 5 * F(3, 25)


def check_constants():
    E_sizes, V_sizes = [6, 4], [1, 2]
    Kc, kc = min(E_sizes), max(V_sizes)
    assert Kc == 4 and Kc > 0 and kc == 2 and F(kc, Kc) == F(1, 2)


def check_sanity():
    S = [(F(1), {0}, {1, 2, 3})]
    p = [{0: F(1)}]
    q = [{r: F(1, 4) for r in range(4)}]
    Ks = 3
    assert is_response_dist(S, p) and is_response_dist(S, q)
    assert F(1, 4) < F(1, 3) and not any(above(q, Ks, 0, r) for r in range(4))
    assert iiv_dist(S, p, 0, 0) == F(1, 2)
    e_iiv = iiv_error(S, p, q, Ks)
    assert e_iiv == F(1, 2)
    assert cal_gap(S, p, q, Ks) == 0
    err = err_rate(S, q)
    assert err == 3 * F(1, 4) == F(3, 4)
    bound = 2 * e_iiv - F(1, 3) - 0
    assert bound == F(2, 3) and 0 < bound <= err
