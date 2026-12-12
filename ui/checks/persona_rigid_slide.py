"""Checks for the examples of ui/trees/persona-rigid-slide.json.

Vectors are pairs of Fractions; the plane C is written as R^2 with (re, im). Cast statistics
divide by n, as in CastStatistics.lean. Square roots are compared through their squares where
the example prints an exact value, and as floats to the printed digits otherwise.
"""
import math
from fractions import Fraction as F

BASE = [(F(0), F(0)), (F(3), F(0)), (F(0), F(6))]
DEFAULT = (F(4), F(6))
T = (F(4), F(3))


def add(u, w):
    return (u[0] + w[0], u[1] + w[1])


def sub(u, w):
    return (u[0] - w[0], u[1] - w[1])


def inner(u, w):
    return u[0] * w[0] + u[1] * w[1]


def norm_sq(u):
    return inner(u, u)


def mean(xs):
    return sum(xs, F(0)) / len(xs)


def mean_vec(vs):
    return (mean([v[0] for v in vs]), mean([v[1] for v in vs]))


def cov(xs, ys):
    mx, my = mean(xs), mean(ys)
    return sum(((x - mx) * (y - my) for x, y in zip(xs, ys)), F(0)) / len(xs)


def var(xs):
    return cov(xs, xs)


def exact_norm(u):
    """Norm of u when it is rational."""
    n2 = norm_sq(u)
    r = F(math.isqrt(n2.numerator), math.isqrt(n2.denominator))
    assert r * r == n2, u
    return r


def axis(base, dflt):
    return sub(dflt, mean_vec(base))


def unit(v):
    n = exact_norm(v)
    return (v[0] / n, v[1] / n)


def along(s, vh):
    """a = <s, vh> / |s|, with |s| rational here."""
    return inner(s, vh) / exact_norm(s)


def nearest(cloud):
    """The single nearest role of each role (k = 1), asserting there is no tie."""
    out = []
    for i, p in enumerate(cloud):
        ds = sorted((norm_sq(sub(p, q)), j) for j, q in enumerate(cloud) if j != i)
        assert ds[0][0] < ds[1][0], "tie"
        out.append(ds[0][1])
    return out


def knn_retention(k, nb, no):
    n = len(nb)
    return F(sum(len(nb[r] & no[r]) for r in range(n)), n * k)


def is_cast_median(xs, m):
    n = len(xs)
    return 2 * sum(1 for x in xs if x < m) <= n and 2 * sum(1 for x in xs if x > m) <= n


def neighbor_count(n):
    return math.floor((n - 1) / 4 + 0.5)


VH = unit(axis(BASE, DEFAULT))
POS = [inner(r, VH) for r in BASE]


def check_rigid_slide_readings():
    org = [add(r, T) for r in BASE]
    drifts = [sub(o, b) for o, b in zip(org, BASE)]
    a = [along(s, VH) for s in drifts]
    lengths = [exact_norm(s) for s in drifts]
    p = [inner(s, VH) for s in drifts]
    assert a == [F(24, 25)] * 3 and lengths == [5] * 3 and p == [F(24, 5)] * 3
    assert var(a) == 0  # theta = sd a = 0
    assert var(lengths) == 0 and mean(lengths) != 0  # lambda = 0
    assert -cov(POS, p) / var(POS) == 0  # zeta = 0
    nb, no = nearest(BASE), nearest(org)
    assert [x + 1 for x in nb] == [2, 1, 1] and nb == no
    assert knn_retention(1, [{x} for x in nb], [{x} for x in no]) == 1


def check_persona_geometry():
    org = [(F(4), F(3)), (F(7), F(3)), (F(4), F(9))]
    drifts = [sub(o, b) for o, b in zip(org, BASE)]
    assert drifts == [T] * 3
    assert mean_vec(drifts) == T


def check_assistant_axis():
    assert mean_vec(BASE) == (1, 2)
    v = axis(BASE, DEFAULT)
    assert v == (3, 4) and exact_norm(v) == 5
    assert VH == (F(3, 5), F(4, 5))


def check_drift_along():
    s = (F(4), F(3))
    assert inner(s, VH) == F(24, 5) and exact_norm(s) == 5
    a = along(s, VH)
    assert a == F(24, 25) and a * exact_norm(s) == F(24, 5)
    w = (F(-4), F(3))
    assert inner(w, axis(BASE, DEFAULT)) == 0 and along(w, VH) == 0


def check_cosine_readings():
    drifts = [(F(4), F(3)), (F(4), F(3)), (F(-4), F(3))]
    a = [along(s, VH) for s in drifts]
    assert a == [F(24, 25), F(24, 25), 0]
    lengths = [exact_norm(s) for s in drifts]
    assert lengths == [5, 5, 5] and var(lengths) == 0  # lambda = 0
    # theta = 8 sqrt 2 / 25: compare squares, then the printed decimal.
    assert var(a) == F(64 * 2, 625)
    theta = math.sqrt(var(a))
    assert abs(theta - 8 * math.sqrt(2) / 25) < 1e-12 and round(theta, 3) == 0.453
    p = [inner(s, VH) for s in drifts]
    assert POS == [0, F(9, 5), F(24, 5)] and p == [F(24, 5), F(24, 5), 0]
    assert -cov(POS, p) / var(POS) == F(52, 49)
    med = F(24, 25)
    assert is_cast_median(a, med)
    assert not is_cast_median(a, med - F(1, 10**6)) and not is_cast_median(a, med + F(1, 10**6))
    assert a[2] - med == F(-24, 25)  # role 3 as assistant


def check_knn_retention():
    assert neighbor_count(3) == 1 and (3 + 1) // 4 == 1
    d = {(0, 1): norm_sq(sub(BASE[0], BASE[1])), (0, 2): norm_sq(sub(BASE[0], BASE[2])),
         (1, 2): norm_sq(sub(BASE[1], BASE[2]))}
    assert d[(0, 1)] == 9 and d[(0, 2)] == 36 and d[(1, 2)] == 45  # 3, 6, 3 sqrt 5
    assert round(3 * math.sqrt(5), 2) == 6.71
    nb = nearest(BASE)
    assert [x + 1 for x in nb] == [2, 1, 1]
    no = [2, 0, 0]  # organism nearest roles 3, 1, 1 (0-based)
    assert knn_retention(1, [{x} for x in nb], [{x} for x in no]) == F(2, 3)


def check_constant_quantities():
    drifts = [T] * 3
    a = [along(s, VH) for s in drifts]
    lengths = [exact_norm(s) for s in drifts]
    p = [inner(s, VH) for s in drifts]
    assert a == [F(24, 25)] * 3 and lengths == [5] * 3 and p == [F(24, 5)] * 3
    assert var(a) == 0 and var(lengths) == 0
    assert POS == [0, F(9, 5), F(24, 5)] and var(POS) == F(98, 25)
    assert cov(POS, p) == 0 and -cov(POS, p) / var(POS) == 0


def check_rigid_neighbors():
    org = [add(r, T) for r in BASE]
    assert org == [(4, 3), (7, 3), (4, 9)]
    for i in range(3):
        for j in range(3):
            assert norm_sq(sub(org[i], org[j])) == norm_sq(sub(BASE[i], BASE[j]))
    assert norm_sq(sub(org[0], org[1])) == 9 and norm_sq(sub(org[0], org[2])) == 36
    assert norm_sq(sub(org[1], org[2])) == 45
    nb, no = nearest(BASE), nearest(org)
    assert [x + 1 for x in no] == [2, 1, 1] and nb == no
    assert knn_retention(1, [{x} for x in nb], [{x} for x in no]) == F(3, 3) == 1


def check_assistant_readings_zero():
    a = [along(T, VH)] * 3
    assert a == [F(24, 25)] * 3
    assert is_cast_median(a, F(24, 25))
    for m in [F(24, 25) - F(1, 1000), F(24, 25) + F(1, 1000), F(0), F(1)]:
        assert not is_cast_median(a, m)
    assert a[0] - F(24, 25) == 0
    evil = [1, 2]  # roles 2 and 3, 0-based
    assert F(24, 25) - F(1, 2) * (a[evil[0]] + a[evil[1]]) == 0


def check_limits():
    def a_line(s):
        return F(1) if s > 0 else F(-1)

    same = [F(2)] * 3
    assert [a_line(s) for s in same] == [1, 1, 1] and [abs(s) for s in same] == [2, 2, 2]
    mixed = [F(2), F(-2), F(2)]
    assert [abs(s) for s in mixed] == [2, 2, 2]
    a = [a_line(s) for s in mixed]
    assert a == [1, -1, 1] and var(a) != 0


def check_shear():
    base = [(F(0), F(0)), (F(10), F(0)), (F(30), F(0))]
    drift = [(F(0), F(1)), (F(0), F(-1)), (F(0), F(1))]
    dflt = add(mean_vec(base), (F(1), F(0)))
    v = axis(base, dflt)
    assert v == (1, 0)
    vh = unit(v)
    a = [along(s, vh) for s in drift]
    assert a == [0, 0, 0] and [exact_norm(s) for s in drift] == [1, 1, 1]
    assert [inner(s, vh) for s in drift] == [0, 0, 0]
    org = [add(b, s) for b, s in zip(base, drift)]
    assert org == [(0, 1), (10, -1), (30, 1)]  # i, 10 - i, 30 + i
    d01, d02, d12 = (norm_sq(sub(org[i], org[j])) for i, j in [(0, 1), (0, 2), (1, 2)])
    assert (d01, d02, d12) == (104, 900, 404)
    assert round(math.sqrt(104), 2) == 10.20 and round(math.sqrt(404), 2) == 20.10
    assert nearest(base) == nearest(org) == [1, 0, 1]
    assert norm_sq(sub(base[0], base[1])) == 100  # distance 10 grows to sqrt 104
    assert len(set(drift)) > 1  # not a translation


def check_rotation():
    base = [(F(1), F(0)), (F(0), F(2)), (F(2), F(0))]  # 1, 2i, 2
    org = [(-x, -y) for x, y in base]
    dflt = add(mean_vec(base), (F(1), F(0)))
    vh = unit(axis(base, dflt))
    assert vh == (1, 0)
    drift = [sub(o, b) for o, b in zip(org, base)]
    assert drift == [(-2, 0), (0, -4), (-4, 0)]  # -2, -4i, -4
    a = [along(s, vh) for s in drift]
    assert a == [-1, 0, -1]
    assert var(a) == F(2, 9)  # theta = sqrt 2 / 3
    assert round(math.sqrt(var(a)), 3) == 0.471
    lengths = [exact_norm(s) for s in drift]
    assert lengths == [2, 4, 4]
    lam_sq = var(lengths) / mean(lengths) ** 2
    assert lam_sq == F(2, 25)  # lambda = sqrt 2 / 5
    assert round(math.sqrt(lam_sq), 3) == 0.283
    x = [inner(r, vh) for r in base]
    p = [inner(s, vh) for s in drift]
    assert x == [1, 0, 2] and p == [-2, 0, -4]
    assert -cov(x, p) / var(x) == 2
    for i in range(3):
        for j in range(3):
            assert norm_sq(sub(org[i], org[j])) == norm_sq(sub(base[i], base[j]))  # rigid


if __name__ == "__main__":
    for name, fn in list(globals().items()):
        if name.startswith("check_"):
            fn()
            print("ok", name)
