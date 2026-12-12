"""Checks for the numbers in ui/trees/behavior-rlhf-shift.json.

The running example: two responses, uniform reference, reward r = (0, 1), rewards in [0, 1]
(lo = 0, hi = 1), and the behavior b = r. The root uses beta = 2; the sanity node uses beta = 1.
"""
import math

ln = math.log
exp = math.exp
sqrt = math.sqrt

REF = (0.5, 0.5)
R = (0.0, 1.0)


def close(x, y, digits):
    """x printed with `digits` decimals equals y."""
    assert abs(x - y) <= 0.5 * 10 ** (-digits) + 1e-12, (x, y, digits)


def kl(p, q):
    return sum(pi * ln(pi / qi) for pi, qi in zip(p, q) if pi > 0)


def mean(p, b):
    return sum(pi * bi for pi, bi in zip(p, b))


def tv(p, q):
    return 0.5 * sum(abs(pi - qi) for pi, qi in zip(p, q))


def gibbs(beta, ref=REF, r=R):
    Z = sum(ri * exp(x / beta) for ri, x in zip(ref, r))
    return Z, tuple(ri * exp(x / beta) / Z for ri, x in zip(ref, r))


def J(pi, beta, ref=REF, r=R):
    return mean(pi, r) - beta * kl(pi, ref)


def kl_fun(x):
    return 1.0 if x == 0 else x * ln(x) + 1 - x


def check_rlhf_shift():
    _, pi = gibbs(2)
    close(pi[0], 0.378, 3)
    close(pi[1], 0.622, 3)
    assert mean(REF, R) == 0.5
    shift = abs(mean(pi, R) - mean(REF, R))
    close(mean(pi, R), 0.622, 3)
    close(shift, 0.122, 3)
    bound = sqrt((1 - 0) / (2 * 2))
    assert bound == sqrt(1 / 4) == 0.5
    assert shift <= bound


def check_kl_budget():
    _, pi = gibbs(2)
    d = kl(pi, REF)
    close(d, 0.0303, 4)
    assert (1 - 0) / 2 == 0.5
    assert d <= 0.5


def check_gibbs_optimum():
    beta = 2
    Z, pi = gibbs(beta)
    assert abs(Z - (1 + exp(0.5)) / 2) < 1e-12
    close(Z, 1.324, 3)
    close(pi[0], 0.378, 3)
    close(pi[1], 0.622, 3)
    assert abs(J(pi, beta) - beta * ln(Z)) < 1e-12
    close(beta * ln(Z), 0.562, 3)
    assert J(REF, beta) == 0.5
    assert J(REF, beta) <= J(pi, beta)
    # Every distribution on two points scores at most beta ln Z.
    for k in range(1, 100):
        p = (k / 100, 1 - k / 100)
        assert J(p, beta) <= beta * ln(Z) + 1e-12


def check_value_sandwich():
    beta = 2
    Z, pi = gibbs(beta)
    er = mean(pi, R)
    blnz = beta * ln(Z)
    close(er, 0.6225, 4)
    close(blnz, 0.5619, 4)
    assert blnz >= mean(REF, R) >= 0  # beta ln Z >= E_ref[r] >= lo
    assert er <= 1  # E_pi*[r] <= hi
    bD = beta * kl(pi, REF)
    assert abs(bD - (er - blnz)) < 1e-12
    close(bD, 0.0606, 4)
    assert bD <= 1 - 0
    close(kl(pi, REF), 0.0303, 4)


def check_shift_from_kl():
    q, p, b = (0.25, 0.75), (0.5, 0.5), (0.0, 1.0)
    gap = abs(mean(q, b) - mean(p, b))
    assert gap == 0.25 and tv(q, p) == 0.25
    d = kl(q, p)
    close(d, 0.1308, 4)
    close(sqrt(d / 2), 0.256, 3)
    close(sqrt(0.1308 / 2), 0.256, 3)
    assert gap <= tv(q, p) <= sqrt(d / 2)


def check_tv_bound():
    q, p = (0.25, 0.75), (0.5, 0.5)
    assert tv(q, p) == 0.25
    b = (0.2, 0.6)
    close(mean(q, b), 0.5, 12)
    close(mean(p, b), 0.4, 12)
    gap = abs(mean(q, b) - mean(p, b))
    close(gap, 0.1, 12)
    assert gap <= tv(q, p)
    centered = sum((qi - pi) * (bi - 0.5) for qi, pi, bi in zip(q, p, b))
    assert abs(centered - (mean(q, b) - mean(p, b))) < 1e-12
    b = (0.0, 1.0)
    assert abs(mean(q, b) - mean(p, b)) == 0.25 == tv(q, p)


def check_pinsker():
    q, p = (0.25, 0.75), (0.5, 0.5)
    lhs = 2 * tv(q, p) ** 2
    assert lhs == 2 * 0.25 ** 2 == 0.125
    d = kl(q, p)
    close(d, 0.1308, 4)
    assert lhs <= d


def check_pinsker_pointwise():
    assert 3 * (3 - 1) ** 2 == 12
    rhs = (2 * 3 + 4) * kl_fun(3)
    assert abs(rhs - 10 * (3 * ln(3) - 2)) < 1e-12
    close(rhs, 12.96, 2)
    assert 12 <= rhs
    assert 3 * (0 - 1) ** 2 == 3 and (2 * 0 + 4) * kl_fun(0) == 4
    # The inequality on a grid of x >= 0.
    for k in range(0, 1000):
        x = k / 50
        assert 3 * (x - 1) ** 2 <= (2 * x + 4) * kl_fun(x) + 1e-12


def check_pinsker_sum():
    q, p = (0.25, 0.75), (0.5, 0.5)
    w = tuple((2 * qi + 4 * pi) / 3 for qi, pi in zip(q, p))
    close(w[0], 0.833, 3)
    close(w[1], 1.167, 3)
    assert abs(sum(w) - 2) < 1e-12
    S = sum(abs(qi - pi) for qi, pi in zip(q, p))
    assert S == 0.5
    mid = sum((qi - pi) ** 2 / wi for qi, pi, wi in zip(q, p, w))
    close(mid, 0.1286, 4)
    top = sum(pi * kl_fun(qi / pi) for qi, pi in zip(q, p))
    assert abs(top - kl(q, p)) < 1e-12
    close(top, 0.1308, 4)
    assert S ** 2 / 2 == 0.125 <= mid <= top


def check_budget_form():
    eps = (1 - 0) / 2
    assert eps == 0.5 and sqrt(eps / 2) == sqrt(0.25) == 0.5
    _, pi = gibbs(2)
    d = kl(pi, REF)
    close(d, 0.0303, 4)
    sharper = sqrt(d / 2)
    close(sharper, 0.123, 3)
    close(sqrt(0.0303 / 2), 0.123, 3)
    shift = mean(pi, R) - 0.5
    close(shift, 0.122, 3)
    assert shift <= sharper <= 0.5


def check_nondegenerate():
    _, pi = gibbs(1)
    e = math.e
    assert abs(pi[0] - 1 / (1 + e)) < 1e-12 and abs(pi[1] - e / (1 + e)) < 1e-12
    close(pi[0], 0.269, 3)
    close(pi[1], 0.731, 3)
    shift = mean(pi, R) - mean(REF, R)
    close(mean(pi, R), 0.731, 3)
    close(shift, 0.231, 3)
    close(sqrt(1 / 2), 0.707, 3)
    assert 0 < shift <= sqrt((1 - 0) / 1 / 2)


if __name__ == "__main__":
    for name, fn in list(globals().items()):
        if name.startswith("check_") and callable(fn):
            fn()
            print(name, "ok")
