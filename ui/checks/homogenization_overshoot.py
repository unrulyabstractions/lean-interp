"""Checks for ui/trees/homogenization-overshoot.json: recompute every number in each example."""
from fractions import Fraction as F
from math import exp, log, isclose


def share(mu, beta):
    """Reweighted share s_beta = mu E / (mu E + 1 - mu), E = exp(beta (1 - 2 mu))."""
    e = exp(beta * (1 - 2 * mu))
    return mu * e / (mu * e + 1 - mu)


def dev(mu, beta):
    s = share(mu, beta)
    return 2 * s * (1 - s)


def threshold(mu):
    return log((1 - mu) / mu) / (1 - 2 * mu)


def near(x, y, tol):
    assert abs(x - y) <= tol, (x, y, tol)


def tilt_two(p, r, beta):
    w = [pi * exp(beta * ri) for pi, ri in zip(p, r)]
    return w, [wi / sum(w) for wi in w]


def check_binary_overshoot():
    mu = 0.1
    bs = threshold(mu)
    near(bs, 2.5 * log(3), 1e-12)
    near(bs, 2.747, 5e-4)
    near(dev(mu, 0), 9 / 50, 1e-12)
    assert F(9, 50) == F(18, 100)
    near(dev(mu, bs), 0.5, 1e-12)
    near(dev(mu, 2 * bs), 0.18, 1e-12)
    near(2 * bs, 5.493, 5e-4)


def check_setup():
    w, _ = tilt_two([0.25, 0.75], [0.75, 0.25], 2)
    near(w[0], 1.120, 5e-4)
    near(w[1], 1.237, 5e-4)


def check_binary_axis():
    mu = F(1, 4)
    d_a, d_b = 1 - mu, mu
    assert (d_a, d_b) == (F(3, 4), F(1, 4))
    e = F(1, 4) * d_a + F(3, 4) * d_b
    assert e == F(3, 8) == 2 * mu * (1 - mu)


def check_stray_reward():
    mu = F(1, 4)
    assert mu + (1 - 2 * mu) * 1 == F(1, 4) + F(1, 2) == F(3, 4)
    assert mu + (1 - 2 * mu) * 0 == F(1, 4)


def check_tilt():
    w, q = tilt_two([0.25, 0.75], [0.75, 0.25], 2)
    near(q[0], 0.475, 5e-4)
    near(1.120 / (1.120 + 1.237), 0.475, 5e-4)
    base = F(1, 4) * F(3, 4) + F(3, 4) * F(1, 4)
    assert base == F(3, 8)
    mean = q[0] * 0.75 + q[1] * 0.25
    near(mean, 0.488, 5e-4)
    # agrees with the closed form mu0 + (1 - 2 mu0) s
    near(mean, 0.25 + 0.5 * share(0.25, 2), 1e-12)
    assert mean > 3 / 8


def check_closed_form():
    mu = 0.25
    near(exp(2 * (1 - 2 * mu)), 2.718, 5e-4)
    base_odds = mu / (1 - mu)
    near(base_odds, 1 / 3, 1e-12)
    near(base_odds * exp(1), 0.906, 5e-4)
    s = share(mu, 2)
    near(s, 0.475, 5e-4)
    # the closed form agrees with the direct tilt
    near(s, tilt_two([0.25, 0.75], [0.75, 0.25], 2)[1][0], 1e-12)
    near(dev(mu, 2), 0.499, 5e-4)


def check_peak():
    mu = 0.25
    bs = threshold(mu)
    near(bs, 2 * log(3), 1e-12)
    near(bs, 2.197, 5e-4)
    near(dev(mu, bs), 0.5, 1e-12)
    near(dev(mu, 0), 3 / 8, 1e-12)


def check_threshold():
    mu = 0.25
    bs = threshold(mu)
    near(exp(bs / 2), 3, 1e-12)
    assert F(3, 4) / (F(3, 4) + F(3, 4)) == F(1, 2)
    near(share(mu, bs), 0.5, 1e-12)
    assert 2 < bs < 3
    near(share(mu, 2), 0.475, 5e-4)
    near(share(mu, 3), 0.599, 5e-4)


def check_rise_fall():
    mu = 0.25
    bs = threshold(mu)
    near(dev(mu, 0), 0.375, 1e-12)
    near(dev(mu, 1), 0.458, 5e-4)
    near(dev(mu, bs), 0.5, 1e-12)
    near(dev(mu, 3), 0.480, 5e-4)
    assert dev(mu, 0) < dev(mu, 1) < dev(mu, bs) > dev(mu, 3)


def check_after_peak():
    mu = 0.25
    bs = threshold(mu)
    near(dev(mu, 2 * bs), 3 / 8, 1e-12)
    near(dev(mu, 6), 0.226, 5e-4)
    near(dev(mu, 20), 0.0003, 5e-5)


def check_return():
    mu = 0.25
    bs = threshold(mu)
    near(2 * bs, 4 * log(3), 1e-12)
    near(2 * bs, 4.394, 5e-4)
    near(exp(2 * bs * (1 - 2 * mu)), 9, 1e-9)
    assert F(9, 4) / (F(9, 4) + F(3, 4)) == F(3, 4)
    assert 2 * F(3, 4) * F(1, 4) == F(3, 8)
    near(share(mu, 2 * bs), 0.75, 1e-12)
    near(dev(mu, 6), 0.226, 5e-4)
    assert dev(mu, 6) < 3 / 8


def check_limit():
    mu = 0.25
    near(exp(20 * (1 - 2 * mu)), 22026, 0.5)
    near(share(mu, 20), 0.99986, 5e-6)
    near(dev(mu, 20), 0.00027, 5e-6)


def check_two_names():
    beta, s = 3, F(1, 4)
    p = (1 + s) / 2
    assert p == F(5, 8)
    assert F(beta - 2, beta - 1) == F(1, 2) and 0 < s < F(1, 2)
    assert beta * (1 - p) == F(9, 8) and beta * p == F(15, 8)
    a = float(p) * exp(9 / 8)
    b = float(1 - p) * exp(15 / 8)
    near(a, 1.925, 5e-4)
    near(b, 2.445, 5e-4)
    near(a / (a + b), 0.440, 5e-4)
    assert a / (a + b) < 0.5
