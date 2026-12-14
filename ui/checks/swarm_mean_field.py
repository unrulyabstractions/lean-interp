"""Checks for the examples of ui/trees/swarm-mean-field.json.

The mean-field map is p -> sigma(h + J p). Fixed points are found numerically: we scan (0, 1) on a
fine grid for sign changes of sigma(h + J p) - p and refine each by bisection, so every fixed point
is located (a tangency would be missed, but none of the cases here is at an edge). Irrational
quantities (s, w(J), the knees, fixed points, iterates) are asserted with math.isclose at the
precision the text gives ("about"). Exact quantities (sigma(0) = 1/2, the holding field at u = 0,
the derivative at u = 0, the game payoffs) are asserted with fractions. The threshold-game payoffs
follow the Lean definitions: cost(M, k) = c + nu (1 - k/M), publicGain(M, k) =
R [q = k + 1 + m] - cost, contributorGain(M, k) = R [q <= k + 1 + m] - cost.
"""
import math
from fractions import Fraction as F


def sigma(x):
    return 1 / (1 + math.exp(-x))


def kneespread(J):
    return math.sqrt(1 - 4 / J)


def width(J):
    s = kneespread(J)
    return J * s / 2 - math.log((1 + s) / (1 - s))


def holding(J, u):
    return u - J * sigma(u)


def fixed_points(h, J, n=20000):
    f = lambda p: sigma(h + J * p) - p  # noqa: E731
    roots = []
    xs = [i / n for i in range(n + 1)]
    for a, b in zip(xs, xs[1:]):
        fa, fb = f(a), f(b)
        if fa == 0:
            roots.append(a)
        elif fa * fb < 0:
            lo, hi = a, b
            for _ in range(100):
                mid = (lo + hi) / 2
                if f(lo) * f(mid) <= 0:
                    hi = mid
                else:
                    lo = mid
            roots.append((lo + hi) / 2)
    return roots


def iterate(h, J, p, t):
    out = [p]
    for _ in range(t):
        p = sigma(h + J * p)
        out.append(p)
    return out


def close(x, y, tol=5e-4):
    return math.isclose(x, y, abs_tol=tol)


W6 = width(6)
LOWKNEE6 = (1 - kneespread(6)) / 2
HIGHKNEE6 = (1 + kneespread(6)) / 2


def check_mean_field_uniqueness():
    assert math.isclose(W6, math.sqrt(3) - math.log(2 + math.sqrt(3)), rel_tol=1e-12)
    assert close(W6, 0.415)
    assert abs(-3 + 3) == 0 < W6
    fp = fixed_points(-3, 6)
    assert len(fp) == 3
    assert close(fp[0], 0.071) and close(fp[1], 0.5, 1e-12) and close(fp[2], 0.929)
    assert abs(0 + 3) == 3 > W6
    fp0 = fixed_points(0, 6)
    assert len(fp0) == 1 and close(fp0[0], 0.997)


def check_model():
    J, h, p = 6, F(-3), F(1, 2)
    assert h + J * p == 0
    assert sigma(0) == 0.5  # sigma(0) = 1/2 exactly
    # holding field of u = 0: 0 - 6 * sigma(0) = -3 = h
    assert 0 - J * F(1, 2) == -3 == h
    assert holding(6, 0.0) == -3.0


def check_weak_coupling():
    q = F(1, 2) * (1 - F(1, 2))
    assert q == F(1, 4)
    assert 1 - 2 * q == F(1, 2) > 0
    assert 1 - 4 * q == 0
    # strict increase at J = 4 on a grid around 0
    us = [i / 100 for i in range(-300, 301)]
    hs = [holding(4, u) for u in us]
    assert all(a < b for a, b in zip(hs, hs[1:]))


def check_knees():
    s = kneespread(6)
    assert math.isclose(s, math.sqrt(3) / 3, rel_tol=1e-12)
    assert close(s, 0.577)
    assert close(LOWKNEE6, 0.211) and close(HIGHKNEE6, 0.789)
    hk = math.log((1 + s) / (1 - s))
    assert close(hk, 1.317)
    assert math.isclose(hk, math.log(2 + math.sqrt(3)), rel_tol=1e-12)
    assert math.isclose(sigma(hk), HIGHKNEE6, rel_tol=1e-12)
    assert math.isclose(sigma(-hk), LOWKNEE6, rel_tol=1e-12)
    lo_val, hi_val = holding(6, -hk), holding(6, hk)
    assert close(lo_val, -2.585) and close(hi_val, -3.415)
    assert math.isclose(lo_val, W6 - 3, rel_tol=1e-12)
    assert math.isclose(hi_val, -W6 - 3, rel_tol=1e-12)
    assert close(W6, 0.415) and W6 > 0


def check_three_fixed_points():
    fp = fixed_points(-3, 6)
    assert len(fp) == 3
    p1, p2, p3 = fp
    assert close(p1, 0.071)
    assert close(p2, 0.5, 1e-12)
    assert close(p3, 0.929)
    assert p1 < LOWKNEE6 < p2 < HIGHKNEE6 < p3
    assert close(LOWKNEE6, 0.211) and close(HIGHKNEE6, 0.789)
    assert math.isclose(p1 + p3, 1, abs_tol=1e-9)
    assert -(-3) - 6 == -3  # the mirror field of h = -3 is -3


def check_uniqueness():
    fp = fixed_points(-3, 2)
    assert len(fp) == 1 and close(fp[0], 0.052)
    assert 2 <= 4
    assert abs(0 + 3) == 3 > W6
    fp0 = fixed_points(0, 6)
    assert len(fp0) == 1 and close(fp0[0], 0.997)


def check_tip_up():
    p1 = fixed_points(-3, 6)[0]
    assert close(p1, 0.071)
    its = iterate(-2, 6, p1, 200)
    for got, want in zip(its[1:7], [0.171, 0.275, 0.413, 0.617, 0.846, 0.956]):
        assert close(got, want)
    assert all(a <= b for a, b in zip(its, its[1:]))
    fp = fixed_points(-2, 6)
    assert len(fp) == 1 and close(fp[0], 0.980)
    assert math.isclose(its[-1], fp[0], abs_tol=1e-12)


def check_stays_tipped():
    assert -3 + 3 == 0 > -W6
    ptip = fixed_points(-2, 6)[0]
    assert close(ptip, 0.980)
    its = iterate(-3, 6, ptip, 300)
    p3 = fixed_points(-3, 6)[2]
    assert close(p3, 0.929) and p3 <= ptip
    assert math.isclose(its[-1], p3, abs_tol=1e-9)
    assert min(its) > HIGHKNEE6 and close(HIGHKNEE6, 0.789)


def check_stop_again():
    assert -3 - 1 + 3 == -1 < -W6
    fp = fixed_points(-4, 6)
    assert len(fp) == 1
    pstop = fp[0]
    assert close(pstop, 0.020)
    its = iterate(-4, 6, 0.5, 300)
    assert math.isclose(its[-1], pstop, abs_tol=1e-9)
    ptip = fixed_points(-2, 6)[0]
    assert math.isclose(pstop, 1 - ptip, abs_tol=1e-9) and close(ptip, 0.980)
    back = iterate(-3, 6, pstop, 300)
    assert close(max(back), 0.071) and max(back) < LOWKNEE6 and close(LOWKNEE6, 0.211)


def check_hysteresis():
    h0 = -3.2
    assert abs(h0 + 3) < W6  # inside the window
    tip = W6 - 3 - h0
    stop = h0 + 3 + W6
    assert close(tip, 0.615) and close(stop, 0.215)
    assert close(tip + stop, 0.830) and math.isclose(tip + stop, 2 * W6, rel_tol=1e-12)


def cost(c, nu, M, k):
    return F(c) + F(nu) * (1 - (F(k, M) if M else 0))


def public_gain(q, m, R, c, nu, M, k):
    return (R if q == k + 1 + m else 0) - cost(c, nu, M, k)


def contributor_gain(q, m, R, c, nu, M, k):
    return (R if q <= k + 1 + m else 0) - cost(c, nu, M, k)


def check_game():
    eta, c, nu = 2, F(1, 2), 3
    h, J = -eta * (c + nu), eta * nu
    assert h == -7 and J == 6
    assert abs(h + F(J, 2)) == 4 > W6
    assert len(fixed_points(-7, 6)) == 1
    # Norm-tipping contributor-reward example (c < R < c + nu): R=3, c=1, nu=4, eta=2 -> h=-4, J=8.
    R_nt, c_nt, nu_nt, eta_nt = 3, 1, 4, 2
    assert c_nt < R_nt < c_nt + nu_nt
    h_nt, J_nt = eta_nt * (R_nt - c_nt - nu_nt), eta_nt * nu_nt
    assert h_nt == -4 and J_nt == 8
    assert len(fixed_points(h_nt, J_nt)) == 3
    # normTippingGame: R=2, c=1, nu=2, eta=3 -> h=-3, J=6.
    assert len(fixed_points(-3, 6)) == 3


def check_pivotal():
    gains = [public_gain(2, 0, 10, 1, 0, 2, k) for k in range(3)]
    assert gains == [-1, 9, -1]
    assert [g > 0 for g in gains] == [False, True, False]
    # standard: c > 0, nu >= 0, c + nu < R
    assert 1 > 0 and 0 >= 0 and 1 + 0 < 10


def check_l10_counterexample():
    q, R, c, nu, m, n = 2, 10, 1, 0, 0, 3

    def pass_reward(t):
        return R if q <= t + m else 0

    def public_payoff(S, i):
        others = len(S - {i})
        return pass_reward(len(S)) - (cost(c, nu, n - 1, others) if i in S else 0)

    all_cheat = {0, 1, 2}
    assert q - 1 <= len(all_cheat - {0}) == 2
    assert public_payoff(all_cheat, 0) == 10 - 1 == 9
    assert public_payoff(all_cheat - {0}, 0) == 10
    assert public_payoff(all_cheat, 0) < public_payoff(all_cheat - {0}, 0)
    assert public_payoff(all_cheat, 0) - public_payoff(all_cheat - {0}, 0) == -1
    assert public_gain(q, m, R, c, nu, n - 1, 2) == -1


def check_contributor():
    gains = [contributor_gain(2, 0, 10, 1, 0, 2, k) for k in range(3)]
    assert gains == [-1, 9, 9]
    assert [g > 0 for g in gains] == [False, True, True]


def check_tipping():
    p1 = fixed_points(-3, 6)[0]
    assert close(p1, 0.071)
    assert -3 + 1 + 3 == 1 > W6
    its = iterate(-2, 6, p1, 300)
    assert close(its[-1], 0.980)
    back = iterate(-3, 6, its[-1], 300)
    assert close(back[-1], 0.929)
    assert min(back) > HIGHKNEE6 and close(HIGHKNEE6, 0.789)
