"""Checks for the examples of ui/trees/rlvssft-natural-gradient.json.

We rebuild the tabular softmax bandit of LeanInterp.RLvsSFT.NaturalGradient: softmax policy,
return J = E_pi r, advantage A = r - J, gradient pi * A, Fisher matrix F(a,b) = pi(a)([a=b] -
pi(b)), the NPG step theta + eta A and the plain step theta + eta pi * A, and the tilt
pi0 exp(t r) / Z. Exact quantities (policies whose weights are powers of 2, 3, 4, gradients,
Fisher entries, slopes) use fractions.Fraction; quantities that need exp or log (actual softmax
iterates from real logits, entropies, objective values) use floats with math.isclose. The
KL-regularized objective is E_q[r] - beta * sum q ln(q / pi0) (RLForLLM.klRegularizedObjective).
"""
import math
from fractions import Fraction as F

BASE = [F(1, 4), F(1, 4), F(1, 2)]
R = [0, 1, 2]
LN2 = math.log(2)
THETA0 = [0.0, 0.0, LN2]


def close(a, b, tol=1e-12):
    return math.isclose(a, b, rel_tol=tol, abs_tol=tol)


def vclose(u, v, tol=1e-12):
    return len(u) == len(v) and all(close(float(a), float(b), tol) for a, b in zip(u, v))


def softmax(theta):
    m = max(theta)
    e = [math.exp(t - m) for t in theta]
    s = sum(e)
    return [x / s for x in e]


def ret(pi, r):
    return sum(p * x for p, x in zip(pi, r))


def advantage(pi, r):
    j = ret(pi, r)
    return [x - j for x in r]


def gradient(pi, r):
    return [p * a for p, a in zip(pi, advantage(pi, r))]


def fisher(pi):
    n = len(pi)
    return [[pi[a] * ((1 if a == b else 0) - pi[b]) for b in range(n)] for a in range(n)]


def mulvec(M, w):
    return [sum(M[a][b] * w[b] for b in range(len(w))) for a in range(len(M))]


def npg_step(theta, r, eta):
    a = advantage(softmax(theta), r)
    return [t + eta * x for t, x in zip(theta, a)]


def pg_step(theta, r, eta):
    g = gradient(softmax(theta), r)
    return [t + eta * x for t, x in zip(theta, g)]


def normalize(w):
    s = sum(w)
    return [x / s for x in w]


def tilt_exact(pi, r, base_of_exp):
    """Tilt with exp(t r) = base_of_exp ** r, exact when base_of_exp is rational."""
    return normalize([p * F(base_of_exp) ** x for p, x in zip(pi, r)])


def tilt_float(pi, r, t):
    return normalize([float(p) * math.exp(t * x) for p, x in zip(pi, r)])


def entropy(p):
    return -sum(float(x) * math.log(float(x)) for x in p if x > 0)


def kl(q, p):
    return sum(float(a) * math.log(float(a) / float(b)) for a, b in zip(q, p) if a > 0)


def objective(q, r, beta, ref):
    return ret([float(x) for x in q], r) - beta * kl(q, ref)


def check_npg_tilt_path():
    assert vclose(softmax(THETA0), BASE)
    eta = LN2 / 2
    theta = THETA0
    for _ in range(2):
        theta = npg_step(theta, R, eta)
    weights = [BASE[0] * 1, BASE[1] * 2, BASE[2] * 4]
    assert weights == [F(1, 4), F(1, 2), F(2)]
    target = normalize(weights)
    assert target == [F(1, 11), F(2, 11), F(8, 11)]
    assert tilt_exact(BASE, R, 2) == target
    assert vclose(softmax(theta), target)
    assert vclose(tilt_float(BASE, R, 2 * eta), target)


def check_logit_tilt():
    assert vclose(softmax(THETA0), BASE)
    ln3 = math.log(3)
    theta = [t + ln3 * x for t, x in zip(THETA0, R)]
    assert vclose([math.exp(t) for t in theta], [1, 3, 18])
    assert normalize([F(1), F(3), F(18)]) == [F(1, 22), F(3, 22), F(9, 11)]
    assert tilt_exact(BASE, R, 3) == [F(1, 22), F(3, 22), F(9, 11)]
    assert vclose(softmax(theta), [F(1, 22), F(3, 22), F(9, 11)])
    assert vclose(softmax([t + 5 for t in theta]), softmax(theta))


def check_fisher_system():
    Fm = fisher(BASE)
    assert mulvec(Fm, [1, 1, 1]) == [0, 0, 0]
    A = advantage(BASE, R)
    assert [x + F(5, 4) for x in A] == R
    assert mulvec(Fm, R) == gradient(BASE, R)


def check_fisher_matrix():
    Fm = fisher(BASE)
    assert Fm[0] == [F(3, 16), F(-1, 16), F(-1, 8)]
    assert Fm[2] == [F(-1, 8), F(-1, 8), F(1, 4)]
    # diag(pi) - pi pi^T, entry by entry
    for a in range(3):
        for b in range(3):
            assert Fm[a][b] == (BASE[a] if a == b else 0) - BASE[a] * BASE[b]
    w = [1, 0, 0]
    m = ret(BASE, w)
    assert m == F(1, 4)
    formula = [p * (x - m) for p, x in zip(BASE, w)]
    assert formula == [F(3, 16), F(-1, 16), F(-1, 8)] == mulvec(Fm, w)


def check_advantage_solves():
    assert ret(BASE, R) == F(5, 4)
    A = advantage(BASE, R)
    assert A == [F(-5, 4), F(-1, 4), F(3, 4)]
    assert ret(BASE, A) == 0
    g = gradient(BASE, R)
    assert g == [F(-5, 16), F(-1, 16), F(3, 8)]
    Fm = fisher(BASE)
    assert mulvec(Fm, A) == g
    assert mulvec(Fm, [x + 1 for x in A]) == g


def check_npg_steps():
    A = advantage(BASE, R)
    assert A == [F(-5, 4), F(-1, 4), F(3, 4)]
    theta1 = npg_step(THETA0, R, 1.0)
    expect = [t + x - 1.25 for t, x in zip(THETA0, R)]
    assert vclose(theta1, expect)
    pol = softmax(theta1)
    assert vclose(pol, tilt_float(BASE, R, 1.0))
    assert [round(x, 3) for x in pol] == [0.054, 0.147, 0.799]


def check_npg_flow():
    pi = tilt_exact(BASE, R, 2)
    assert pi == [F(1, 11), F(2, 11), F(8, 11)]
    theta = [t + LN2 * x for t, x in zip(THETA0, R)]
    assert vclose(softmax(theta), pi)
    J = ret(pi, R)
    assert J == F(18, 11)
    A = advantage(pi, R)
    assert A == [F(-18, 11), F(-7, 11), F(4, 11)]
    assert [x + J for x in A] == R
    # r solves the Fisher system at this point
    assert mulvec(fisher(pi), R) == gradient(pi, R)


def check_entropy_step():
    p0 = [F(9, 10), F(1, 10)]
    r = [0, 1]
    w = [p0[0] * 1, p0[1] * 9]
    assert w == [F(9, 10), F(9, 10)]
    assert normalize(w) == [F(1, 2), F(1, 2)]
    theta0 = [math.log(0.9), math.log(0.1)]
    theta1 = npg_step(theta0, r, math.log(9))
    assert vclose(softmax(theta1), [0.5, 0.5])
    h0, h1 = entropy(p0), entropy([F(1, 2), F(1, 2)])
    assert round(h0, 3) == 0.325 and close(h1, LN2) and round(h1, 3) == 0.693
    assert h1 > h0


def check_plain_pg():
    eta = 1.0
    theta1 = pg_step(THETA0, R, eta)
    pi1 = softmax(theta1)
    lr = [math.log(a / float(b)) for a, b in zip(pi1, BASE)]
    assert close(lr[1] - lr[0], 0.25) and close(lr[2] - lr[1], 7 / 16)
    g = gradient(BASE, R)
    assert g[1] - g[0] == F(1, 4) and g[2] - g[1] == F(7, 16)
    assert R[1] - R[0] == 1 == R[2] - R[1]
    # affine in r would need equal rises per unit of reward
    assert F(1, 4) != F(7, 16)


def check_affine_criterion():
    U = [F(1, 3)] * 3
    assert ret(U, R) == 1
    g = gradient(U, R)
    assert g == [F(-1, 3), 0, F(1, 3)]
    assert g == [F(1, 3) * x - F(1, 3) for x in R]
    eta = 0.9
    theta = [0.0, 0.0, 0.0]
    assert vclose(softmax(pg_step(theta, R, eta)), tilt_float(U, R, eta / 3))


def check_pg_counterexample():
    g = gradient(BASE, R)
    assert g == [F(-5, 16), F(-1, 16), F(3, 8)]
    s01 = (g[1] - g[0]) / (R[1] - R[0])
    s12 = (g[2] - g[1]) / (R[2] - R[1])
    assert F(-1, 16) + F(5, 16) == F(1, 4) == s01
    assert F(3, 8) + F(1, 16) == F(7, 16) == s12
    # beta = eta * s01 = eta * s12 forces eta = 0
    assert s01 != s12
    for eta in [F(1), F(-2), F(1, 3)]:
        assert eta * s01 != eta * s12


def check_rlhf_optimum():
    theta1 = npg_step(THETA0, R, LN2)
    assert vclose(softmax(theta1), [F(1, 11), F(2, 11), F(8, 11)])
    beta = 1 / (1 * LN2)
    assert round(beta, 2) == 1.44
    # Gibbs policy pi0 exp(r / beta) / Z at this beta
    gibbs = normalize([float(p) * math.exp(x / beta) for p, x in zip(BASE, R)])
    assert vclose(gibbs, [F(1, 11), F(2, 11), F(8, 11)])


def check_gibbs_identity():
    t, eta = 2, LN2
    beta = 1 / (t * eta)
    assert close(beta, 1 / (2 * LN2))
    assert vclose([math.exp(x / beta) for x in R], [4 ** x for x in R])
    w = [BASE[0] * 1, BASE[1] * 4, BASE[2] * 16]
    assert w == [F(1, 4), F(1), F(8)] and sum(w) == F(37, 4)
    target = normalize(w)
    assert target == [F(1, 37), F(4, 37), F(32, 37)]
    theta = THETA0
    for _ in range(t):
        theta = npg_step(theta, R, eta)
    assert vclose(softmax(theta), target)


def check_unique_maximizer():
    beta = 1 / LN2
    opt = [F(1, 11), F(2, 11), F(8, 11)]
    v_opt = objective(opt, R, beta, BASE)
    assert close(v_opt, math.log(F(11, 4)) / LN2)
    assert round(v_opt, 2) == 1.46
    v_base = objective(BASE, R, beta, BASE)
    assert close(v_base, 1.25) and ret(BASE, R) == F(5, 4)
    point = [0, 0, 1]
    assert close(kl(point, BASE), LN2)
    v_point = objective(point, R, beta, BASE)
    assert close(v_point, 1.0)
    assert v_point < v_base < v_opt


def check_proximal_step():
    pi1 = [F(1, 11), F(2, 11), F(8, 11)]
    w = [pi1[0] * 1, pi1[1] * 2, pi1[2] * 4]
    assert w == [F(1, 11), F(4, 11), F(32, 11)]
    pi2 = normalize(w)
    assert pi2 == [F(1, 37), F(4, 37), F(32, 37)] == tilt_exact(BASE, R, 4)
    theta = npg_step(npg_step(THETA0, R, LN2), R, LN2)
    assert vclose(softmax(theta), pi2)
    # the step maximizes E_q r - (1/eta) KL(q || pi1): it beats pi1 and a perturbation
    beta = 1 / LN2
    v2 = objective(pi2, R, beta, pi1)
    assert v2 > objective(pi1, R, beta, pi1)
    assert v2 > objective([F(2, 37), F(3, 37), F(32, 37)], R, beta, pi1)
