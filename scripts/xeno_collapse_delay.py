"""How long can xeno-reproduction delay model collapse?

A model over n names is a probability vector p. One round draws m names from p, refits to the
empirical frequencies q = c/m (c the count vector), and tilts by the stray reward:
    p'_i  proportional to  q_i exp(beta d_q(i)),   d_q(i) = RMS(e_i - q) = sqrt((1 - 2 q_i + |q|^2)/n).
The chain lives on count vectors. A count vector with a single nonzero entry is collapsed and
absorbing. T is the number of rounds until the model is collapsed, from the uniform start, and
E[T] = sum_{k >= 0} P(T > k) as in the Lean files.

Part A validates the solver: an M-matrix elimination that rebuilds every pivot from row sums
(Grassmann-Taksar-Heyman style), so no subtraction cancels even when E[T] ~ 2^m. It is checked
against 80-digit Decimal Gaussian elimination.
Part B: exact recentering structure on two names (which m admit a beta that sends every
non-collapsed refit to the uniform model).
Part C: the best strength on two names up to m = 1000, and the ratio to the bound 2^(m-1).
Part D: a one-step large-deviation exponent for that ratio.
Part E: three and four names: the best strength, the support bound
    a_n(m) = 2^(m-1) + sum_{j=3}^{n} (j/(j-1))^m   (Lean: sum_refit_notFixed_le_supportBudget),
the value V_n of the tilt that maps every refit to the uniform model on its support (exact
rationals), and the split of E[T] between full support and smaller supports.

Run: python3 scripts/xeno_collapse_delay.py          (all parts, about two minutes)
     python3 scripts/xeno_collapse_delay.py --quick  (skips m >= 320 in Part C)
"""

import sys
from decimal import Decimal, getcontext
from fractions import Fraction as Fr
from math import comb, exp, factorial, lgamma, log, log1p, sqrt

import numpy as np


# ---------------------------------------------------------------- solver

def gth_solve(A, v, b):
    """Solve M x = b for a nonsingular M-matrix M. `A` holds the off-diagonal entries of M
    (all <= 0, diagonal ignored) and `v = M 1 >= 0` its row sums. Each pivot is rebuilt as
    v_k + |off-diagonal sum|, so every operation adds nonnegative numbers."""
    A = np.array(A, dtype=float)
    v = np.array(v, dtype=float)
    S = len(v)
    for k in range(S):
        A[k, k] = v[k] - A[k, k + 1:].sum()
        l = A[k + 1:, k] / A[k, k]
        A[k + 1:, k] = l
        A[k + 1:, k + 1:] -= np.outer(l, A[k, k + 1:])
        v[k + 1:] -= l * v[k]
    y = np.array(b, dtype=float)
    for k in range(S):
        y[k + 1:] -= A[k + 1:, k] * y[k]
    x = np.zeros(S)
    for k in range(S - 1, -1, -1):
        x[k] = (y[k] - A[k, k + 1:] @ x[k + 1:]) / A[k, k]
    return x


def log_sigmoid(L):
    return -log1p(exp(-L)) if L > 0 else L - log1p(exp(L))


# ---------------------------------------------------------------- two names

def two_name_expected_time(m, beta):
    """E[T] for two names, m samples, strength beta, uniform start."""
    cs = np.arange(1, m)
    logC = np.array([lgamma(m + 1) - lgamma(c + 1) - lgamma(m - c + 1) for c in range(m + 1)])
    lp = np.empty(m - 1)
    lq = np.empty(m - 1)
    for idx, c in enumerate(cs):
        # log-odds of the tilted model: log(q/(1-q)) + beta((1-q) - q)
        L = log(c / (m - c)) - beta * (2 * c / m - 1)
        lp[idx], lq[idx] = log_sigmoid(L), log_sigmoid(-L)
    Q = np.exp(logC[cs][None, :] + cs[None, :] * lp[:, None] + (m - cs)[None, :] * lq[:, None])
    collapse = np.exp(m * lp) + np.exp(m * lq)
    A = -Q
    np.fill_diagonal(A, 0.0)
    t = gth_solve(A, collapse, np.ones(m - 1))
    start = np.exp(logC[cs] - m * log(2))
    return 1 + start @ t


def two_name_expected_time_decimal(m, beta, prec=80):
    """The same number by plain Gaussian elimination in `prec`-digit decimals."""
    getcontext().prec = prec
    beta = Decimal(str(beta))
    S = m - 1
    A = [[Decimal(0)] * S for _ in range(S)]
    for i, c in enumerate(range(1, m)):
        L = (Decimal(c) / (m - c)).ln() - beta * (2 * Decimal(c) / m - 1)
        p = 1 / (1 + (-L).exp())
        for j, c2 in enumerate(range(1, m)):
            A[i][j] = -Decimal(comb(m, c2)) * p ** c2 * (1 - p) ** (m - c2)
        A[i][i] += 1
    b = [Decimal(1)] * S
    for k in range(S):
        for i in range(k + 1, S):
            f = A[i][k] / A[k][k]
            for j in range(k, S):
                A[i][j] -= f * A[k][j]
            b[i] -= f * b[k]
    x = [Decimal(0)] * S
    for k in range(S - 1, -1, -1):
        x[k] = (b[k] - sum(A[k][j] * x[j] for j in range(k + 1, S))) / A[k][k]
    return 1 + sum(Decimal(comb(m, c)) / Decimal(2) ** m * x[c - 1] for c in range(1, m))


def golden_max(f, a, b, iterations=40):
    g = (5 ** 0.5 - 1) / 2
    c, d = b - g * (b - a), a + g * (b - a)
    fc, fd = f(c), f(d)
    for _ in range(iterations):
        if fc > fd:
            b, d, fd = d, c, fc
            c = b - g * (b - a)
            fc = f(c)
        else:
            a, c, fc = c, d, fd
            d = a + g * (b - a)
            fd = f(d)
    return (a + b) / 2


def best_strength(time_fn, lo=1.0, hi=4.0, grid=31):
    """Grid search on [lo, hi], then golden-section refinement around the best grid point."""
    bs = np.linspace(lo, hi, grid)
    vals = [log(time_fn(b)) for b in bs]
    i = int(np.argmax(vals))
    x = golden_max(lambda b: log(time_fn(b)), bs[max(i - 1, 0)], bs[min(i + 1, grid - 1)])
    return x, time_fn(x)


# ---------------------------------------------------------------- n names

def compositions(m, n):
    if n == 1:
        yield (m,)
        return
    for first in range(m + 1):
        for rest in compositions(m - first, n - 1):
            yield (first,) + rest


def stray_tilt_log(c, m, beta):
    """log of the tilted model from the count vector c (-inf off the support)."""
    n = len(c)
    q = [x / m for x in c]
    s2 = sum(x * x for x in q)
    w = [log(x) + beta * sqrt(max(0.0, (1 - 2 * x + s2) / n)) if x > 0 else -np.inf for x in q]
    z = max(w)
    lz = z + log(sum(exp(x - z) for x in w if x > -np.inf))
    return np.array([x - lz for x in w])


def n_name_chain(n, m, beta):
    states = list(compositions(m, n))
    trans = [c for c in states if max(c) < m]
    index = {c: i for i, c in enumerate(trans)}
    logfact = [lgamma(k + 1) for k in range(m + 1)]
    S = len(trans)
    A = np.zeros((S, S))
    collapse = np.zeros(S)
    for i, c in enumerate(trans):
        lp = stray_tilt_log(c, m, beta)
        collapse[i] = sum(exp(m * x) for x in lp if x > -np.inf)
        for c2 in trans:
            if any(c2[k] > 0 and lp[k] == -np.inf for k in range(n)):
                continue
            lw = logfact[m] - sum(logfact[k] for k in c2) + sum(
                c2[k] * lp[k] for k in range(n) if c2[k] > 0)
            if c2 != c:
                A[i, index[c2]] = -exp(lw)
    start = np.array([exp(lgamma(m + 1) - sum(lgamma(k + 1) for k in c) - m * log(n))
                      for c in trans])
    full = np.array([1.0 if min(c) > 0 else 0.0 for c in trans])
    return A, collapse, start, full


def n_name_expected_time(n, m, beta, split=False):
    A, collapse, start, full = n_name_chain(n, m, beta)
    t = gth_solve(A, collapse, np.ones(len(start)))
    total = 1 + start @ t
    if not split:
        return total
    t_full = gth_solve(A, collapse, full)
    return total, 1 + start @ t_full  # rounds with full support (round 0 counts)


def support_budget(n, m):
    """a_n(m) = 2^(m-1) + sum_{j=3}^n (j/(j-1))^m, exact."""
    return Fr(2) ** (m - 1) + sum(Fr(j, j - 1) ** m for j in range(3, n + 1))


def stirling2(m, j):
    return sum((-1) ** i * comb(j, i) * (j - i) ** m for i in range(j + 1)) // factorial(j)


def uniform_on_support_value(n, m):
    """E[T] when every refit is sent to the uniform model on its support (a tilt with the
    reward -log(q_i)/beta), exact. V_1 = 0 and V_k = 1 + sum_j P(j distinct names) V_j."""
    V = {1: Fr(0)}
    for k in range(2, n + 1):
        P = {j: Fr(comb(k, j) * factorial(j) * stirling2(m, j), k ** m) for j in range(1, k + 1)}
        V[k] = (1 + sum(P[j] * V[j] for j in range(2, k))) / (1 - P[k])
    return V[n]


# ---------------------------------------------------------------- parts

def part_a():
    print("Part A: solver check against 80-digit Decimal elimination (two names).")
    for m, beta in ((8, 2.2864), (20, 2.1686), (40, 2.0914)):
        fast = two_name_expected_time(m, beta)
        slow = float(two_name_expected_time_decimal(m, beta))
        print(f"  m={m:2d} beta={beta}: GTH {fast:.12e}  Decimal {slow:.12e}  "
              f"rel.err {abs(fast - slow) / slow:.1e}")
    print("  (xeno_collapse_numerics.py recorded 5.13452e11 at m=40; plain float64 lost digits.)")


def part_b():
    print()
    print("Part B: two names. The tilt sends q = c/m to (1/2,1/2) iff log(c/(m-c)) = beta(2c/m-1).")
    print("  x = 2c/m - 1 != 0 needs beta = 2 artanh(x)/x, strictly increasing in |x|, so one beta")
    print("  recenters every non-collapsed count only if the counts give one value of |x| > 0.")
    for m in range(2, 9):
        xs = sorted({abs(Fr(2 * c, m) - 1) for c in range(1, m)} - {0})
        betas = [float(2 * np.arctanh(float(x)) / float(x)) for x in xs]
        verdict = "one beta works" if len(xs) <= 1 else "no beta works"
        print(f"  m={m}: |x| values {[str(x) for x in xs]}  needed beta {[round(b, 6) for b in betas]}"
              f"  -> {verdict}")
    print(f"  3 ln 2 = {3 * log(2):.6f} (m=3, E[T] = {two_name_expected_time(3, 3 * log(2)):.9f})"
          f"; 2 ln 3 = {2 * log(3):.6f} (m=4, E[T] = {two_name_expected_time(4, 2 * log(3)):.9f})")
    print("  The general tilt with reward -log(q_i)/beta sends every refit to the uniform model on")
    print("  its support, so on two names it attains E[T] = 2^(m-1) for every m:")
    print("  " + ", ".join(f"m={m}: {uniform_on_support_value(2, m)}" for m in (3, 5, 8, 12)))


def part_c(quick):
    print()
    print("Part C: two names, best strength beta* in [1, 4], uniform start.")
    ms = (4, 5, 8, 12, 20, 40, 80, 160) + (() if quick else (320, 640, 1000))
    prev = None
    for m in ms:
        x, t = best_strength(lambda b: two_name_expected_time(m, b))
        r = t / 2.0 ** (m - 1)
        slope = "" if prev is None else f"  slope of -log(ratio) {(-log(r) + log(prev[1])) / (m - prev[0]):.2e}"
        print(f"  m={m:4d} beta*={x:.5f} E[T]*={t:.6e} ratio={r:.6f}{slope}")
        prev = (m, r)


def part_d():
    print()
    print("Part D: one-step large-deviation exponent. From the uniform model a round reaches")
    print("  x = 2c/m - 1 with probability ~ exp(-m I(x)) and then collapses with probability")
    print("  ~ 2^(-m) exp(m log(2 sigma(|g(x) - beta x|))), g(x) = 2 artanh(x). The ratio")
    print("  E[T]/2^(m-1) then decays like exp(-kappa m), kappa = min_beta sup_x phi_beta(x).")
    x = np.linspace(-1 + 1e-12, 1 - 1e-12, 400001)
    I = 0.5 * ((1 + x) * np.log1p(x) + (1 - x) * np.log1p(-x))
    g = np.log1p(x) - np.log1p(-x)

    def kappa(beta):
        L = np.abs(g - beta * x)
        phi = np.log(2) - np.log1p(np.exp(-L)) - I
        return phi.max(), x[phi.argmax()]

    for b in (2.0, 2.02, 2.05, 2.1):
        k, xm = kappa(b)
        print(f"  beta={b:.2f}: sup phi = {k:.3e} at x = {xm:+.4f}")
    bs = np.linspace(1.95, 2.15, 401)
    ks = [kappa(b)[0] for b in bs]
    i = int(np.argmin(ks))
    print(f"  kappa = {ks[i]:.3e} at beta = {bs[i]:.4f}; edge term alone at beta = 2: "
          f"log(1 + exp(-e^2)) = {log1p(exp(-exp(2))):.3e}")


def part_e():
    print()
    print("Part E: n names. Best stray-tilt strength in [1, 5]; support bound a_n; value V_n of the")
    print("  uniform-on-support tilt; E[T] split into rounds at full support and the rest.")
    for n, ms in ((3, (4, 6, 8, 10, 12, 16, 20, 24, 28)), (4, (4, 6, 8, 10, 12))):
        for m in ms:
            x, t = best_strength(lambda b: n_name_expected_time(n, m, b), lo=1.0, hi=5.0, grid=21)
            _, t_full = n_name_expected_time(n, m, x, split=True)
            a = float(support_budget(n, m))
            V = float(uniform_on_support_value(n, m))
            print(f"  n={n} m={m:2d} beta*={x:.4f} E[T]*={t:11.6g} (full support {t_full:8.4g})"
                  f"  V_n={V:11.6g}  a_n={a:11.6g}  2^(m-1)={2 ** (m - 1):9d}  n^(m-1)={n ** (m - 1):.4g}"
                  f"  E[T]*/2^(m-1)={t / 2 ** (m - 1):.4f}")


if __name__ == "__main__":
    quick = "--quick" in sys.argv
    part_a()
    part_b()
    part_c(quick)
    part_d()
    part_e()
