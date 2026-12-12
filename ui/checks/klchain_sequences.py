"""Checks for the numbers in ui/trees/klchain-sequences.json.

The running example: alphabet {a, b} (indices 0, 1), T = 2. Under P the first symbol is a with
probability 1/4 and the second copies the first. Under Q every symbol is a fair coin.
klDiv follows the repository convention: sum of p ln(p / q), with 0 ln(.) = 0 and ln(p / 0) = 0.
"""
import itertools
import math

ln = math.log


def close(x, y, digits):
    """x printed with `digits` decimals equals y."""
    assert abs(x - y) <= 0.5 * 10 ** (-digits) + 1e-12, (x, y, digits)


def kl(p, q):
    """The repository's klDiv: terms with p = 0 vanish, and ln(p / 0) is read as 0."""
    total = 0.0
    for pi, qi in zip(p, q):
        if pi == 0:
            continue
        total += pi * (ln(pi / qi) if qi != 0 else 0.0)
    return total


def P_kernel(t, prefix):
    if t == 0:
        return (0.25, 0.75)
    return tuple(1.0 if a == prefix[0] else 0.0 for a in (0, 1))


def Q_kernel(t, prefix):
    return (0.5, 0.5)


def seq_law(K, T):
    """Law of the first T symbols as a dict from tuples to probabilities."""
    law = {(): 1.0}
    for t in range(T):
        law = {x + (a,): px * K(t, x)[a] for x, px in law.items() for a in (0, 1)}
    return law


def law_kl(Pk, Qk, T):
    P, Q = seq_law(Pk, T), seq_law(Qk, T)
    keys = sorted(P)
    return kl([P[k] for k in keys], [Q[k] for k in keys])


def step_terms(Pk, Qk, T):
    """sum_x P_t(x) D(P_t(.|x) || Q_t(.|x)) for each t < T."""
    out = []
    for t in range(T):
        Pt = seq_law(Pk, t)
        out.append(sum(px * kl(Pk(t, x), Qk(t, x)) for x, px in Pt.items()))
    return out


def check_chain_rule_sequences():
    D = law_kl(P_kernel, Q_kernel, 2)
    assert abs(D - 0.75 * ln(3)) < 1e-12
    close(D, 0.824, 3)
    s0, s1 = step_terms(P_kernel, Q_kernel, 2)
    close(s0, 0.131, 3)
    assert abs(s1 - ln(2)) < 1e-12
    close(ln(2), 0.693, 3)
    assert abs(s0 + s1 - D) < 1e-12
    assert abs(0.131 + 0.693 - 0.824) < 1e-12


def check_two_stage():
    u, u2 = (0.25, 0.75), (0.5, 0.5)
    v = {0: (0.5, 0.5), 1: (1.0, 0.0)}
    v2 = {0: (0.5, 0.5), 1: (0.5, 0.5)}
    first = kl(u, u2)
    second = sum(u[a] * kl(v[a], v2[a]) for a in (0, 1))
    close(first, 0.131, 3)
    assert abs(second - 0.75 * ln(2)) < 1e-12
    close(second, 0.520, 3)
    joint = [u[a] * v[a][b] for a in (0, 1) for b in (0, 1)]
    joint2 = [u2[a] * v2[a][b] for a in (0, 1) for b in (0, 1)]
    assert joint == [1 / 8, 1 / 8, 3 / 4, 0.0]
    assert joint2 == [0.25] * 4
    J = kl(joint, joint2)
    close(J, 0.651, 3)
    assert abs(J - first - second) < 1e-12
    assert abs(0.131 + 0.520 - 0.651) < 1e-12


def check_log_split():
    p1 = p2 = 0.5
    q1 = q2 = 0.25
    lhs = p1 * p2 * ln(p1 * p2 / (q1 * q2))
    assert abs(lhs - 0.25 * ln(4)) < 1e-12
    close(lhs, 0.347, 3)
    t1 = p2 * (p1 * ln(p1 / q1))
    t2 = p1 * (p2 * ln(p2 / q2))
    assert abs(t1 - 0.25 * ln(2)) < 1e-12 and abs(t2 - 0.25 * ln(2)) < 1e-12
    assert abs(t1 + t2 - 0.5 * ln(2)) < 1e-12
    assert abs(0.5 * ln(2) - 0.25 * ln(4)) < 1e-12


def check_abs_cont():
    q = (0.5, 0.5, 0.0)
    good = (0.25, 0.75, 0.0)
    bad = (0.25, 0.25, 0.5)
    assert all(pi == 0 for pi, qi in zip(good, q) if qi == 0)
    close(kl(good, q), 0.131, 3)
    assert any(pi != 0 for pi, qi in zip(bad, q) if qi == 0)
    val = kl(bad, q)
    assert abs(val - 0.5 * ln(0.5)) < 1e-12
    close(val, -0.347, 3)


def check_seq_law():
    Q2 = seq_law(Q_kernel, 2)
    assert len(Q2) == 4 and all(abs(v - 0.25) < 1e-12 for v in Q2.values())


def check_snoc_step():
    P1 = seq_law(P_kernel, 1)
    P2 = seq_law(P_kernel, 2)
    assert P1[(1,)] == 0.75 and P_kernel(1, (1,))[1] == 1.0
    assert P2[(1, 1)] == 0.75 == P1[(1,)] * P_kernel(1, (1,))[1]
    assert P2[(1, 0)] == 0.0 == P1[(1,)] * P_kernel(1, (1,))[0]


def check_mass_domination():
    P2 = seq_law(P_kernel, 2)
    Q2 = seq_law(Q_kernel, 2)
    assert [P2[k] for k in sorted(P2)] == [0.25, 0.0, 0.0, 0.75]
    assert sum(P2.values()) == 1.0
    assert all(v == 0.25 > 0 for v in Q2.values())


def check_prefix_law():
    P2 = seq_law(P_kernel, 2)
    P1 = seq_law(P_kernel, 1)
    m0 = P2[(0, 0)] + P2[(0, 1)]
    m1 = P2[(1, 0)] + P2[(1, 1)]
    assert (m0, m1) == (0.25, 0.75) == (P1[(0,)], P1[(1,)])


def check_induction():
    D2 = law_kl(P_kernel, Q_kernel, 2)
    D1 = law_kl(P_kernel, Q_kernel, 1)
    P1 = seq_law(P_kernel, 1)
    step = sum(px * kl(P_kernel(1, x), Q_kernel(1, x)) for x, px in P1.items())
    assert abs(step - (0.25 * ln(2) + 0.75 * ln(2))) < 1e-12
    assert abs(D2 - D1 - step) < 1e-12
    close(D1, 0.131, 3)
    close(step, 0.693, 3)
    close(D2, 0.824, 3)
    # At T = 0 both laws are 1 on the empty sequence.
    assert law_kl(P_kernel, Q_kernel, 0) == 0.0


def check_hypotheses():
    def Q1(t, prefix):
        return (1.0, 1.0)

    assert sum(Q1(0, ())) == 2.0
    Q2 = seq_law(Q1, 2)
    assert all(v == 1.0 for v in Q2.values())
    D = law_kl(P_kernel, Q1, 2)
    assert abs(D - (0.25 * ln(0.25) + 0.75 * ln(0.75))) < 1e-12
    close(D, -0.562, 3)
    s0, s1 = step_terms(P_kernel, Q1, 2)
    close(s0, -0.562, 3)
    assert s1 == 0.0
    assert abs(s0 + s1 - D) < 1e-12


def check_tensorization():
    p, q, n = (0.25, 0.75), (0.5, 0.5), 3
    seqs = list(itertools.product((0, 1), repeat=n))
    assert len(seqs) == 8
    P = [math.prod(p[i] for i in s) for s in seqs]
    Q = [math.prod(q[i] for i in s) for s in seqs]
    D = kl(P, Q)
    close(D, 0.392, 3)
    d = kl(p, q)
    close(d, 0.1308, 4)
    assert abs(D - 3 * d) < 1e-12
    close(3 * 0.1308, 0.392, 3)


if __name__ == "__main__":
    for name, fn in list(globals().items()):
        if name.startswith("check_") and callable(fn):
            fn()
            print(name, "ok")
