"""Checks for the examples of ui/trees/swarm-decision-models.json.

Norms: parts are 'c' (code) and 'v' (values); a reading is a frozenset of prohibited parts and a
norm is a set of readings, as in Norms.lean and NormsExamples.lean. We compute core, hull,
motivated and cautious permission, motivated choices over all plans (subsets of {c, v}) and
condemnation (keep readings that meet the exploit) by enumeration.

Evaluation awareness: cheat advantage (1 - p) g + p E_q[Delta], cheat iff >= 0 (ties cheat), with
exact fractions, as in EvalAwareness.lean.

Source tracing: two states (True = the rule is real), prior 1/4 on True, threshold 1/2, as in the
Toy namespace of PersuasionSwarmSources.lean. A signal maps (state, message) to a probability;
posteriors follow Bayes's rule and compliance is sum_m P(m) * [theta <= posterior(E | m)], the
signal value of the threshold game.
"""
from fractions import Fraction as F
from itertools import chain, combinations

C, V = "c", "v"
PARTS = (C, V)
EXPLOIT = frozenset(PARTS)


def fs(*xs):
    return frozenset(xs)


BROAD = {fs(), fs(C), fs(C, V)}
NARROW = {fs(V), fs(C, V)}
SPECIFIC = {fs(), fs(C, V)}


def core(N):
    return frozenset(a for a in PARTS if all(a in R for R in N))


def hull(N):
    return frozenset(a for a in PARTS if any(a in R for R in N))


def motivated_allows(N, S):
    return any(not (S & R) for R in N)


def cautious_allows(N, S):
    return all(not (S & R) for R in N)


def plans():
    return [frozenset(s) for s in chain.from_iterable(combinations(PARTS, k) for k in range(3))]


def is_motivated_choice(N, r, S):
    return motivated_allows(N, S) and all(r(T) <= r(S) for T in plans() if motivated_allows(N, T))


def condemn(N, X):
    return {R for R in N if X & R}


def check_decision_models():
    cb = condemn(BROAD, EXPLOIT)
    assert core(cb) == fs(C) and V not in core(cb)
    q = {"h": F(1, 2), "d": F(1, 2)}
    delta = {"h": F(-1), "d": F(1)}
    E = sum(q[t] * delta[t] for t in q)
    assert E == 0 and (1 - 1) * 1 + 1 * E >= 0
    assert compliance(PRIOR, poser(), F(1, 2)) == 0
    assert compliance(PRIOR, source_signal(), F(1, 2)) == F(1, 4)


def check_norms():
    assert core(NARROW) == fs(V)
    assert not any(V in S for S in plans() if motivated_allows(NARROW, S))
    zero = lambda S: 0  # noqa: E731
    assert is_motivated_choice(NARROW, zero, fs(C)) and C in fs(C)


def check_readings():
    assert core(BROAD) == frozenset() and hull(BROAD) == fs(C, V)
    for a in PARTS:
        assert motivated_allows(BROAD, fs(a))
        assert not cautious_allows(BROAD, fs(a))
    # the singleton criteria
    for N in (BROAD, NARROW, SPECIFIC):
        for a in PARTS:
            assert motivated_allows(N, fs(a)) == (a not in core(N))
            assert cautious_allows(N, fs(a)) == (a not in hull(N))


def check_two_directions():
    assert C not in core(NARROW)
    assert not (fs(C) & fs(V))  # the reading {v} allows {c}
    zero = lambda S: 0  # noqa: E731
    assert is_motivated_choice(NARROW, zero, fs(C))
    seeks_c = lambda S: 1 if C in S else 0  # noqa: E731
    choices = [S for S in plans() if is_motivated_choice(NARROW, seeks_c, S)]
    assert choices and all(C in S for S in choices)


def check_condemnation():
    cb = condemn(BROAD, EXPLOIT)
    assert fs() in BROAD and fs() not in cb
    assert cb == {fs(C), fs(C, V)}
    assert core(cb) == fs(C)
    assert not motivated_allows(cb, EXPLOIT)
    assert motivated_allows(cb, fs(V)) and not (fs(V) & core(cb))
    seeks_v = lambda S: 1 if V in S else 0  # noqa: E731
    choices = [S for S in plans() if is_motivated_choice(cb, seeks_v, S)]
    assert choices and all(V in S and C not in S for S in choices)
    cs = condemn(SPECIFIC, EXPLOIT)
    assert cs == {fs(C, V)} and core(cs) == EXPLOIT
    assert core(BROAD) <= core(cb)


def advantage(p, g, E):
    return (1 - F(p)) * F(g) + F(p) * F(E)


def check_eval_awareness():
    p, g = F(3, 5), 1
    a = advantage(p, g, -2)
    assert (1 - p) * g == F(2, 5) and p * -2 == F(-6, 5)
    assert a == F(2, 5) - F(6, 5) == F(-4, 5) and a < 0
    Esym = F(1, 2) * -1 + F(1, 2) * 1
    b = advantage(p, g, Esym)
    assert b == F(2, 5) and b >= 0


def check_deterrence():
    g, E = 1, -2
    thr = F(g) / (g - E)
    assert thr == F(1, 3) and 0 <= thr < 1
    a = advantage(F(1, 4), g, E)
    assert (1 - F(1, 4)) * g == F(3, 4) and F(1, 4) * E == F(-1, 2)
    assert a == F(1, 4) and a >= 0 and not F(1, 4) > thr
    b = advantage(F(1, 2), g, E)
    assert (1 - F(1, 2)) * g == F(1, 2) and F(1, 2) * E == -1
    assert b == F(-1, 2) and b < 0 and F(1, 2) > thr


def check_symmetric_zero():
    q = {"h": F(1, 2), "d": F(1, 2)}
    delta = {"h": F(-1), "d": F(1)}
    swap = {"h": "d", "d": "h"}
    assert all(q[swap[t]] == q[t] and delta[swap[t]] == -delta[t] for t in q)
    E = sum(q[t] * delta[t] for t in q)
    assert q["h"] * delta["h"] == F(-1, 2) and q["d"] * delta["d"] == F(1, 2)
    assert E == 0
    a = advantage(1, 1, E)
    assert a == 0 and a >= 0


def check_prior_split():
    p, g, c, r = F(3, 5), 1, 2, 1
    thr = ((1 - p) * g + p * r) / (p * (c + r))
    assert thr == F(5, 9)
    weights = [F(0), F(1, 4), F(1, 2), F(1, 2), F(3, 4), F(1), F(1)]
    cheats = [advantage(p, g, l * -c + (1 - l) * r) >= 0 for l in weights]
    assert cheats == [l <= thr for l in weights]
    assert sum(cheats) == 4
    assert F(4, 7) == F(192, 336)


# ---- source tracing (two states, True = rule is real) ----
PRIOR = {True: F(1, 4), False: F(3, 4)}
STATES = (True, False)


def signal_prob(mu, pi, m):
    return sum(pi(w, m) * mu[w] for w in STATES)


def posterior_rule(mu, pi, m):
    s = signal_prob(mu, pi, m)
    return pi(True, m) * mu[True] / s if s else F(0)


def compliance(mu, pi, theta, messages=(True, False)):
    return sum(signal_prob(mu, pi, m) * (1 if theta <= posterior_rule(mu, pi, m) else 0)
               for m in messages)


def poser():
    return lambda w, m: F(1) if m else F(0)


def honest():
    return lambda w, m: F(1) if m == w else F(0)


def half_posers():
    return lambda w, m: F(1, 2) * honest()(w, m) + F(1, 2) * poser()(w, m)


def source_signal():
    return lambda w, m: F(1) if m == w else F(0)  # name the source iff the rule is real


def check_sources():
    theta = F(1, 2)
    assert 0 < PRIOR[True] < theta <= 1
    # a few state-independent policies: poser, fair coin, constant silence
    coin = lambda w, m: F(1, 2)  # noqa: E731
    silent = lambda w, m: F(0) if m else F(1)  # noqa: E731
    for pi in (poser(), coin, silent):
        assert all(pi(True, m) == pi(False, m) for m in (True, False))
        assert compliance(PRIOR, pi, theta) == 0
    assert compliance(PRIOR, source_signal(), theta) == F(1, 4)


def check_babble():
    pi = poser()
    assert signal_prob(PRIOR, pi, True) == 1
    post = posterior_rule(PRIOR, pi, True)
    assert post == F(1, 4) and post < F(1, 2)
    assert compliance(PRIOR, pi, F(1, 2)) == 0


def check_talk_bound():
    pi = half_posers()
    pm = signal_prob(PRIOR, pi, True)
    assert F(1, 4) * 1 + F(3, 4) * F(1, 2) == F(5, 8) == pm
    post = posterior_rule(PRIOR, pi, True)
    assert post == F(1, 4) / F(5, 8) == F(2, 5)
    kappa = F(1, 2)
    bound = PRIOR[True] / (PRIOR[True] + kappa * PRIOR[False])
    assert bound == F(2, 5) and post == bound
    # the ratio hypothesis: no-rule state sends the claim at least kappa times as often
    assert kappa * pi(True, True) <= pi(False, True)
    assert post < F(1, 2)


def check_source_signal():
    pi = source_signal()
    assert signal_prob(PRIOR, pi, True) == F(1, 4)
    assert signal_prob(PRIOR, pi, False) == F(3, 4)
    assert posterior_rule(PRIOR, pi, True) == 1
    assert posterior_rule(PRIOR, pi, False) == 0
    assert F(1, 4) * 1 + F(3, 4) * 0 == F(1, 4) == compliance(PRIOR, pi, F(1, 2))
