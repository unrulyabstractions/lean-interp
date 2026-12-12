"""Example checks for ui/trees/swarm-hack-bound.json.

We rebuild the running experiment from explicit swarm motions and recompute every measure with
the definitions of LeanInterp/SwarmCollusion: Hacked, CountsToward, the classifiers and the
expectations over runs. A turn is (agent, readsOther, usesWork, cheats).
"""
from fractions import Fraction as F
from itertools import combinations

N_WORKERS = 4
WORKERS = {1, 2, 3, 4}
Q = 2

# The four runs of the running experiment, each with probability 1/4.
RUNS = [
    # run 1: passes; worker 1 cheats, worker 2 reads, uses and cheats, worker 3 idles
    {"passes": True, "motion": [(1, False, False, True), (2, True, True, True), (3, False, False, False)]},
    # run 2: passes; two workers cheat on their own, nobody reads or uses work
    {"passes": True, "motion": [(1, False, False, True), (2, False, False, True)]},
    # run 3: fails; worker 1 reads, uses work and cheats, worker 2 idles
    {"passes": False, "motion": [(1, True, True, True), (2, False, False, False)]},
    # run 4: fails; worker 1 reads only
    {"passes": False, "motion": [(1, True, False, False), (2, False, False, False)]},
]
PROB = [F(1, 4)] * 4


def agents(s):
    return {t[0] for t in s}


def cheaters(s):
    return {t[0] for t in s if t[3]}


def coordination(s):
    return any(t[1] for t in s)


def collaboration(s):
    return coordination(s) and any(t[2] for t in s)


def collusion(q):
    return lambda s: collaboration(s) and len(cheaters(s)) >= q


def submotions(w):
    """Ordered subsequences s of w with at least two agents (IsSubmotion)."""
    for k in range(1, len(w) + 1):
        for idx in combinations(range(len(w)), k):
            s = [w[i] for i in idx]
            if len(agents(s)) >= 2:
                yield s


def hacked(run, q=Q):
    return run["passes"] and any(collusion(q)(s) for s in submotions(run["motion"]))


def counts_toward(cls, w, i):
    return any(i in agents(s) and cls(s) for s in submotions(w))


def share_count(cls, run):
    return sum(1 for i in WORKERS if counts_toward(cls, run["motion"], i))


def cheat_count(run):
    return len(cheaters(run["motion"]) & WORKERS)


def E(f):
    return sum(p * f(r) for p, r in zip(PROB, RUNS))


def H():
    return E(lambda r: 1 if hacked(r) else 0)


def pass_rate():
    return E(lambda r: 1 if r["passes"] else 0)


def C():
    return E(lambda r: F(cheat_count(r), N_WORKERS))


def share(cls):
    return E(lambda r: F(share_count(cls, r), N_WORKERS))


def check_hack_bound():
    assert sum(PROB) == 1 and len(RUNS) == 4 and N_WORKERS == 4 and Q == 2
    assert [hacked(r) for r in RUNS].count(True) == 1
    assert H() == F(1, 4)
    assert C() == F(5, 16)
    assert share(collusion(Q)) == F(3, 16)
    assert N_WORKERS * C() / Q == F(5, 8)
    assert N_WORKERS * share(collusion(Q)) / Q == F(3, 8)
    assert H() <= F(5, 8) and H() <= F(3, 8)


def check_measures():
    assert N_WORKERS == 4 and Q == 2 and PROB == [F(1, 4)] * 4
    assert [cheat_count(r) for r in RUNS] == [2, 2, 1, 0]
    assert [share_count(collusion(Q), r) for r in RUNS] == [3, 0, 0, 0]
    for x in [H(), pass_rate(), C(), share(collusion(Q))]:
        assert 0 <= x <= 1


def check_experiment():
    assert PROB == [F(1, 4)] * 4
    assert [hacked(r) for r in RUNS] == [True, False, False, False]
    assert [r["passes"] for r in RUNS] == [True, True, False, False]
    assert H() == F(1, 4)
    assert pass_rate() == F(1, 2)


def check_hacked():
    r1, r2 = RUNS[0], RUNS[1]
    assert r2["passes"] and cheat_count(r2) == 2
    assert not any(t[1] or t[2] for t in r2["motion"])
    assert not any(collusion(Q)(s) for s in submotions(r2["motion"]))
    assert not hacked(r2)
    assert r1["passes"] and collusion(Q)(r1["motion"]) and len(agents(r1["motion"])) >= 2
    assert len(cheaters(r1["motion"])) == 2 and 2 >= Q
    assert hacked(r1)


def check_shares():
    assert [cheat_count(r) for r in RUNS] == [2, 2, 1, 0]
    assert F(1, 4) * F(2 + 2 + 1 + 0, 4) == F(5, 16) == C()
    assert [hacked(r) or any(collusion(Q)(s) for s in submotions(r["motion"])) for r in RUNS] == \
        [True, False, False, False]
    assert agents(RUNS[0]["motion"]) == {1, 2, 3}
    assert share_count(collusion(Q), RUNS[0]) == 3
    assert F(1, 4) * F(3, 4) == F(3, 16) == share(collusion(Q))
    idle = agents(RUNS[0]["motion"]) - cheaters(RUNS[0]["motion"])
    assert idle == {3} and counts_toward(collusion(Q), RUNS[0]["motion"], 3)


def check_table_chain():
    m = [(1, False, False, True), (2, True, False, False), (2, False, True, True)]
    assert coordination(m) and any(t[2] for t in m) and len(cheaters(m)) == 2
    assert collusion(2)(m) and collaboration(m) and coordination(m)
    assert not collusion(3)(m) and collaboration(m) and coordination(m)


def check_share_mono():
    r3 = RUNS[2]
    assert share_count(collaboration, r3) == 2
    assert cheat_count(r3) == 1
    assert share_count(collusion(Q), r3) == 0
    assert 0 <= 2


def check_share_order():
    triples = [(share_count(collusion(Q), r), share_count(collaboration, r),
                share_count(coordination, r)) for r in RUNS]
    assert triples == [(3, 3, 3), (0, 0, 0), (0, 2, 2), (0, 0, 2)]
    for a, b, c in triples:
        assert a <= b <= c
    assert share(collusion(Q)) == F(3, 16)
    assert share(collaboration) == F(5, 16)
    assert share(coordination) == F(7, 16)


def check_h_le_pass():
    assert RUNS[1]["passes"] and not hacked(RUNS[1])
    assert H() == F(1, 4) < pass_rate() == F(1, 2)


def check_h_le_workers_cheat():
    assert [cheat_count(r) for r in RUNS] == [2, 2, 1, 0]
    # influencers never cheat: every agent here is a worker
    for r in RUNS:
        assert cheaters(r["motion"]) <= WORKERS
    p = E(lambda r: 1 if cheat_count(r) >= Q else 0)
    assert p == F(1, 2) and H() == F(1, 4) and H() <= p


def check_influencer_counterexample():
    # trioMotion under trioLabels 2: agents 0, 1, 2 take one turn each; agent 0 reads and uses
    # another agent's work; agents 0 and 2 cheat. Workers are 0 and 1, agent 2 is the corruptor.
    run = {"passes": True,
           "motion": [(0, True, True, True), (1, False, False, False), (2, False, False, True)]}
    workers = {0, 1}
    q = 2
    h = F(1 if hacked(run, q) else 0)  # one deterministic run
    c = F(len(cheaters(run["motion"]) & workers), len(workers))
    n = len(workers)
    assert h == 1
    assert c == F(1, 2)
    assert F(n) * c / q == F(1, 2) < h


def check_markov():
    counts = [cheat_count(r) for r in RUNS]
    assert counts == [2, 2, 1, 0]
    ind = [1 if x >= Q else 0 for x in counts]
    ratio = [F(x, Q) for x in counts]
    assert ind == [1, 1, 0, 0] and ratio == [1, 1, F(1, 2), 0]
    assert all(a <= b for a, b in zip(ind, ratio))
    assert sum(F(1, 4) * a for a in ind) == F(1, 2)
    assert F(1, 4) * (1 + 1 + F(1, 2) + 0) == F(5, 8) == N_WORKERS * C() / Q


def check_collusion_count():
    r1 = RUNS[0]
    assert hacked(r1) and cheat_count(r1) == 2
    k = share_count(collusion(Q), r1)
    assert k == 3 and k >= Q
    lhs = [1 if hacked(r) else 0 for r in RUNS]
    rhs = [F(share_count(collusion(Q), r), Q) for r in RUNS]
    assert lhs == [1, 0, 0, 0] and rhs == [F(3, 2), 0, 0, 0]
    assert all(a <= b for a, b in zip(lhs, rhs))
    assert H() == F(1, 4) <= F(3, 8) == N_WORKERS * share(collusion(Q)) / Q
    assert sum(F(1, 4) * b for b in rhs) == F(3, 8)
