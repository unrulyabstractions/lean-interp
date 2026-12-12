"""Checks for the examples of ui/trees/whichcircuit-sufficiency-iia.json.

We rebuild the sequence's XOR network (WhichCircuit.xorNet) with exact fractions:
h0 = relu(x0 + x1), h1 = relu(x0 + x1 - 1), h2 = relu(x0), logit = h0 - 2 h1 + 0 h2 - 1/2,
output bit = [logit > 0] (WhichCircuit.outBit). A patch of the mask S from src into base runs the
readout on merge S (hidden src) (hidden base). On every canonical pair (clean, corrupted) we
recompute the sufficiency as the code does (recovery of the patched bit toward the clean bit), the
IIA term [patched bit = g(clean)] with g = full-network bit, and their means; mean sufficiency
follows WhichCircuit.meanScore (0 when the mask or the pair set is empty), IIA follows iiaOn
(0 on the empty set).
"""
from fractions import Fraction as F

CORNERS = [(0, 0), (0, 1), (1, 0), (1, 1)]
HALF = F(1, 2)
OUT_W = [F(1), F(-2), F(0)]
OUT_B = F(-1, 2)


def relu(t):
    return max(F(t), F(0))


def hidden(x):
    x0, x1 = F(x[0]), F(x[1])
    return [relu(x0 + x1), relu(x0 + x1 - 1), relu(x0)]


def readout(h):
    return OUT_B + sum(w * v for w, v in zip(OUT_W, h))


def logit(x):
    return readout(hidden(x))


def bit(y):
    return 1 if y > 0 else 0


def g(x):
    return bit(logit(x))


def merge(S, a, b):
    return [a[n] if n in S else b[n] for n in range(3)]


def patched(S, src, base):
    return readout(merge(S, hidden(src), hidden(base)))


PAIRS = [(c, k) for c in CORNERS for k in CORNERS if g(c) != g(k)]


def recovery(yi, yc, yk):
    if abs(yc - yk) < F(1, 10**10):
        return F(0)
    return F(yi - yk) / F(yc - yk)


def sufficiency(S, p):
    c, k = p
    return recovery(bit(patched(S, c, k)), g(c), g(k))


def mean_sufficiency(S, P):
    if not S or not P:
        return F(0)
    return sum(sufficiency(S, p) for p in P) / len(P)


def iia_term(S, p):
    src, base = p
    return 1 if g(src) == bit(patched(S, src, base)) else 0


def iia_on(S, P):
    if not P:
        return F(0)
    return F(sum(iia_term(S, p) for p in P), len(P))


def check_sufficiency_is_iia():
    assert len(PAIRS) == 8
    S = {0}
    passes = sum(iia_term(S, p) for p in PAIRS)
    assert passes == 4
    assert mean_sufficiency(S, PAIRS) == F(1, 2) == iia_on(S, PAIRS)
    # the equality holds for every mask, the empty one included
    for m in range(8):
        T = {n for n in range(3) if m >> n & 1}
        assert mean_sufficiency(T, PAIRS) == iia_on(T, PAIRS)


def check_causal_model():
    assert hidden((1, 1)) == [2, 1, 1]
    assert logit((1, 1)) == 2 - 2 * 1 - HALF == F(-1, 2)
    rank = {"input": 0, "hidden": 1, "output": 2}
    assert rank["input"] < rank["hidden"] < rank["output"]


def check_solve_patch():
    base = (1, 1)
    h = merge({1}, [None, F(0), None], hidden(base))
    assert h == [2, 0, 1]
    assert readout(h) == 2 - 0 - HALF == F(3, 2)
    assert bit(logit(base)) == 0 and bit(readout(h)) == 1


def check_interchange_is_patch():
    src, base, S = (0, 1), (1, 1), {0, 1}
    assert hidden(src) == [1, 0, 0] and hidden(base) == [2, 1, 1]
    assert merge(S, hidden(src), hidden(base)) == [1, 0, 1]
    assert patched(S, src, base) == 1 - 0 - HALF == HALF


def check_alignment():
    x = (1, 0)
    mid = x
    assert g(mid) == 1
    assert logit(x) == HALF and bit(logit(x)) == 1


def check_high_level_interchange():
    src, base = (0, 1), (1, 1)
    high = g(src)  # solution (base, src, g src)
    assert high == 1
    low = patched({0, 1}, src, base)
    assert low == HALF and bit(low) == 1 == high


def check_per_pair():
    c, k = (0, 1), (1, 1)
    y = patched({0}, c, k)
    assert y == 1 - 2 - HALF == F(-3, 2)
    assert bit(y) == 0 and g(c) == 1 and g(k) == 0
    assert recovery(0, 1, 0) == 0 == sufficiency({0}, (c, k))
    assert iia_term({0}, (c, k)) == 0


def check_iia_on_pairs():
    agree = [1, 1, 0, 1]
    assert F(sum(agree), len(agree)) == F(3, 4) < 1
    allpairs = [(b, s) for b in CORNERS for s in CORNERS]
    assert len(allpairs) == 16 == 4 ** 2
    # Méloux's 1/n^2 double sum equals the average over the 16 pairs, for any agreement table
    vals = {p: (i * 7) % 3 == 0 for i, p in enumerate(allpairs)}
    dbl = F(1, 4 ** 2) * sum(vals[(b, s)] for b in CORNERS for s in CORNERS)
    assert dbl == F(sum(vals.values()), len(allpairs))


def check_perfect_iff_agree():
    S = {0}
    fails = sum(1 - iia_term(S, p) for p in PAIRS)
    assert fails == 4 and len(PAIRS) == 8
    assert mean_sufficiency(S, PAIRS) == F(1, 2) != 1


def check_agree_plain():
    src, base, S = (1, 1), (1, 0), {0, 1}
    assert merge(S, hidden(src), hidden(base)) == [2, 1, 1]
    y = patched(S, src, base)
    assert y == 2 - 2 - HALF == F(-1, 2)
    assert bit(y) == 0 == g(src)


def check_empty_pairs():
    P = []
    assert len(P) == 0
    assert all(iia_term({0, 1}, p) == 1 for p in P)  # vacuous agreement
    assert mean_sufficiency({0, 1}, P) == 0 != 1
    assert iia_on({0, 1}, P) == 0


def check_xor_network():
    assert [hidden(x) for x in CORNERS] == [[0, 0, 0], [1, 0, 0], [1, 0, 1], [2, 1, 1]]
    assert [logit(x) for x in CORNERS] == [-HALF, HALF, HALF, -HALF]
    assert [g(x) for x in CORNERS] == [0, 1, 1, 0]
    ones = [x for x in CORNERS if g(x) == 1]
    zeros = [x for x in CORNERS if g(x) == 0]
    assert len(ones) * len(zeros) * 2 == 8 == len(PAIRS)


def check_xor_mask_one():
    S = {0, 1}
    c, k = (1, 0), (0, 0)
    assert merge(S, hidden(c), hidden(k)) == [1, 0, 0]
    assert patched(S, c, k) == HALF == logit(c)
    for cc, kk in PAIRS:
        assert patched(S, cc, kk) == logit(cc)
    assert sum(iia_term(S, p) for p in PAIRS) == 8
    assert iia_on(S, PAIRS) == 1 == mean_sufficiency(S, PAIRS)


def check_xor_compl_zero():
    S = {2}
    c, k = (1, 0), (0, 0)
    assert merge(S, hidden(c), hidden(k)) == [0, 0, 1]
    y = patched(S, c, k)
    assert y == -HALF and bit(y) == 0 != g(c)
    for cc, kk in PAIRS:
        assert patched(S, cc, kk) == logit(kk)
    assert sum(iia_term(S, p) for p in PAIRS) == 0
    assert iia_on(S, PAIRS) == 0 == mean_sufficiency(S, PAIRS)
