"""Checks for the examples of ui/trees/identifiability-xor.json.

Every number in the examples is recomputed with exact fractions. A read-out r is monotone on
bits when x <= y implies r(x) <= r(y); the checks show where the XOR demands break that.
"""
from fractions import Fraction as F

BITS = [(0, 0), (0, 1), (1, 0), (1, 1)]
HALF = F(1, 2)
XOR = [a ^ b for a, b in BITS]


def z(w1, w2, c, a, b):
    return F(w1) * a + F(w2) * b + F(c)


def zs(w1, w2, c):
    return [z(w1, w2, c, a, b) for a, b in BITS]


def relu(x):
    return max(F(x), F(0))


def predict(x):
    return 1 if x > HALF else 0


def demands_violate_monotone(w1, w2, c):
    """True if some pair of pre-activations has x <= y but XOR wants r(x) = 1 > r(y) = 0."""
    pts = list(zip(zs(w1, w2, c), XOR))
    return any(x <= y and rx == 1 and ry == 0 for x, rx in pts for y, ry in pts)


def check_xor_needs_hidden_layer():
    assert zs(1, 1, 0) == [0, 1, 1, 2]
    assert XOR == [0, 1, 1, 0]
    pts = dict(zip(zs(1, 1, 0), XOR))
    assert pts[F(1)] == 1 and pts[F(2)] == 0
    assert demands_violate_monotone(1, 1, 0)


def check_xor_constraints():
    w1, w2, c = 2, 3, -1
    assert z(w1, w2, c, 0, 0) == -1 == c
    assert z(w1, w2, c, 0, 1) == 2 == w2 + c
    assert z(w1, w2, c, 1, 0) == 1 == w1 + c
    assert z(w1, w2, c, 1, 1) == 4 == w1 + w2 + c
    want = dict(zip(zs(w1, w2, c), XOR))
    assert want[F(1)] == 1 and want[F(4)] == 0


def check_smaller_weight():
    w1, w2, c = 2, 3, -1
    w, wp = min(w1, w2), max(w1, w2)
    assert (w, wp) == (2, 3) and w > 0
    assert w + c == 1 and w + wp + c == 4 and w + c <= w + wp + c


def check_order_weights():
    w1, w2 = 3, -2
    assert not (w1 <= w2)  # otherwise branch: (w2, w1), input (0, 1)
    w, wp = w2, w1
    assert (w, wp) == (-2, 3)
    c = F(0)  # any bias: the pre-activation of (0,1) is w2 + c
    assert z(w1, w2, c, 0, 1) == w + c


def check_case_nonpositive():
    w1, w2, c = -1, 1, 1
    w = min(w1, w2)
    assert w == -1 and w <= 0 and w1 <= w2
    assert z(w1, w2, c, 1, 0) == 0 <= 1 == z(w1, w2, c, 0, 0)
    want = dict(zip(zs(w1, w2, c), XOR))
    # z(0,0) = z(1,1) = 1, both read as 0 by XOR
    assert want[F(0)] == 1 and want[F(1)] == 0
    assert demands_violate_monotone(w1, w2, c)


def check_case_positive():
    w1, w2, c = 1, 2, -1
    w = min(w1, w2)
    assert w == 1 and w > 0 and w1 <= w2
    assert z(w1, w2, c, 1, 0) == 0 <= 2 == z(w1, w2, c, 1, 1)
    want = {}
    for x, r in zip(zs(w1, w2, c), XOR):
        want.setdefault(x, set()).add(r)
    assert want[F(0)] == {1} and want[F(2)] == {0}
    assert demands_violate_monotone(w1, w2, c)


def check_depth_one_mlp():
    outs = [relu(x) for x in zs(1, 1, F(-1, 2))]
    assert outs == [0, HALF, HALF, F(3, 2)]
    assert [predict(o) for o in outs] == [0, 0, 0, 1] == [a & b for a, b in BITS]


def check_output_affine():
    assert F(1, 2) + 2 * 1 + (-1) * 1 == F(3, 2)
    assert z(2, -1, HALF, 1, 1) == F(3, 2)


def check_monotone_predict():
    def sigma(x):
        return 1 - F(x) ** 2

    pre = [F(a + b - 1) for a, b in BITS]
    assert pre == [-1, 0, 0, 1]
    outs = [sigma(x) for x in pre]
    assert outs == [0, 1, 1, 0]
    assert [predict(o) for o in outs] == [0, 1, 1, 0] == XOR
    # sigma is not monotone: -1 <= 0 but sigma rises, 0 <= 1 but sigma falls
    assert sigma(0) > sigma(1)


def check_or_net():
    outs = [relu(a + b) for a, b in BITS]
    assert outs == [0, 1, 1, 2]
    assert [predict(o) for o in outs] == [0, 1, 1, 1] == [a | b for a, b in BITS]
