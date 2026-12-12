"""Checks for the examples of ui/trees/boolean-parity-gates.json.

We re-implement the one-hidden-layer networks of LeanInterp/BooleanCircuits (OneLayerNet and
CubeNet) with the library's conventions: a node mask keeps the output bias, the output bit is 1
exactly when the logit is > 0 (a zero logit reads as 0), and two-bit inputs come in the order
00, 01, 10, 11 (x0 first). Every number in the examples is recomputed with exact fractions:
the gate table (least widths 0 / 1 / 2 from gateWidth and from widthBound), the threshold, XOR and
width-zero witnesses, every mask of floorNet on three bits, floorNet on all inputs for n = 3, 4
and 5, edgeNet and its cut on all eight inputs, and reluShortNet for n = 4 and 5.
"""
import math
from fractions import Fraction as F
from itertools import product

HALF = F(1, 2)
INPUTS2 = [(0, 0), (0, 1), (1, 0), (1, 1)]


def relu(z):
    return max(F(z), F(0))


def step(z):
    return F(1) if z > 0 else F(0)


def floor_act(z):
    return F(math.floor(F(z)))


def bit(z):
    return 1 if z > 0 else 0


class CubeNet:
    """inWeight[i][j], inBias[i], outWeight[i], outBias."""

    def __init__(self, W, b, u, c):
        self.W, self.b, self.u, self.c = W, [F(v) for v in b], [F(v) for v in u], F(c)

    def preact(self, i, x):
        return self.b[i] + sum(F(self.W[i][j]) * x[j] for j in range(len(x)))

    def logit(self, act, M, x):
        return self.c + sum(self.u[i] * act(self.preact(i, x)) for i in M)

    def width(self):
        return len(self.b)

    def subnet(self, M):
        M = sorted(M)
        return CubeNet([self.W[i] for i in M], [self.b[i] for i in M], [self.u[i] for i in M], self.c)


def parity(x):
    return sum(x) % 2


def cube(n):
    return list(product([0, 1], repeat=n))


def masks(w):
    return [frozenset(i for i in range(w) if (m >> i) & 1) for m in range(2 ** w)]


def perfect(net, act, M, gate, inputs):
    return all(bit(net.logit(act, M, x)) == gate(x) for x in inputs)


def floor_net(n):
    return CubeNet([[HALF] * n, [HALF] * n], [HALF, F(1, 4)], [1, -1], -HALF)


def floor_logit_t(t):
    return floor_act(HALF + HALF * t) - floor_act(F(1, 4) + HALF * t) - HALF


# Gates.lean: gateWidth, and MinimalWidth.lean: widthBound.
def gate_width(t00, t01, t10, t11):
    t = (t00, t01, t10, t11)
    if t in [(0, 0, 0, 0), (1, 1, 1, 1)]:
        return 0
    if t in [(0, 1, 1, 0), (1, 0, 0, 1)]:
        return 2
    return 1


def width_bound(t):
    if len(set(t)) == 1:
        return 0
    if t in [(0, 1, 1, 0), (1, 0, 0, 1)]:
        return 2
    return 1


def check_least_width_identifiable():
    n = 3
    net = floor_net(n)
    xs = cube(n)
    assert 2 ** 2 == 4 == len(masks(2))
    assert all(net.logit(floor_act, frozenset(), x) == -HALF for x in xs)
    x2 = (1, 1, 0)
    assert sum(x2) == 2 and net.logit(floor_act, {0}, x2) == HALF and parity(x2) == 0
    x1 = (1, 0, 0)
    assert sum(x1) == 1 and net.logit(floor_act, {1}, x1) == -HALF and parity(x1) == 1
    perf = [M for M in masks(2) if perfect(net, floor_act, M, parity, xs)]
    assert perf == [frozenset({0, 1})]


def check_gate_table():
    assert gate_width(0, 0, 0, 0) == 0 and gate_width(0, 0, 0, 1) == 1 and gate_width(0, 1, 1, 0) == 2
    # AND and XOR truth tables on 00, 01, 10, 11.
    assert [a & b for a, b in INPUTS2] == [0, 0, 0, 1]
    assert [a ^ b for a, b in INPUTS2] == [0, 1, 1, 0]
    tables = list(product([0, 1], repeat=4))
    assert len(tables) == 16
    ws = [gate_width(*t) for t in tables]
    assert ws.count(0) == 2 and ws.count(1) == 12 and ws.count(2) == 2
    assert all(gate_width(*t) == width_bound(t) for t in tables)  # widthBound_gateOf


def check_width_zero():
    def logits(c):
        return [F(c) for _ in INPUTS2]  # width 0: the logit is the output bias
    assert [bit(v) for v in logits(0)] == [0, 0, 0, 0]
    assert [bit(v) for v in logits(HALF)] == [1, 1, 1, 1]
    assert 2 ** 0 == 1 == len(masks(0))


def check_width_one():
    net = CubeNet([[1, 1]], [-1], [1], 0)  # thresholdNet 1 1 (-1)
    assert [net.preact(0, x) for x in INPUTS2] == [-1, 0, 0, 1]
    L = [net.logit(relu, {0}, x) for x in INPUTS2]
    assert L == [0, 0, 0, 1]
    assert [bit(v) for v in L] == [0, 0, 0, 1] == [a & b for a, b in INPUTS2]
    # Exactly the two XOR-like tables have no threshold representation with small weights.
    rng = [F(k, 2) for k in range(-6, 7)]
    thr = set()
    for a0, a1, b in product(rng, rng, rng):
        thr.add(tuple(bit(a0 * x0 + a1 * x1 + b) for x0, x1 in INPUTS2))
    assert len(thr) == 14 and (0, 1, 1, 0) not in thr and (1, 0, 0, 1) not in thr


def check_width_two():
    net = CubeNet([[1, 1], [1, 1]], [0, -1], [1, -2], -HALF)  # xorReluNet = diagNet 0 (-1) (-2) 1
    assert [x0 + x1 for x0, x1 in INPUTS2] == [0, 1, 1, 2]
    L = [net.logit(relu, {0, 1}, x) for x in INPUTS2]
    assert L == [-HALF, HALF, HALF, -HALF]
    assert [bit(v) for v in L] == [0, 1, 1, 0]
    assert net.logit(relu, {0}, (1, 1)) == relu(2) - HALF == F(3, 2)
    assert all(net.logit(relu, M, x) <= -HALF for M in [frozenset({1}), frozenset()] for x in INPUTS2)
    xor = lambda x: x[0] ^ x[1]
    assert [M for M in masks(2) if perfect(net, relu, M, xor, INPUTS2)] == [frozenset({0, 1})]


def check_least_width_proof():
    ms = masks(2)
    assert ms == [frozenset(), frozenset({0}), frozenset({1}), frozenset({0, 1})]
    assert [len(M) for M in ms] == [0, 1, 1, 2]
    assert [M for M in ms if len(M) >= 2] == [frozenset({0, 1})]


def check_perfect_subnet():
    net = floor_net(3)
    sub = net.subnet({0})
    assert sub.width() == 1
    for x in cube(3):
        t = sum(x)
        v = net.logit(floor_act, {0}, x)
        assert v == -HALF + floor_act(t * HALF + HALF)
        assert sub.logit(floor_act, {0}, x) == v
    by_t = {sum(x): net.logit(floor_act, {0}, x) for x in cube(3)}
    assert [by_t[t] for t in range(4)] == [-HALF, HALF, HALF, F(3, 2)]


EDGE_W = [[1, 1, 1], [-2, 1, 2], [2, -1, 1]]
EDGE_B = [F(-3, 2), F(-1, 4), F(-5, 4)]
EDGE_U = [-3, 3, 1]


def check_edge_not_forced():
    full = CubeNet(EDGE_W, EDGE_B, EDGE_U, -HALF)
    cutW = [row[:] for row in EDGE_W]
    cutW[2][1] = 0  # edgeNetCut: cut the edge from input 1 to neuron 2
    cut = CubeNet(cutW, EDGE_B, EDGE_U, -HALF)
    order = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0), (1, 1, 1)]
    L = [full.logit(step, range(3), x) for x in order]
    assert L == [-HALF, F(5, 2), F(5, 2), HALF, -HALF, F(-5, 2), F(-7, 2), HALF]
    assert perfect(full, step, range(3), parity, order)
    x = (1, 1, 0)
    assert step(full.preact(2, x)) == 0 and step(cut.preact(2, x)) == 1
    assert cut.logit(step, range(3), x) == F(-5, 2) <= 0
    assert perfect(cut, step, range(3), parity, order)
    # Node identifiable: of the 8 node masks only the full one is perfect.
    assert [M for M in masks(3) if perfect(full, step, M, parity, order)] == [frozenset({0, 1, 2})]


def check_parity_two_neurons():
    assert sum((1, 1, 0)) == 2 and parity((1, 1, 0)) == 0 == (1 ^ 1)
    assert sum((0, 1, 0)) == 1 and parity((0, 1, 0)) == 1 == (0 ^ 1)
    for n in range(2, 6):
        for y0, y1 in INPUTS2:
            pad = (y0, y1) + (0,) * (n - 2)
            assert parity(pad) == y0 ^ y1


def check_floor_net():
    L = [floor_logit_t(t) for t in range(5)]
    assert L == [-HALF, HALF, -HALF, HALF, -HALF]
    assert [bit(v) for v in L] == [0, 1, 0, 1, 0] == [t % 2 for t in range(5)]
    for n in [3, 4, 5]:
        net = floor_net(n)
        assert perfect(net, floor_act, range(2), parity, cube(n))
        for x in cube(n):
            assert net.logit(floor_act, range(2), x) == floor_logit_t(sum(x))


def check_floor_difference():
    def diff(t):
        return floor_act(F(t, 2) + HALF) - floor_act(F(t, 2) + F(1, 4))
    assert floor_act(2) - floor_act(F(7, 4)) == 2 - 1 == 1 == diff(3)
    assert floor_act(F(5, 2)) - floor_act(F(9, 4)) == 2 - 2 == 0 == diff(4)
    assert floor_act(3) - floor_act(F(11, 4)) == 3 - 2 == 1 == diff(5)
    assert all(diff(t) == t % 2 for t in range(50))


def check_floor_three_bits():
    net = floor_net(3)
    groups = [[(0, 0, 0)], [(0, 0, 1), (0, 1, 0), (1, 0, 0)], [(0, 1, 1), (1, 0, 1), (1, 1, 0)], [(1, 1, 1)]]
    want = [-HALF, HALF, -HALF, HALF]
    for t, (g, v) in enumerate(zip(groups, want)):
        for x in g:
            assert sum(x) == t and net.logit(floor_act, range(2), x) == v
            assert bit(v) == parity(x)
    assert sum(len(g) for g in groups) == 8 == len(cube(3))
    assert [M for M in masks(2) if perfect(net, floor_act, M, parity, cube(3))] == [frozenset({0, 1})]


def short_delta(k):
    return {0: F(1), 1: F(-2), 2: F(3, 2), 3: F(-1)}.get(k, F((-1) ** k))


def relu_short_net(m):
    n, w = m + 4, m + 3
    W = [[-1 if k == 2 else 1] * n for k in range(w)]
    b = [3 if k == 2 else -(k + 1) for k in range(w)]
    u = [-1 if k == 2 else short_delta(k + 1) for k in range(w)]
    return CubeNet(W, b, u, F(11, 4))


def check_relu_shortcut():
    net = relu_short_net(0)
    assert net.width() == 3
    assert net.u == [-2, F(3, 2), -1] and net.b == [-1, -2, 3] and net.c == F(11, 4)
    by_t = {}
    for x in cube(4):
        v = net.logit(relu, range(3), x)
        t = sum(x)
        assert v == -2 * relu(t - 1) + F(3, 2) * relu(t - 2) - relu(3 - t) + F(11, 4)
        assert v == F(-1, 4) + sum(short_delta(k) * relu(t - k) for k in range(4))
        by_t[t] = v
    assert [by_t[t] for t in range(5)] == [F(-1, 4), F(3, 4), F(-1, 4), F(1, 4), F(-1, 4)]
    assert perfect(net, relu, range(3), parity, cube(4))
    assert perfect(relu_short_net(1), relu, range(4), parity, cube(5))
