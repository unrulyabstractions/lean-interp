"""Checks for the examples of ui/trees/identifiability-circuit.json.

We rebuild xorNet (LeanInterp/Identifiability/XorNetwork.lean) exactly, with the same weights,
biases, activations and kept-edge semantics as MLP.layer, and recompute every number in the
examples.
"""
from fractions import Fraction as F

BITS = [(0, 0), (0, 1), (1, 0), (1, 1)]
HALF = F(1, 2)
DEPTH = 3


def width(l):
    return 1 if l == 3 else 2


def weight(l, i, j):
    if l == 0 and i in (0, 1):
        return F(1)
    return F({(1, 0, 0): 1, (1, 0, 1): -1, (1, 1, 1): 1, (2, 0, 0): 1, (2, 0, 1): -2}.get((l, i, j), 0))


def bias(l, i):
    return F(-1) if (l == 0 and i == 1) else F(0)


def relu(z):
    return max(z, F(0))


def act(l, z):
    return z if l == 2 else relu(z)


def graph_edges():
    """MLP.graph: v.1 = u.1 + 1, v.1 <= depth, u.2 < width u.1, v.2 < width v.1."""
    return {((l, j), (l + 1, i)) for l in range(DEPTH) for j in range(width(l)) for i in range(width(l + 1))}


def run(keep, x):
    """MLP.layer with no forced values: dropped edges contribute 0, biases stay."""
    h = {(0, i): F(x[i]) for i in range(width(0))}
    for l in range(DEPTH):
        for i in range(width(l + 1)):
            s = bias(l, i) + sum(weight(l, i, j) * h[(l, j)] for j in range(width(l)) if ((l, j), (l + 1, i)) in keep)
            h[(l + 1, i)] = act(l, s)
    return h


def predict(z):
    return 1 if z > HALF else 0


FULL = graph_edges()
CUT = FULL - {((1, 1), (2, 0))}


def logits(keep):
    return [run(keep, x)[(3, 0)] for x in BITS]


def check_circuit_not_identifiable():
    assert len(FULL) == 10 and len(CUT) == 9
    xor = [a ^ b for a, b in BITS]
    assert xor == [0, 1, 1, 0]
    assert [predict(z) for z in logits(FULL)] == [0, 1, 1, 0]
    assert [predict(z) for z in logits(CUT)] == [0, 1, 1, 0]


def check_identifiability():
    E = [1, 2, 3, 4]
    mult3 = [e for e in E if e % 3 == 0]
    odd = [e for e in E if e % 2 == 1]
    assert mult3 == [3]  # at most one: identifiable
    assert odd == [1, 3] and 1 != 3  # two different: not identifiable


def check_perfect_circuit():
    assert predict(F(-1)) == 0 and predict(F(0)) == 0 and predict(F(1)) == 1
    assert predict(HALF) == 0  # strict threshold


def check_circuit_subgraph():
    assert 2 * 2 + 2 * 2 + 2 * 1 == 10 == len(FULL)
    path = [((0, 0), (1, 0)), ((1, 0), (2, 0)), ((2, 0), (3, 0))]
    assert len(path) == 3
    assert all(e in FULL and e in CUT for e in path)
    # inputs are layer 0, outputs are layer 3
    assert path[0][0][0] == 0 and path[-1][1][0] == DEPTH


def check_run_circuit():
    h_full = run(FULL, (1, 1))
    h_cut = run(CUT, (1, 1))
    assert h_full[(1, 0)] == 2 and h_full[(1, 1)] == 1
    assert relu(F(2) - F(1)) == 1 == h_full[(2, 0)]
    assert relu(F(2)) == 2 == h_cut[(2, 0)]


def check_circuit_error():
    def err(agree, n):
        return 1 - F(1, n) * agree

    assert err(3, 4) == F(1, 4)
    assert all(err(k, 4) != 0 for k in range(4)) and err(4, 4) == 0


def check_xor_net():
    hs = [run(FULL, x) for x in BITS]
    assert [h[(1, 0)] for h in hs] == [0, 1, 1, 2]  # g
    assert [h[(1, 1)] for h in hs] == [0, 0, 0, 1]  # k
    assert [h[(2, 0)] for h in hs] == [0, 1, 1, 1]  # g'
    assert [h[(2, 1)] for h in hs] == [0, 0, 0, 1]  # k'
    assert [h[(3, 0)] for h in hs] == [0, 1, 1, -1]  # y
    assert [predict(h[(3, 0)]) for h in hs] == [0, 1, 1, 0]
    # the formulas in the notation
    for (a, b), h in zip(BITS, hs):
        g, k = relu(F(a + b)), relu(F(a + b - 1))
        assert h[(2, 0)] == relu(g - k) and h[(2, 1)] == relu(k) and h[(3, 0)] == relu(g - k) - 2 * relu(k)


def check_two_circuits():
    assert len(FULL - CUT) == 1 and len(FULL) == 10
    xor = [a ^ b for a, b in BITS]
    assert [predict(z) for z in logits(FULL)] == xor
    assert [predict(z) for z in logits(CUT)] == xor
    assert len(BITS) == 4


def check_full_circuit():
    assert logits(FULL) == [0, 1, 1, -1]
    assert [predict(z) for z in logits(FULL)] == [0, 1, 1, 0]


def check_cut_circuit():
    assert logits(CUT) == [0, 1, 1, 0]
    assert F(2) - 2 * F(1) == 0 < HALF
    assert [predict(z) for z in logits(CUT)] == [0, 1, 1, 0]
    # only (1,1) changes, from -1 to 0
    changed = [(x, a, b) for x, a, b in zip(BITS, logits(FULL), logits(CUT)) if a != b]
    assert changed == [((1, 1), -1, 0)]
    # the cut logit is relu(g) - 2 relu(k)
    for (a, b), z in zip(BITS, logits(CUT)):
        assert z == relu(relu(F(a + b))) - 2 * relu(relu(F(a + b - 1)))


def check_circuits_differ():
    assert ((1, 1), (2, 0)) in FULL and ((1, 1), (2, 0)) not in CUT
    assert len(FULL) == 10 and len(CUT) == 10 - 1 == 9
    nodes = {(l, i) for l in range(DEPTH + 1) for i in range(width(l))}
    assert len(nodes) == 2 + 2 + 2 + 1 == 7
