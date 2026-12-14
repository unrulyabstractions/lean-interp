"""Checks for the examples of ui/trees/boolean-toy-identifiability.json.

We re-implement the integer networks of LeanInterp/BooleanCircuits/IntNet.lean and the
witnesses of ToyWitnesses.lean with the library's conventions: inputs in the order
(0,0), (0,1), (1,0), (1,1); a node mask keeps every bias and a removed first-layer neuron
contributes 0; the output bit is 1 exactly when the logit is > 0 (a zero logit reads as 0).
Every logit quoted in the tree is recomputed on all four inputs. We also recompute the pattern
numbering of ToyStudy.lean, the counts 9 / 39 / 27 / 33, and the witness claims of
ToyRealizable.lean (every relabeled witness has exactly its pattern as unique perfect pattern).
"""
from fractions import Fraction as F

INPUTS = [(0, 0), (0, 1), (1, 0), (1, 1)]
XOR = [a ^ b for a, b in INPUTS]
FULL = frozenset({0, 1, 2})


def relu(z):
    return max(z, 0)


def step(z):
    return 1 if z > 0 else 0


class Net:
    """IntTwoLayerNet: inWeight[i][j], inBias[i], midWeight[k][i], midBias[k], outWeight[k], outBias."""

    def __init__(self, W, b, V, d, u, c):
        self.W, self.b, self.V, self.d, self.u, self.c = W, b, V, d, u, c

    def preact(self, i, x):
        return self.b[i] + sum(self.W[i][j] * x[j] for j in range(2))

    def first(self, act, M1, x):
        """firstLayerOutput: act(preact) for kept neurons, 0 for removed ones."""
        return [act(self.preact(i, x)) if i in M1 else 0 for i in range(3)]

    def hidden2(self, act, M1, k, x):
        return act(self.d[k] + sum(self.V[k][i] * act(self.preact(i, x)) for i in M1))

    def logit(self, act, M1, M2, x):
        return self.c + sum(self.u[k] * self.hidden2(act, M1, k, x) for k in M2)

    def logits(self, act, M1, M2):
        return [self.logit(act, frozenset(M1), frozenset(M2), x) for x in INPUTS]

    def perfect(self, act, M1, M2, g=XOR):
        return all((v > 0) == bool(t) for v, t in zip(self.logits(act, M1, M2), g))

    def relabel(self, r1, r2):
        return Net([self.W[r1[i]] for i in range(3)], [self.b[r1[i]] for i in range(3)],
                   [[self.V[r2[j]][r1[i]] for i in range(3)] for j in range(3)],
                   [self.d[r2[j]] for j in range(3)], [self.u[r2[j]] for j in range(3)], self.c)


# ToyWitnesses.lean, copied weight by weight.
toyRelu12 = Net([[1, 1], [1, 0], [-1, 1]], [0, 0, 1], [[-1, 0, 0], [1, 1, -1], [0, 0, -1]], [1, -1, 1], [-1, -1, 1], 1)
toyRelu13 = Net([[-1, 1], [1, 1], [0, 1]], [1, 0, 0], [[-1, 0, 0], [-1, 0, 0], [1, -1, 1]], [1, 1, 0], [1, 1, 1], -1)
toyRelu21 = Net([[1, 1], [-1, -1], [1, -1]], [-1, 1, 1], [[1, 1, 1], [0, -1, 0], [-1, 0, 0]], [0, 1, 1], [-1, 1, 1], 1)
toyRelu22 = Net([[1, 1], [-1, -1], [0, 0]], [0, 1, 1], [[1, 1, 0], [0, -1, 1], [0, 0, 0]], [-1, 1, 1], [-1, 1, -1], 0)
toyRelu23 = Net([[0, 1], [1, 0], [0, 0]], [0, 0, 0], [[0, 0, 0], [1, -1, 1], [-1, 1, 0]], [1, 0, 0], [-1, 1, 1], 1)
toyRelu31 = Net([[-1, 1], [1, 1], [-1, 0]], [0, -1, 1], [[-1, 1, 1], [0, 0, 1], [0, 0, 1]], [0, 0, 0], [-1, -1, 1], 1)
toyRelu32 = Net([[1, -1], [-1, 1], [0, 0]], [0, 0, 1], [[1, 0, 1], [0, -1, 0], [0, 0, 1]], [0, 1, 0], [1, -1, 0], 0)
toyStep21 = Net([[1, 1], [1, 1], [-1, -1]], [0, -1, 1], [[1, -1, 1], [0, 0, -1], [1, 0, 1]], [0, 1, 0], [1, 1, -1], 0)
toyStep22 = Net([[1, 1], [1, 1], [0, 1]], [-1, 0, 0], [[0, 1, -1], [-1, 1, 0], [1, 0, 1]], [0, 0, 0], [1, 1, 1], -1)
toyStep23 = Net([[1, 0], [0, -1], [0, 0]], [0, 1, 0], [[-1, 1, 0], [0, 1, 0], [1, -1, 0]], [0, 1, 0], [-1, 1, -1], 0)
toyStep31 = Net([[1, 1], [1, -1], [1, 0]], [0, 0, 0], [[1, 1, -1], [0, 0, 0], [0, 1, 0]], [0, 1, 1], [1, -1, 1], 0)
toyStep32 = Net([[0, 1], [-1, 1], [1, 0]], [0, 0, 0], [[-1, 1, 1], [0, 1, 0], [0, 0, 0]], [0, 0, 0], [1, 1, 0], 0)

RELU_BASE = {(1, 2): toyRelu12, (1, 3): toyRelu13, (2, 1): toyRelu21, (2, 2): toyRelu22,
             (2, 3): toyRelu23, (3, 1): toyRelu31, (3, 2): toyRelu32}
STEP_BASE = {(2, 1): toyStep21, (2, 2): toyStep22, (2, 3): toyStep23, (3, 1): toyStep31,
             (3, 2): toyStep32}
LAYER_RELABEL = {2: [1, 0, 2], 4: [2, 1, 0], 5: [0, 2, 1], 6: [2, 0, 1]}


# ToyStudy.lean: the pattern numbering.
def layer_masks(k):
    return (k // 7 + 1, k % 7 + 1)


def bits_of(m):
    return frozenset(i for i in range(3) if (m >> i) & 1)


def node_mask(k):
    m1, m2 = layer_masks(k)
    return (bits_of(m1), bits_of(m2))


def shape(k):
    M1, M2 = node_mask(k)
    return (len(M1), len(M2))


def all_masks():
    subs = [bits_of(m) for m in range(8)]
    return [(A, B) for A in subs for B in subs]


def perfect_masks(net, act):
    return [M for M in all_masks() if net.perfect(act, *M)]


def witness(base, k):
    m1, m2 = layer_masks(k)
    r1 = LAYER_RELABEL.get(m1, [0, 1, 2])
    r2 = LAYER_RELABEL.get(m2, [0, 1, 2])
    return base[shape(k)].relabel(r1, r2)


def unique_b(net, act, k):
    """IntTwoLayerNet.uniqueB: the full mask is perfect and among the 48 patterns exactly k is."""
    return net.perfect(act, FULL, FULL) and all(
        net.perfect(act, *node_mask(kk)) == (kk == k) for kk in range(48))


def check_toy_identifiability():
    assert toyRelu22.logits(relu, FULL, FULL) == [0, 1, 1, 0]
    assert node_mask(16) == ({0, 1}, {0, 1})
    assert toyRelu22.logits(relu, {0, 1}, {0, 1}) == [0, 1, 1, 0]
    # Exactly two of the 49 candidates are perfect: the full mask and pattern 16.
    cands = [(FULL, FULL)] + [node_mask(k) for k in range(48)]
    assert len(set(cands)) == 49
    perf = [M for M in cands if toyRelu22.perfect(relu, *M)]
    assert perf == [(FULL, FULL), node_mask(16)]
    # The same two among all 64 masks (empty layers are never perfect).
    assert sorted(perfect_masks(toyRelu22, relu), key=str) == sorted(perf, key=str)


def check_orthant_two_layers():
    L = toyRelu22.logits(relu, FULL, FULL)
    assert L == [0, 1, 1, 0]
    assert L[0] <= 0 and L[1] > 0 and L[2] > 0 and L[3] <= 0
    assert toyRelu22.perfect(relu, FULL, FULL)


def check_strict_threshold():
    x = (1, 1)
    assert toyRelu22.first(relu, FULL, x) == [2, 0, 1]
    q = [toyRelu22.hidden2(relu, FULL, k, x) for k in range(3)]
    assert q == [1, 2, 1]
    assert toyRelu22.logit(relu, FULL, FULL, x) == -1 + 2 - 1 == 0
    bit = 1 if 0 > 0 else 0
    assert bit == 0 == (1 ^ 1)


def check_second_layer_readout():
    M1 = frozenset({0, 1})
    x = (0, 1)
    p = toyRelu22.first(relu, M1, x)
    assert p == [1, 0, 0]
    # The second layer read over p, as in TwoLayerNet.secondLayer.
    q = [relu(toyRelu22.d[k] + sum(toyRelu22.V[k][i] * p[i] for i in range(3))) for k in range(3)]
    assert q == [0, 1, 1]
    assert q == [toyRelu22.hidden2(relu, M1, k, x) for k in range(3)]
    assert toyRelu22.logit(relu, M1, {0, 1}, x) == -0 + 1 == 1
    assert toyRelu22.logit(relu, M1, FULL, x) == 1 - 1 == 0


def check_bitpass_sanity():
    half = F(1, 2)
    # bitPassNet: first layer relu(x0), relu(x1); second layer relu(s), relu(s - 1); logit u.q - 1/2.
    def logit(x, M2=(0, 1)):
        p = [relu(F(x[0])), relu(F(x[1]))]
        assert p == [x[0], x[1]]  # the first layer outputs the bits
        s = p[0] + p[1]
        q = [relu(s), relu(s - 1)]
        u = [1, -2]
        return -half + sum(u[k] * q[k] for k in M2)

    assert [x[0] + x[1] for x in INPUTS] == [0, 1, 1, 2]
    vals = [logit(x) for x in INPUTS]
    assert vals == [-half, half, half, -half]
    assert [1 if v > 0 else 0 for v in vals] == XOR
    assert logit((1, 1), M2=(0,)) == 2 - half == F(3, 2)
    assert F(3, 2) > 0 and XOR[3] == 0


def check_forty_nine_candidates():
    assert 2 ** 3 == 8 and 8 * 8 == 64 == len(all_masks())
    empty = [M for M in all_masks() if not M[0] or not M[1]]
    assert len(empty) == 8 + 8 - 1 == 15
    rest = [M for M in all_masks() if M[0] and M[1]]
    assert len(rest) == 64 - 15 == 49
    pats = {node_mask(k) for k in range(48)}
    assert len(pats) == 48 and (FULL, FULL) not in pats
    assert set(rest) == pats | {(FULL, FULL)}


def check_empty_layer():
    q = [toyRelu22.hidden2(relu, frozenset(), k, x) for k in range(3) for x in INPUTS]
    assert all(toyRelu22.hidden2(relu, frozenset(), k, x) == [0, 1, 1][k] for k in range(3) for x in INPUTS)
    assert [relu(-1), relu(1), relu(1)] == [0, 1, 1]
    assert toyRelu22.logits(relu, set(), FULL) == [0, 0, 0, 0] and -0 + 1 - 1 == 0
    assert len(q) == 12
    # No mask with an empty layer of any witness is perfect for XOR.
    for net in list(RELU_BASE.values()):
        for M in all_masks():
            if not M[0] or not M[1]:
                assert len(set(net.logits(relu, *M))) == 1


def check_pattern_numbering():
    assert layer_masks(34) == (5, 7) and 5 == 0b101 and 7 == 0b111
    assert node_mask(34) == ({0, 2}, {0, 1, 2}) and shape(34) == (2, 3)
    assert layer_masks(47) == (7, 6) and 6 == 0b110
    assert node_mask(47) == ({0, 1, 2}, {1, 2})
    assert 7 * 7 - 1 == 48 and layer_masks(47) != (7, 7)
    # toy_reported_masks
    assert node_mask(43) == (FULL, {1}) and node_mask(44) == (FULL, {0, 1})


def check_nine_ruled_out():
    assert layer_masks(24) == (4, 4) and 4 == 0b100
    assert node_mask(24) == ({2}, {2})
    ones = [k for k in range(48) if shape(k) == (1, 1)]
    assert ones == [0, 1, 3, 7, 8, 10, 21, 22, 24]
    assert len(ones) == 3 * 3 == 9
    assert 48 - 9 == 39 == sum(1 for k in range(48) if shape(k) != (1, 1))


def check_realizable():
    assert layer_masks(2) == (1, 3) and shape(2) == (1, 2)
    relu_ok = [k for k in range(48) if shape(k) != (1, 1)]
    step_ok = [k for k in range(48) if shape(k)[0] >= 2]
    assert 2 in relu_ok and 2 not in step_ok
    assert len(relu_ok) == 39 and len(step_ok) == 27
    assert set(step_ok) <= set(relu_ok) and len(set(relu_ok) - set(step_ok)) == 39 - 27 == 12
    # The witness for pattern 2 really has it as unique perfect pattern (ReLU).
    assert unique_b(witness(RELU_BASE, 2), relu, 2)


def check_relu_39():
    assert node_mask(44) == (FULL, {0, 1})
    perf = perfect_masks(toyRelu32, relu)
    assert sorted(perf, key=str) == sorted([(FULL, FULL), (FULL, frozenset({0, 1}))], key=str)
    assert toyRelu32.logits(relu, FULL, FULL) == [0, 1, 1, 0]
    assert toyRelu32.logits(relu, FULL, {0, 1}) == [0, 1, 1, 0]
    assert witness(RELU_BASE, 44).logits(relu, FULL, {0, 1}) == [0, 1, 1, 0]
    # reluWitness_uniqueB: all 39 relabeled witnesses pass the uniqueness test.
    ok = [k for k in range(48) if shape(k) != (1, 1)]
    assert len(ok) == 39
    assert all(unique_b(witness(RELU_BASE, k), relu, k) for k in ok)


def check_heaviside_27():
    assert toyStep22.logits(step, FULL, FULL) == [-1, 1, 1, 0]
    assert node_mask(16) == ({0, 1}, {0, 1})
    assert toyStep22.logits(step, {0, 1}, {0, 1}) == [-1, 1, 1, 0]
    assert unique_b(toyStep22, step, 16)
    m1s = sorted({layer_masks(k)[0] for k in range(48) if shape(k)[0] >= 2})
    assert m1s == [3, 5, 6, 7]
    assert 4 * 7 - 1 == 27 == sum(1 for k in range(48) if shape(k)[0] >= 2)
    # stepWitness_uniqueB: all 27 relabeled Heaviside witnesses pass.
    assert all(unique_b(witness(STEP_BASE, k), step, k) for k in range(48) if shape(k)[0] >= 2)


def check_single_deletion():
    firsts = [(FULL - {i}, FULL) for i in range(3)]
    seconds = [(FULL, FULL - {j}) for j in range(3)]
    assert len(firsts) + len(seconds) == 3 + 3 == 6
    assert all((len(A), len(B)) == (2, 3) for A, B in firsts)
    assert all((len(A), len(B)) == (3, 2) for A, B in seconds)


def check_toyrelu22_false_positive():
    n = toyRelu22
    first = [n.logits(relu, FULL - {i}, FULL) for i in range(3)]
    second = [n.logits(relu, FULL, FULL - {j}) for j in range(3)]
    assert first == [[0, 1, 1, 1], [1, 1, 1, 0], [-1, 0, 0, -1]]
    assert second == [[0, 1, 1, 1], [-1, -1, -1, -2], [1, 2, 2, 1]]
    assert not any(n.perfect(relu, FULL - {i}, FULL) for i in range(3))
    assert not any(n.perfect(relu, FULL, FULL - {j}) for j in range(3))
    assert n.perfect(relu, FULL, FULL)
    assert n.logits(relu, {0, 1}, {0, 1}) == [0, 1, 1, 0] and n.perfect(relu, {0, 1}, {0, 1})
    assert n.logits(relu, {0, 1}, FULL) == [-1, 0, 0, -1] and not n.perfect(relu, {0, 1}, FULL)
    check_strong_relu22_odd_out()


def check_upward_closed_sanity():
    n = toyRelu32
    assert n.logits(relu, FULL, FULL - {2}) == [0, 1, 1, 0]
    others = [n.logits(relu, FULL - {0}, FULL), n.logits(relu, FULL - {1}, FULL),
              n.logits(relu, FULL - {2}, FULL), n.logits(relu, FULL, FULL - {0}),
              n.logits(relu, FULL, FULL - {1})]
    assert others == [[0, 1, 0, 0], [0, 0, 1, 0], [-1, 0, 0, -1], [-1, 0, -1, -1], [1, 1, 2, 1]]
    assert not any([1 if v > 0 else 0 for v in L] == XOR for L in others)
    # Upward closure over all pairs of masks.
    perf = set(perfect_masks(n, relu))
    for A, B in all_masks():
        for A2, B2 in all_masks():
            if A <= A2 and B <= B2 and (A, B) in perf:
                assert (A2, B2) in perf


def check_thirty_three_false_positives():
    shapes = [shape(k) for k in range(48)]
    assert shapes.count((1, 1)) == 9 and shapes.count((2, 3)) == 3 and shapes.count((3, 2)) == 3
    rest = [k for k in range(48) if shapes[k] not in [(1, 1), (2, 3), (3, 2)]]
    assert len(rest) == 48 - 9 - 3 - 3 == 33
    # Each of them: witness passes the single-deletion test but has a second perfect mask.
    for k in rest:
        w = witness(RELU_BASE, k)
        assert w.perfect(relu, FULL, FULL)
        assert not any(w.perfect(relu, FULL - {i}, FULL) for i in range(3))
        assert not any(w.perfect(relu, FULL, FULL - {j}) for j in range(3))
        assert w.perfect(relu, *node_mask(k))
    # Heaviside false positives: 21 patterns with |M1| >= 2 and shape not in {(2,3), (3,2)}.
    step_rest = [k for k in range(48)
                 if shapes[k][0] >= 2 and shapes[k] not in [(2, 3), (3, 2)]]
    assert len(step_rest) == 21
    for k in step_rest:
        w = witness(STEP_BASE, k)
        assert w.perfect(step, FULL, FULL)
        assert not any(w.perfect(step, FULL - {i}, FULL) for i in range(3))
        assert not any(w.perfect(step, FULL, FULL - {j}) for j in range(3))
        assert w.perfect(step, *node_mask(k))


def check_strong_relu22_odd_out():
    # ToyLiveWitnesses.lean: strongRelu22 and its oddOut transform (2L - 1).
    sr22 = Net([[1, 1], [-1, -1], [1, 0]], [-1, 1, 0],
               [[1, 2, 2], [0, 1, 0], [0, -1, 1]], [0, 1, 1], [-1, -1, 1], 2)
    assert sr22.logits(relu, FULL, FULL) == [-2, 2, 1, 0]
    assert sr22.logits(relu, {0, 1}, {0, 1}) == [-2, 1, 1, 0]
    sr22_odd = Net(sr22.W, sr22.b, sr22.V, sr22.d, [2 * u for u in sr22.u], 2 * sr22.c - 1)
    assert sr22_odd.logits(relu, FULL, FULL) == [-5, 3, 1, -1]
    assert sr22_odd.logits(relu, {0, 1}, {0, 1}) == [-5, 1, 1, -1]
    assert all(v != 0 for v in sr22_odd.logits(relu, FULL, FULL))
    assert all(v != 0 for v in sr22_odd.logits(relu, {0, 1}, {0, 1}))
    assert unique_b(sr22_odd, relu, 16)
    assert not any(sr22_odd.perfect(relu, FULL - {i}, FULL) for i in range(3))
    assert not any(sr22_odd.perfect(relu, FULL, FULL - {j}) for j in range(3))
    full_L = sr22_odd.logits(relu, FULL, FULL)
    assert all(sr22_odd.logits(relu, FULL - {i}, FULL) != full_L for i in range(3))
    assert all(sr22_odd.logits(relu, FULL, FULL - {j}) != full_L for j in range(3))
