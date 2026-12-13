"""Exact-ish search for Heaviside nets computing parity whose neurons are symmetric within coordinate groups.
Inputs reduce to group counts on a grid. Hidden units: dichotomies of the grid by integer hyperplanes
(weights in [-K, K]); necessary: every grid edge (counts differing by 1 in one group) is cut; then an LP
checks that parity is a threshold function of the codes. Exhaustive over the sampled dichotomies."""
import sys, itertools, numpy as np
from scipy.optimize import linprog
n, w = int(sys.argv[1]), int(sys.argv[2]); groups = [int(k) for k in sys.argv[3].split(',')]
K = int(sys.argv[4]) if len(sys.argv) > 4 else 10
P = np.array(list(itertools.product(*[range(k + 1) for k in groups])), int)
idx = {tuple(p): i for i, p in enumerate(P)}
par = P.sum(1) % 2
edges = [(i, idx[tuple(p + e)]) for i, p in enumerate(P) for e in np.eye(len(groups), dtype=int)
         if tuple(p + e) in idx]
d = len(groups)
dich = set()
for a in itertools.product(range(-K, K + 1), repeat=d):
    vals = P @ np.array(a)
    for b in np.unique(vals):
        m = vals > b
        if 0 < m.sum() < len(P):
            dich.add(int(sum(1 << i for i in np.nonzero(m)[0])))
dich = sorted(dich)
def cutmask(f):
    return sum(1 << k for k, (i, j) in enumerate(edges) if ((f >> i) & 1) != ((f >> j) & 1))
cuts = [cutmask(f) for f in dich]
full = (1 << len(edges)) - 1
maxcut = max(bin(c).count('1') for c in cuts)
order = sorted(range(len(dich)), key=lambda k: -bin(cuts[k]).count('1'))
print('grid', groups, 'points', len(P), 'edges', len(edges), 'dichotomies', len(dich), 'maxcut', maxcut, flush=True)
def lp(sets):
    dd = {}
    for v in range(len(P)):
        code = tuple((S >> v) & 1 for S in sets)
        if dd.setdefault(code, par[v]) != par[v]: return None
    A = []; ub = []
    for code, p in dd.items():
        row = np.append(np.array(code, float), 1.0)
        A.append(-row if p else row); ub.append(-1.0)
    r = linprog(np.zeros(len(sets) + 1), A_ub=np.array(A), b_ub=np.array(ub), bounds=[(None, None)] * (len(sets) + 1), method='highs')
    return r.x if r.status == 0 else None
cand = 0
E = len(edges); NW = (E + 63) // 64
def words(m):
    return [(m >> (64 * i)) & ((1 << 64) - 1) for i in range(NW)]
C = np.array([words(c) for c in cuts], dtype=np.uint64)          # D x NW
def rec(chosen, cov, forbidden, extra_from):
    """Enumerate sets of units (no repeats): branch on the first uncovered edge; in the branch that
    picks the i-th candidate, the earlier candidates are forbidden (they were tried before)."""
    global cand
    left = w - len(chosen)
    unc = full & ~cov
    if unc == 0:
        cand += 1
        sol = lp([dich[k] for k in chosen])
        if sol is not None:
            print('FOUND', [dich[k] for k in chosen], sol.tolist(), flush=True); sys.exit(0)
        if left:
            for k in range(extra_from, len(dich)):
                if not forbidden[k] and k not in chosen:
                    rec(chosen + [k], cov, forbidden, k + 1)
        return
    if left == 0: return
    U = np.array(words(unc), dtype=np.uint64)
    gains = np.bitwise_count(C & U).sum(1).astype(np.int64)
    gains[forbidden] = -1
    nunc = bin(unc).count('1')
    top = np.partition(gains, len(gains) - left)[len(gains) - left:]
    if top.sum() < nunc: return
    e = (unc & -unc).bit_length() - 1
    hit = np.nonzero(((C[:, e // 64] >> np.uint64(e % 64)) & np.uint64(1)).astype(bool) & ~forbidden)[0]
    forb = forbidden.copy()
    for k in hit:
        rec(chosen + [int(k)], cov | cuts[k], forb.copy(), 0)
        forb[k] = True
rec([], 0, np.zeros(len(dich), dtype=bool), 0)
print('none; slicing candidates tested', cand)
