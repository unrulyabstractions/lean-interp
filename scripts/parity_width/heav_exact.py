"""Exact search: width-w Heaviside nets for n-bit parity. Hidden units = threshold functions (bitmasks).
Necessary: every cube edge is cut by some hidden unit. Then LP: parity is a threshold function of the codes."""
import sys, itertools, numpy as np
from scipy.optimize import linprog
from thr import thresholds
from relu import sym_group, orbit_reps
n, w = int(sys.argv[1]), int(sys.argv[2])
N = 2**n
edges = [(v, v | (1 << j)) for v in range(N) for j in range(n) if not (v >> j) & 1]
fs = [f for f in thresholds(n) if f not in (0, 2**N - 1)]
def cut(f):
    m = 0
    for k, (a, b) in enumerate(edges):
        if ((f >> a) & 1) != ((f >> b) & 1): m |= 1 << k
    return m
cuts = np.array([cut(f) for f in fs], dtype=object)
full = (1 << len(edges)) - 1
G = sym_group(n); reps = orbit_reps(fs, G)
par = [bin(v).count('1') % 2 for v in range(N)]
def lp(sets):
    d = {}
    for v in range(N):
        code = tuple((S >> v) & 1 for S in sets)
        if d.setdefault(code, par[v]) != par[v]: return False
    A = []; ub = []
    for code, p in d.items():
        row = np.append(np.array(code, float), 1.0)
        A.append(-row if p else row); ub.append(-1.0)
    r = linprog(np.zeros(len(sets)+1), A_ub=np.array(A), b_ub=np.array(ub), bounds=[(None, None)]*(len(sets)+1), method='highs')
    return r.status == 0
cutsl = [cut(f) for f in fs]
idx = {f: k for k, f in enumerate(fs)}
cand = 0; found = None
def rec(chosen, covered, start, depth):
    global cand, found
    if found: return
    if depth == w:
        if covered == full:
            cand += 1
            if lp([fs[k] for k in chosen]): found = [fs[k] for k in chosen]
        return
    for k in range(start, len(fs)):
        rec(chosen + [k], covered | cutsl[k], k + 1, depth + 1)
        if found: return
# fix the first unit to an orbit representative, the rest range over all (unordered)
for r in reps:
    k0 = idx[r]
    if w == 1:
        rec([k0], cutsl[k0], len(fs), w)  # no further choice
    else:
        # depth-2 enumeration, last unit chosen by covering filter
        if w == 2:
            for k in range(len(fs)):
                if cutsl[k0] | cutsl[k] == full:
                    cand += 1
                    if lp([r, fs[k]]): found = [r, fs[k]]; break
        else:
            arr = np.array(cutsl, dtype=object)
            for combo in itertools.combinations(range(len(fs)), w - 2):
                cov = cutsl[k0]
                for k in combo: cov |= cutsl[k]
                need = full & ~cov
                for k in range(combo[-1], len(fs)):
                    if cutsl[k] & need == need:
                        cand += 1
                        if lp([r] + [fs[j] for j in combo] + [fs[k]]): found = [r] + [fs[j] for j in combo] + [fs[k]]; break
                if found: break
    if found: break
print('n', n, 'w', w, 'thresholds', len(fs), 'reps', len(reps), 'slicing candidates', cand, 'found', found)
