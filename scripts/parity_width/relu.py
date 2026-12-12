"""Exact-pattern search: does a width-w one-hidden-layer ReLU net compute n-bit parity?
Net: L(x) = c + sum_i s_i relu(g_i(x)), s_i in {+1,-1}, g_i affine. Given active sets A_i (g_i>=0 on A_i,
<=0 off A_i), feasibility of L>=1 on odd, L<=0 on even is an LP."""
import itertools, sys, pickle
import numpy as np
from scipy.optimize import linprog
from thr import thresholds, verts

def sym_group(n):
    """Hyperoctahedral group as vertex permutations."""
    perms = []
    for p in itertools.permutations(range(n)):
        for fl in range(2**n):
            img = []
            for v in range(2**n):
                y = 0
                for j in range(n):
                    b = ((v >> j) & 1) ^ ((fl >> j) & 1)
                    y |= b << p[j]
                img.append(y)
            perms.append(img)
    return perms

def apply(perm, mask):
    r = 0
    for v, y in enumerate(perm):
        if (mask >> v) & 1:
            r |= 1 << y
    return r

def orbit_reps(fs, G):
    seen = set(); reps = []
    for f in fs:
        if f in seen: continue
        reps.append(f)
        for g in G:
            seen.add(apply(g, f))
    return reps

def lp(n, sets, signs, V, par):
    w = len(sets); N = 2**n; nv = w*(n+1) + 1
    A = []; ub = []
    for i, (S, s) in enumerate(zip(sets, signs)):
        for v in range(N):
            row = np.zeros(nv); row[i*(n+1):i*(n+1)+n] = V[v]; row[i*(n+1)+n] = 1
            if (S >> v) & 1: A.append(-row)
            else: A.append(row)
            ub.append(0.0)
    for v in range(N):
        row = np.zeros(nv); row[-1] = 1
        for i, (S, s) in enumerate(zip(sets, signs)):
            if (S >> v) & 1:
                row[i*(n+1):i*(n+1)+n] = s*V[v]; row[i*(n+1)+n] = s
        if par[v]: A.append(-row); ub.append(-1.0)
        else: A.append(row); ub.append(0.0)
    r = linprog(np.zeros(nv), A_ub=np.array(A), b_ub=np.array(ub), bounds=[(None, None)]*nv, method='highs')
    return r

if __name__ == '__main__':
    n, w = int(sys.argv[1]), int(sys.argv[2])
    V = verts(n); par = [bin(v).count('1') % 2 for v in range(2**n)]
    fs = [f for f in thresholds(n) if f != 0]
    G = sym_group(n)
    reps = orbit_reps(fs, G)
    print('thresholds', len(fs), 'reps', len(reps), flush=True)
    cnt = 0; found = None
    for S1 in reps:
        for rest in itertools.combinations_with_replacement(range(len(fs)), w-1):
            sets = [S1] + [fs[k] for k in rest]
            for signs in itertools.product([1, -1], repeat=w):
                cnt += 1
                r = lp(n, sets, signs, V, par)
                if r.status == 0:
                    found = (sets, signs, r.x); break
            if found: break
        if found: break
    print('LPs', cnt, 'found', found is not None)
    if found: print(found)
