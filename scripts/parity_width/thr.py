"""Enumerate threshold functions on {0,1}^n as bitmasks over vertices (vertex v = int, bit j = x_j)."""
import itertools, pickle, sys, os
import numpy as np
from scipy.optimize import linprog

def verts(n):
    return np.array([[(v >> j) & 1 for j in range(n)] for v in range(2**n)], dtype=float)

def is_threshold(mask, n, V):
    # exists a,b: a.x+b >= 1 on mask, <= -1 off mask
    N = 2**n
    A = []; ub = []
    for v in range(N):
        row = np.append(V[v], 1.0)
        if (mask >> v) & 1:
            A.append(-row); ub.append(-1.0)
        else:
            A.append(row); ub.append(-1.0)
    r = linprog(np.zeros(n+1), A_ub=np.array(A), b_ub=np.array(ub), bounds=[(None, None)]*(n+1), method='highs')
    return r.status == 0

def thresholds(n):
    fn = f'thr{n}.pkl'
    if os.path.exists(fn):
        return pickle.load(open(fn, 'rb'))
    if n == 0:
        res = [0, 1]
    else:
        prev = thresholds(n-1)
        V = verts(n)
        half = 2**(n-1)
        res = []
        for f0 in prev:
            for f1 in prev:
                if (f0 & ~f1) and (f1 & ~f0):
                    continue
                # x_{n-1} is the top bit: vertices >= half have x_{n-1}=1
                m = f0 | (f1 << half)
                if f0 == f1 or is_threshold(m, n, V):
                    res.append(m)
    pickle.dump(res, open(fn, 'wb'))
    return res

if __name__ == '__main__':
    for n in range(int(sys.argv[1]) + 1):
        print(n, len(thresholds(n)), flush=True)
