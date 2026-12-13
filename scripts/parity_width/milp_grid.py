"""MILP search for one-hidden-layer nets computing n-bit parity (bounded weights; infeasible = evidence only).
model relu: L = c + sum_i s_i relu(g_i(x)); model heav: L = c + sum_i v_i H(g_i(x))."""
import sys, itertools, time, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix

def build(n, w, model, signs=None, M=40.0, V=50.0, groups=None):
    bits = n   # every pre-activation lies in [-M (bits + 1), M (bits + 1)], also on the grid
    if groups is None:
        X = np.array(list(itertools.product([0, 1], repeat=n)), float)
    else:  # symmetric reduction: neuron weights shared within each group, inputs are group counts
        X = np.array(list(itertools.product(*[range(k + 1) for k in groups])), float)
        n = len(groups)
    N = len(X); par = X.sum(1) % 2
    # variables: a[i,j] (w*n), b[i] (w), z[i,x] (w*N) binary, r[i,x] (w*N) (relu value or v_i*h), c, (heav: v[i])
    ia = lambda i, j: i*n + j
    ib = lambda i: w*n + i
    iz = lambda i, x: w*n + w + i*N + x
    ir = lambda i, x: w*n + w + w*N + i*N + x
    ic = w*n + w + 2*w*N
    iv = lambda i: ic + 1 + i
    nv = ic + 1 + (w if model == 'heav' else 0)
    rows = []; lo = []; hi = []
    def add(coefs, l, h):
        rows.append(coefs); lo.append(l); hi.append(h)
    G = 0.5 if model == 'heav' else 0.0   # margin for H
    for i in range(w):
        for x in range(N):
            g = {ia(i, j): X[x, j] for j in range(n) if X[x, j]}; g[ib(i)] = 1.0
            Mg = M*(bits+1)
            if model == 'relu':
                # z=1 -> g>=0 ; z=0 -> g<=0 ; r = z*g
                d = dict(g); d[iz(i, x)] = -Mg; add(d, -Mg, np.inf)          # g >= -Mg(1-z)
                d = dict(g); d[iz(i, x)] = -Mg; add(d, -np.inf, 0)           # g <= Mg z
                d = {ir(i, x): 1.0}; d[iz(i, x)] = -Mg; add(d, -np.inf, 0)   # r <= Mg z
                d = {ir(i, x): 1.0}; d[iz(i, x)] = Mg; add(d, -Mg, np.inf)   # r >= -Mg z  (r>=0 by bounds)
                d = {ir(i, x): 1.0}; d.update({k: -v for k, v in g.items()}); d[iz(i, x)] = Mg; add(d, -np.inf, Mg)   # r <= g + Mg(1-z)
                d = {ir(i, x): 1.0}; d.update({k: -v for k, v in g.items()}); d[iz(i, x)] = -Mg; add(d, -Mg, np.inf)  # r >= g - Mg(1-z)
            else:
                d = dict(g); d[iz(i, x)] = -(Mg + G); add(d, -Mg, np.inf)     # z=1 -> g >= G
                d = dict(g); d[iz(i, x)] = -(Mg + G); add(d, -np.inf, -G)     # z=0 -> g <= -G
                # r = v_i * z
                d = {ir(i, x): 1.0, iz(i, x): -V}; add(d, -np.inf, 0)
                d = {ir(i, x): 1.0, iz(i, x): V}; add(d, 0, np.inf)
                d = {ir(i, x): 1.0, iv(i): -1.0, iz(i, x): V}; add(d, -np.inf, V)
                d = {ir(i, x): 1.0, iv(i): -1.0, iz(i, x): -V}; add(d, -V, np.inf)
    for x in range(N):
        d = {ic: 1.0}
        for i in range(w):
            d[ir(i, x)] = float(signs[i]) if model == 'relu' else 1.0
        if par[x]: add(d, 1.0, np.inf)
        else: add(d, -np.inf, 0.0 if model == 'relu' else -1.0)
    # symmetry breaking (relu): none; heav: none
    A = lil_matrix((len(rows), nv))
    for k, d in enumerate(rows):
        for j, v in d.items(): A[k, j] += v
    lb = np.full(nv, -M); ub = np.full(nv, M)
    integ = np.zeros(nv)
    for i in range(w):
        for x in range(N):
            lb[iz(i, x)] = 0; ub[iz(i, x)] = 1; integ[iz(i, x)] = 1
            if model == 'relu': lb[ir(i, x)] = 0; ub[ir(i, x)] = Mg
            else: lb[ir(i, x)] = -V; ub[ir(i, x)] = V
    lb[ic] = -V*(w+1); ub[ic] = V*(w+1)
    if model == 'heav':
        for i in range(w): lb[iv(i)] = -V; ub[iv(i)] = V
    return np.zeros(nv), LinearConstraint(A.tocsr(), lo, hi), integ, Bounds(lb, ub), (ia, ib, ic, iv)

if __name__ == '__main__':
    n, w, model = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    tl = float(sys.argv[4]) if len(sys.argv) > 4 else 3600
    groups = [int(k) for k in sys.argv[5].split(',')] if len(sys.argv) > 5 else None
    if groups: assert sum(groups) == n
    combos = [None] if model == 'heav' else [tuple([1]*k + [-1]*(w-k)) for k in range(w, -1, -1)]
    for s in combos:
        # relu: V only bounds the output bias, and this value never binds (see milp_sym.py)
        V = 40.0*(n + 1) + 1 if model == 'relu' else 50.0
        c, cons, integ, bnds, (ia, ib, ic, iv) = build(n, w, model, s, V=V, groups=groups)
        t = time.time()
        r = milp(c, constraints=cons, integrality=integ, bounds=bnds, options={'time_limit': tl, 'disp': False})
        print(n, w, model, s, groups, 'status', r.status, r.message, '%.1fs' % (time.time()-t), flush=True)
        if r.status == 0:
            x = r.x
            print('a', [[round(x[ia(i, j)], 4) for j in range(len(groups) if groups else n)] for i in range(w)])
            print('b', [round(x[ib(i)], 4) for i in range(w)], 'c', round(x[ic], 4))
            if model == 'heav': print('v', [round(x[iv(i)], 4) for i in range(w)])
            break
