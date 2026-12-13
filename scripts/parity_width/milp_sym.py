"""The ReLU MILP of milp.py with symmetry breaking (bounded weights; infeasible = evidence only).

Two orderings cut the symmetric copies of each solution. Neurons with the same output sign are
ordered by bias, b_i >= b_{i+1}. Bits are ordered by the weights of neuron 0, a_00 >= a_01 >= ...
Both keep at least one copy of every solution. Permuting neurons of one sign leaves the logit
unchanged. Permuting bits leaves parity unchanged and does not move the biases, so we can sort
the neurons first and the bits second. Both maps keep the weight bounds.

Usage: milp_sym.py n w time_limit k [M], where k is the number of +1 output signs and M bounds
every hidden weight and bias (default 40, as in milp.py). Unlike milp.py, the output bias c gets
a bound that never binds: every hidden value is at most M (n + 1), so a feasible c can always be
chosen in [-w M (n + 1), w M (n + 1)]. A net is covered when its smallest logit on odd inputs is at
least 1/M times its largest hidden weight or bias in absolute value. Scaling a net by t > 0
changes neither its output bits nor this ratio."""
import sys, time, numpy as np
from scipy.optimize import milp, LinearConstraint
from milp import build

if __name__ == '__main__':
    n, w, tl, k = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
    M = float(sys.argv[5]) if len(sys.argv) > 5 else 40.0
    s = tuple([1]*k + [-1]*(w-k))
    c, cons, integ, bnds, (ia, ib, ic, iv) = build(n, w, 'relu', s, M=M, V=M*(n + 1) + 1)
    rows = []
    for i in range(w - 1):
        if s[i] == s[i+1]:
            r = np.zeros(len(c)); r[ib(i)] = 1.0; r[ib(i+1)] = -1.0; rows.append(r)
    for j in range(n - 1):
        r = np.zeros(len(c)); r[ia(0, j)] = 1.0; r[ia(0, j+1)] = -1.0; rows.append(r)
    sym = LinearConstraint(np.array(rows), 0.0, np.inf)
    t = time.time()
    res = milp(c, constraints=[cons, sym], integrality=integ, bounds=bnds,
               options={'time_limit': tl, 'disp': False})
    print(n, w, 'relu-sym', s, 'M', M, 'status', res.status, res.message, '%.1fs' % (time.time()-t),
          flush=True)
    if res.status == 0:
        x = res.x
        print('a', [[round(x[ia(i, j)], 4) for j in range(n)] for i in range(w)])
        print('b', [round(x[ib(i)], 4) for i in range(w)], 'c', round(x[ic], 4))
