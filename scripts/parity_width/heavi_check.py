"""Given hyperplanes on {+-1}^n (or {0,1}^n), check slicing and whether parity is a threshold function of the codes."""
import itertools, numpy as np
from scipy.optimize import linprog
def check(H, n, pm=True):
    H = np.array(H, float); A, b = H[:, :n], H[:, n]
    X01 = np.array(list(itertools.product([0, 1], repeat=n)), float)
    X = 2*X01 - 1 if pm else X01
    vals = X @ A.T - b
    assert (vals != 0).all()
    codes = (vals > 0).astype(int)
    par = X01.sum(1) % 2
    # slicing
    idx = {tuple(x): k for k, x in enumerate(X01.astype(int))}
    uncut = 0
    for k, x in enumerate(X01.astype(int)):
        for j in range(n):
            if x[j] == 0:
                y = x.copy(); y[j] = 1
                if (codes[k] == codes[idx[tuple(y)]]).all(): uncut += 1
    # consistency: same code -> same parity
    d = {}
    clash = 0
    for c, p in zip(map(tuple, codes), par):
        if d.setdefault(c, p) != p: clash += 1
    # LP: v.code + c0 >= 1 on odd, <= -1 on even
    w = H.shape[0]
    M = []; ub = []
    for c, p in d.items():
        row = np.append(np.array(c, float), 1.0)
        if p: M.append(-row); ub.append(-1)
        else: M.append(row); ub.append(-1)
    r = linprog(np.zeros(w+1), A_ub=np.array(M), b_ub=np.array(ub), bounds=[(None, None)]*(w+1), method='highs')
    return dict(uncut=uncut, clash=clash, distinct_codes=len(d), threshold_output=(r.status == 0), sol=r.x)
pat = [[1,1,1,3,3,-4,0],[-2,-2,-2,3,3,-1,0],[3,3,3,1,1,-4,0],[-1,-1,-1,3,3,6,0],[3,3,3,1,1,8,0]]
print('Paterson Q6:', check(pat, 6))
q10 = [[-2]*6+[1,3,-8,-1,0.5],[-2]*6+[-1,-3,8,1,0.5],[-2]*6+[-1,8,3,-1,0.5],[-2]*6+[1,-8,-3,1,0.5],
       [-2]*6+[4,-1,1,-7,0.5],[-2]*6+[-4,1,-1,7,0.5],[-2]*6+[-7,-1,-1,-4,0.5],[-2]*6+[7,1,1,4,0.5]]
print('Q10 01:', check(q10, 10, pm=False))
print('Q10 pm:', check(q10, 10, pm=True))
