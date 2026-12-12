"""Seeded simulated annealing over integer hidden weights; output layer solved by LP (min total slack).
Score 0 <=> the net computes n-bit parity (output bit = logit > 0, margin scaled)."""
import sys, itertools, numpy as np
from scipy.optimize import linprog
n, w, act, steps, seed = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
K = int(sys.argv[6]) if len(sys.argv) > 6 else 9
rng = np.random.default_rng(seed)
X = np.array(list(itertools.product([0, 1], repeat=n)), float)
N = len(X); y = np.where(X.sum(1) % 2 == 1, 1.0, -1.0)
Xb = np.hstack([X, np.ones((N, 1))])
def feats(W):  # W: w x (n+1), bias last; bias offset by 1/2 to avoid ties
    pre = Xb @ W.T + (0.5 if act == "heav" else 0.0)
    return (pre > 0).astype(float) if act == 'heav' else np.maximum(pre, 0)
def score(W):
    F = feats(W)
    # variables: v (w), c, s (N); minimize sum s; y*(F v + c) >= 1 - s
    A = np.hstack([-(y[:, None] * F), -y[:, None], -np.eye(N)])
    r = linprog(np.concatenate([np.zeros(w + 1), np.ones(N)]), A_ub=A, b_ub=-np.ones(N),
                bounds=[(None, None)] * (w + 1) + [(0, None)] * N, method='highs')
    return r.fun, r.x[:w + 1]
W = rng.integers(-K, K + 1, size=(w, n + 1)).astype(float)
cur, _ = score(W); best = cur; T0 = 2.0
for t in range(steps):
    T = T0 * (1 - t / steps) + 1e-3
    W2 = W.copy(); i = rng.integers(w); j = rng.integers(n + 1)
    W2[i, j] = np.clip(W2[i, j] + rng.choice([-2, -1, 1, 2]), -K, K)
    s2, sol = score(W2)
    if s2 <= cur or rng.random() < np.exp((cur - s2) / T):
        W, cur = W2, s2
        if cur < best: best = cur
    if cur < 1e-9:
        print('FOUND', n, w, act, 'seed', seed, 'step', t)
        print('W (bias column is b, preact = W.x + b + 1/2):'); print(W.astype(int).tolist())
        print('out v,c:', sol.tolist()); sys.exit(0)
print('none', n, w, act, 'seed', seed, 'best', best)
