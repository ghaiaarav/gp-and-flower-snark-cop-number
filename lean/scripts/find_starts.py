"""Find cop start positions + capture time t for the Lean certificate checks.
Vertex encoding matches lean/Flower/Graph.lean: a_i=i, b_i=n+i, c_i=2n+i, d_i=3n+i."""
import itertools, sys
import numpy as np

def flower_adj(n):
    N = 4 * n; A = lambda i: i; B = lambda i: n + i; C = lambda i: 2 * n + i; D = lambda i: 3 * n + i
    E = set()
    for i in range(n):
        E |= {(A(i), B(i)), (A(i), C(i)), (A(i), D(i)), (B(i), B((i + 1) % n))}
        if i + 1 < n: E |= {(C(i), C(i + 1)), (D(i), D(i + 1))}
    E |= {(C(n - 1), D(0)), (D(n - 1), C(0))}
    adj = [set() for _ in range(N)]
    for u, v in E: adj[u].add(v); adj[v].add(u)
    return adj

def name(n, v): return "abcd"[v // n] + str(v % n)

def solve(n, k):
    adj = flower_adj(n); N = 4 * n
    cl = [sorted(adj[v] | {v}) for v in range(N)]
    confs = list(itertools.combinations_with_replacement(range(N), k)); cid = {c: i for i, c in enumerate(confs)}
    occ = np.zeros((len(confs), N), bool)
    for i, c in enumerate(confs): occ[i, list(c)] = True
    mv = [sorted({cid[tuple(sorted(m))] for m in itertools.product(*[cl[x] for x in c])}) for c in confs]
    rn = [cl[v] for v in range(N)]
    W = occ.copy()
    for t in range(1, 60):
        R = occ.copy()
        for v in range(N): R[:, v] |= W[:, rn[v]].all(axis=1)
        new = occ.copy()
        for i in range(len(confs)): new[i] |= R[mv[i]].any(axis=0)
        good = np.where(new.all(axis=1))[0]
        if len(good): return t, [confs[g] for g in good]
        if (new == W).all(): return None, []
        W = new

for n, k in [(3, 2), (5, 3), (7, 3), (9, 3)]:
    t, starts = solve(n, k)
    print(f"n={n} k={k} t={t} start={starts[0]} names={[name(n, v) for v in starts[0]]} (#{len(starts)})")
