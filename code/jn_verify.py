"""Independent cop-number / capture-time verifier for flower snarks J_n (and GP(n,k)).

Shares no code with snark_verify.py, cops_fast.py, flowercops.py or gp_cops.py.
J_n is built straight from Definition 2.x in paper/main.tex.

Method: layered backward induction over (cop multiset, robber) states, numpy-vectorised.
Rules: cops place, robber places, cops move first; everyone may stay put.

  CW_0      = capture set (robber on a cop)
  RW_t[c,r] = cap[c,r] or AND_{r' in N[r]} CW_t[c,r']          (robber to move)
  CW_{t+1}  = cap or OR_{c' in N[c]} RW_t[c',r]                 (cops to move)

CW_t = "cops to move capture within t cop moves". Capture time = least t with a cop
placement c such that CW_t[c, r] for every r. If the layers stabilise first, the cops lose.

Multisets of m cops are ranked by the colex formula rank = sum_j C(x_j + j, j + 1)
(x sorted ascending), so successor indices are computed vectorised.

Usage:
  python jn_verify.py jn  NMAX          J_n, odd n = 3..NMAX: 2-cop and 3-cop results
  python jn_verify.py gp  KMAX          GP(3k,k), GP(4k,k), k = 2..KMAX: 3-cop results
"""
import itertools
import os
import sys
import time
from math import comb

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------- graphs
def flower(n):
    """J_n: a_i = i, b_i = n+i, c_i = 2n+i, d_i = 3n+i (paper Definition, indices mod n)."""
    a, b, c, d = (lambda i: i % n), (lambda i: n + i % n), (lambda i: 2 * n + i % n), (lambda i: 3 * n + i % n)
    E = []
    for i in range(n):
        E += [(a(i), b(i)), (a(i), c(i)), (a(i), d(i)), (b(i), b(i + 1))]
    for i in range(n - 1):
        E += [(c(i), c(i + 1)), (d(i), d(i + 1))]
    E += [(c(n - 1), d(0)), (d(n - 1), c(0))]
    return to_adj(4 * n, E)


def gp(n, k):
    E = []
    for i in range(n):
        E += [(i, (i + 1) % n), (i, n + i), (n + i, n + (i + k) % n)]
    return to_adj(2 * n, E)


def petersen_by_complement():
    """Petersen = Kneser K(5,2), built independently of gp()."""
    pairs = list(itertools.combinations(range(5), 2))
    E = [(i, j) for i, p in enumerate(pairs) for j, q in enumerate(pairs) if i < j and not set(p) & set(q)]
    return to_adj(10, E)


def cycle(n):
    return to_adj(n, [(i, (i + 1) % n) for i in range(n)])


def to_adj(V, E):
    adj = [set() for _ in range(V)]
    for u, v in E:
        if u != v:
            adj[u].add(v)
            adj[v].add(u)
    return [sorted(s) for s in adj]


def girth(adj):
    from collections import deque
    best = 10 ** 9
    for s in range(len(adj)):
        dist, par = {s: 0}, {s: -1}
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if w not in dist:
                    dist[w], par[w] = dist[u] + 1, u
                    q.append(w)
                elif par[u] != w:
                    best = min(best, dist[u] + dist[w] + 1)
    return best


# ---------------------------------------------------------------- solver
def rank(sorted_cols, m):
    r = np.zeros(sorted_cols.shape[0], dtype=np.int64)
    for j in range(m):
        x = sorted_cols[:, j].astype(np.int64) + j
        # C(x, j+1) vectorised
        num = np.ones_like(x)
        for t in range(j + 1):
            num = num * (x - t)
        r += num // np.int64(np.prod(range(1, j + 2)))
    return r


def solve(adj, m):
    """Return (cops_win, capture_time or None, layers)."""
    V = len(adj)
    closed = [[v] + adj[v] for v in range(V)]
    D = max(len(c) for c in closed)
    cl = np.array([c + [c[0]] * (D - len(c)) for c in closed], dtype=np.int32)  # (V, D)

    pos = np.array(list(itertools.combinations_with_replacement(range(V), m)), dtype=np.int32)
    P = len(pos)
    assert P == comb(V + m - 1, m)
    rk = rank(pos, m)
    order = np.empty(P, dtype=np.int64)
    order[rk] = np.arange(P)
    assert np.array_equal(np.sort(rk), np.arange(P)), "ranking is not a bijection"
    pos = pos[order]  # now pos[i] has rank i

    cap = np.zeros((P, V), dtype=bool)
    for j in range(m):
        cap[np.arange(P), pos[:, j]] = True

    succ = np.empty((P, D ** m), dtype=np.int32)
    for s, choice in enumerate(itertools.product(range(D), repeat=m)):
        moved = np.stack([cl[pos[:, j], choice[j]] for j in range(m)], axis=1)
        moved.sort(axis=1)
        succ[:, s] = rank(moved, m)

    CW = cap.copy()
    t = 0
    while True:
        if CW.all(axis=1).any():
            return True, t, t
        RW = CW[:, cl[:, 0]].copy()
        for j in range(1, D):
            RW &= CW[:, cl[:, j]]
        RW |= cap
        new = cap.copy()
        for s in range(succ.shape[1]):
            new |= RW[succ[:, s]]
        del RW
        t += 1
        if np.array_equal(new, CW):
            return False, None, t
        CW = new


# ---------------------------------------------------------------- driver
def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "jn"
    lim = int(sys.argv[2]) if len(sys.argv) > 2 else (41 if mode == "jn" else 10)
    fname = os.path.join(HERE, "jn_verify.log" if mode == "jn" else "gp_verify_3cops.log")
    out = open(fname, "a", buffering=1)

    def log(s):
        print(s, flush=True)
        out.write(s + "\n")

    log(f"=== jn_verify.py {mode} {lim}  ({time.strftime('%Y-%m-%d %H:%M')}) ===")
    sanity = [("C_3", cycle(3), [(1, True)]), ("C_5", cycle(5), [(1, False), (2, True)]),
              ("Petersen (Kneser K(5,2))", petersen_by_complement(), [(2, False), (3, True)]),
              ("Dodecahedron GP(10,2)", gp(10, 2), [(2, False), (3, True)])]
    for name, g, tests in sanity:
        for m, exp in tests:
            w, ct, _ = solve(g, m)
            log(f"sanity {name}: {m} cops win? {w} (expected {exp}) {'OK' if w == exp else 'MISMATCH'}"
                + (f", capture time {ct}" if w else ""))

    if mode == "jn":
        for n in range(3, lim + 1, 2):
            g = flower(n)
            assert all(len(x) == 3 for x in g) and len(g) == 4 * n
            t0 = time.time()
            w2, ct2, _ = solve(g, 2)
            w3, ct3, layers = solve(g, 3)
            log(f"J_{n} ({4*n} vertices, girth {girth(g)}): 2 cops win? {w2}"
                + (f" (capture time {ct2})" if w2 else "")
                + f"; 3 cops win? {w3}; 3-cop capture time: {ct3}  [{time.time()-t0:.0f}s]")
    else:
        for k in range(2, lim + 1):
            for mult in (3, 4):
                n = mult * k
                t0 = time.time()
                w3, ct3, layers = solve(gp(n, k), 3)
                log(f"GP({n},{k}) [{2*n} vertices]: 3 cops win? {w3}; capture time {ct3}  [{time.time()-t0:.0f}s]")
    out.close()


if __name__ == "__main__":
    main()
