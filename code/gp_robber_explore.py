"""Explore 2-cop robber-safe regions on GP(3k,k), GP(4k,k).

For 2 cops, compute the exact cop-win table CW[C, r] (cops to move) by the same layered
backward induction as jn_verify.py (own copy, returns the table). Then, for the robber on
u_0 and on v_0 (every vertex is equivalent to one of these under rotation), list the cop
pairs that win even though neither cop is adjacent to the robber ("extra" losses beyond
the immediate-capture ones), described by the cops' distances and relative offsets.
"""
import itertools
import os
import sys
from collections import deque

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from jn_verify import gp  # noqa: E402  (u_i = i, v_i = n+i)


def bfs(adj, s):
    d = [-1] * len(adj); d[s] = 0; q = deque([s])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if d[y] < 0:
                d[y] = d[x] + 1; q.append(y)
    return d


def table(adj):
    V = len(adj)
    closed = [[v] + adj[v] for v in range(V)]
    pos = list(itertools.combinations_with_replacement(range(V), 2))
    idx = {p: i for i, p in enumerate(pos)}
    P = len(pos)
    cap = np.zeros((P, V), dtype=bool)
    for i, (x, y) in enumerate(pos):
        cap[i, x] = cap[i, y] = True
    succ = []
    for x, y in pos:
        succ.append(sorted({idx[tuple(sorted((a, b)))] for a in closed[x] for b in closed[y]}))
    S = max(map(len, succ))
    succ = np.array([s + [s[0]] * (S - len(s)) for s in succ])
    D = max(map(len, closed))
    cl = np.array([c + [c[0]] * (D - len(c)) for c in closed])
    CW = cap.copy()
    while True:
        RW = CW[:, cl[:, 0]].copy()
        for j in range(1, D):
            RW &= CW[:, cl[:, j]]
        RW |= cap
        new = cap.copy()
        for j in range(S):
            new |= RW[succ[:, j]]
        if np.array_equal(new, CW):
            return pos, idx, CW
        CW = new


def name(v, n):
    return f'u{v}' if v < n else f'v{v - n}'


def rel(v, n, r):
    """vertex v relative to robber index (offset in -n/2..n/2)."""
    i = v % n
    ri = r % n
    o = (i - ri) % n
    if o > n // 2:
        o -= n
    return ('u' if v < n else 'v') + f'{o:+d}'


def explore(n, k, out):
    adj = gp(n, k)
    V = len(adj)
    pos, idx, CW = table(adj)
    dist = [bfs(adj, s) for s in range(V)]
    out(f'--- GP({n},{k}): 2 cops win? {bool(CW.all(axis=1).any())}')
    for r in (0, n):          # u_0, v_0
        extra = []
        for i, (x, y) in enumerate(pos):
            if CW[i, r] and dist[x][r] >= 2 and dist[y][r] >= 2:
                extra.append((sorted((dist[x][r], dist[y][r])), rel(x, n, r), rel(y, n, r)))
        extra.sort()
        safe_cnt = int((~CW[:, r]).sum())
        out(f'  robber {name(r, n)}: safe cop pairs {safe_cnt}/{len(pos)}; '
            f'non-adjacent but cop-win pairs: {len(extra)}')
        for e in extra[:60]:
            out(f'     dists {e[0]}  cops {e[1]} {e[2]}')


if __name__ == '__main__':
    lines = []

    def out(s):
        print(s, flush=True); lines.append(s)
    for k in map(int, sys.argv[1:]):
        for mult in (3, 4):
            explore(mult * k, k, out)
    open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'gp_robber_explore.log'), 'w').write('\n'.join(lines) + '\n')
