"""Explicit robber invariant for 2 cops on GP(3k,k) and GP(4k,k).

Vertices u_i = i (outer), v_i = n+i (inner), indices mod n.

Safe set S (positions with the cops to move), robber on r, cops on c1, c2:
  (1) neither cop is in N[r]  (no cop adjacent to or on the robber), and
  (2) if r = v_i is an inner vertex, it is NOT the case that one cop lies in A_i and the
      other in B_i, where
        B_i = {u_{i-2}, u_{i-1}, u_{i+1}, u_{i+2}, v_{i-1}, v_{i+1}}
              (the vertices outside N[v_i] within one step of {u_{i-1}, u_i, u_{i+1}}),
        A_i = vertices outside N[v_i] within one step of a vertex that dominates both inner
              neighbours of v_i:
                GP(3k,k): A_i = {u_{i-k}, u_{i+k}}            (the inner triangle's spokes)
                GP(4k,k): A_i = {v_{i+2k}, u_{i+2k}}          (antipode of the inner 4-cycle)

Checks, per graph:
  closure    every (C, r) in S and every cop move C -> C' has a robber reply r' in N[r]
             with (C', r') in S (so a robber in S is never caught);
  placement  every cop placement C has some r with (C, r) in S;
  exactness  S equals the exact robber-win region of the 2-cop game (from the solver).
Usage: python gp_robber_invariant.py KMIN KMAX
"""
import itertools
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from jn_verify import gp  # noqa: E402


def build(n, k, mult):
    adj = gp(n, k)
    V = 2 * n
    closed = [[v] + adj[v] for v in range(V)]
    pos = list(itertools.combinations_with_replacement(range(V), 2))
    idx = {p: i for i, p in enumerate(pos)}
    P = len(pos)
    c1 = np.array([p[0] for p in pos]); c2 = np.array([p[1] for p in pos])
    # adjacency-or-equal matrix
    M = np.zeros((V, V), dtype=bool)
    for v in range(V):
        M[v, closed[v]] = True
    S = ~(M[c1, :] | M[c2, :])                       # (1) robber not in N[C]
    A = np.zeros((V, V), dtype=bool)                  # A[r, x]: x in A_r (r inner)
    B = np.zeros((V, V), dtype=bool)
    u = lambda j: j % n
    v = lambda j: n + j % n
    for i in range(n):
        r = v(i)
        for x in (u(i - 2), u(i - 1), u(i + 1), u(i + 2), v(i - 1), v(i + 1)):
            B[r, x] = True
        As = (u(i - k), u(i + k)) if mult == 3 else (v(i + 2 * k), u(i + 2 * k))
        for x in As:
            A[r, x] = True
    bad = (A[:, c1].T & B[:, c2].T) | (A[:, c2].T & B[:, c1].T)   # (P, V)
    S &= ~bad
    return adj, closed, pos, idx, S


def check(n, k, mult, exact=True):
    adj, closed, pos, idx, S = build(n, k, mult)
    V = 2 * n
    P = len(pos)
    D = max(map(len, closed))
    cl = np.array([c + [c[0]] * (D - len(c)) for c in closed])
    # reply[C', r] = exists r' in N[r] with S[C', r']
    reply = S[:, cl[:, 0]].copy()
    for j in range(1, D):
        reply |= S[:, cl[:, j]]
    succ = [sorted({idx[tuple(sorted((a, b)))] for a in closed[x] for b in closed[y]}) for x, y in pos]
    Sm = max(map(len, succ))
    succ = np.array([s + [s[0]] * (Sm - len(s)) for s in succ])
    allok = reply[succ[:, 0]].copy()
    for j in range(1, Sm):
        allok &= reply[succ[:, j]]
    closure_fail = S & ~allok
    closure = not closure_fail.any()
    placement = bool(S.any(axis=1).all())
    res = {'closure': closure, 'placement': placement, 'failures': int(closure_fail.sum())}
    if exact:
        # exact cop-win table (same layered induction as jn_verify, 2 cops)
        cap = np.zeros((P, V), dtype=bool)
        for i, (x, y) in enumerate(pos):
            cap[i, x] = cap[i, y] = True
        CW = cap.copy()
        while True:
            RW = CW[:, cl[:, 0]].copy()
            for j in range(1, D):
                RW &= CW[:, cl[:, j]]
            RW |= cap
            new = cap.copy()
            for j in range(Sm):
                new |= RW[succ[:, j]]
            if np.array_equal(new, CW):
                break
            CW = new
        res['exact'] = bool(np.array_equal(S, ~CW))
        res['S_minus_exact'] = int((S & CW).sum())
        res['exact_minus_S'] = int((~CW & ~S).sum())
    if not closure:
        i, r = map(int, np.argwhere(closure_fail)[0])
        nm = lambda w: f'u{w}' if w < n else f'v{w - n}'
        res['example'] = f'cops {nm(pos[i][0])},{nm(pos[i][1])} robber {nm(r)}'
    return res


if __name__ == '__main__':
    kmin, kmax = int(sys.argv[1]), int(sys.argv[2])
    log = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'gp_robber_invariant.log'), 'a', buffering=1)
    log.write(f'=== gp_robber_invariant.py {kmin} {kmax} ({time.strftime("%Y-%m-%d %H:%M")}) ===\n')
    for k in range(kmin, kmax + 1):
        for mult in (3, 4):
            n = mult * k
            t = time.time()
            res = check(n, k, mult)
            line = f'GP({n},{k}): {res}  [{time.time() - t:.1f}s]'
            print(line, flush=True); log.write(line + '\n')
