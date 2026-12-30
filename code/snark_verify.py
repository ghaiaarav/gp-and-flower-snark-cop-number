"""Independent verification solver for cops & robbers (pure Python, no numpy).

Written separately from cops_fast.py / snark_strategy.py, so that the computational claims in the
paper rest on two different implementations:
  * the graph is built from a different description (the outer 2n-cycle listed as one sequence),
    and is checked to be isomorphic to cops_fast.flower(n);
  * the algorithm is queue-based retrograde analysis with move counters (classic endgame-table
    style), not a fixpoint iteration over boolean arrays;
  * it computes exact capture times, which are compared with snark_strategy.py.
Rules: cops place, then robber places, then cops move first; each piece may stay or move to a
neighbour; cops win if a cop and the robber share a vertex.
"""
import sys, itertools, time
from collections import deque


def flower_snark(n):
    """J_n from the description: claws (a_i; b_i, c_i, d_i); inner cycle b_0..b_{n-1};
    outer cycle c_0 c_1 .. c_{n-1} d_0 d_1 .. d_{n-1} (back to c_0)."""
    a = lambda i: ('a', i % n); b = lambda i: ('b', i % n)
    outer = [('c', i) for i in range(n)] + [('d', i) for i in range(n)]
    edges = []
    for i in range(n):
        edges += [(a(i), b(i)), (a(i), ('c', i)), (a(i), ('d', i)), (b(i), b(i + 1))]
    for j in range(2 * n):
        edges.append((outer[j], outer[(j + 1) % (2 * n)]))
    verts = sorted({v for e in edges for v in e})
    ix = {v: k for k, v in enumerate(verts)}
    adj = [set() for _ in verts]
    for u, v in edges:
        adj[ix[u]].add(ix[v]); adj[ix[v]].add(ix[u])
    return verts, adj


def solve(adj, k, tables=False):
    """Return (cop_number_ok, best_capture_time) for k cops.
    With tables=True also return (confs, cid, nxt, dc, dr) for building strategies."""
    N = len(adj)
    cl = [tuple(sorted(adj[v] | {v})) for v in range(N)]
    confs = list(itertools.combinations_with_replacement(range(N), k))
    cid = {c: i for i, c in enumerate(confs)}
    nxt = [sorted({cid[tuple(sorted(m))] for m in itertools.product(*(cl[x] for x in c))})
           for c in confs]                       # cop moves are reversible, so this is also prev
    C = len(confs)
    INF = -1
    dc = [[INF] * N for _ in range(C)]           # cops to move: cop moves until capture
    dr = [[INF] * N for _ in range(C)]           # robber to move
    cnt = [[len(cl[r]) for r in range(N)] for _ in range(C)]
    q = deque()
    for i, c in enumerate(confs):
        for r in set(c):
            dc[i][r] = 0; dr[i][r] = 0
            q.append((0, i, r)); q.append((1, i, r))
    while q:
        turn, i, r = q.popleft()
        if turn == 1:                            # robber-to-move state is a cop win
            d = dr[i][r] + 1
            for j in nxt[i]:                     # predecessor: cops to move at conf j
                if dc[j][r] == INF:
                    dc[j][r] = d; q.append((0, j, r))
        else:                                    # cops-to-move state is a cop win
            for r2 in cl[r]:                     # predecessor: robber moved r2 -> r
                if dr[i][r2] == INF:
                    cnt[i][r2] -= 1
                    if cnt[i][r2] == 0:
                        dr[i][r2] = max(dc[i][x] for x in cl[r2]); q.append((1, i, r2))
    best = None
    for i in range(C):
        row = dc[i]
        if INF not in row:
            t = max(row)
            best = t if best is None else min(best, t)
    if tables:
        return best is not None, best, (confs, cid, nxt, dc, dr)
    return best is not None, best


def petersen():
    adj = [set() for _ in range(10)]
    for i in range(5):
        for u, v in ((i, (i + 1) % 5), (i, i + 5), (i + 5, (i + 2) % 5 + 5)):
            adj[u].add(v); adj[v].add(u)
    return adj


def cycle(m):
    return [{(i - 1) % m, (i + 1) % m} for i in range(m)]


if __name__ == '__main__':
    # sanity checks on graphs with known cop numbers
    assert solve(cycle(5), 1)[0] is False and solve(cycle(5), 2)[0] is True
    assert solve(petersen(), 2)[0] is False and solve(petersen(), 3)[0] is True
    print('validation: C5 c=2, Petersen c=3  OK', flush=True)
    try:
        import networkx as nx
        from cops_fast import flower as flower_other
    except ImportError:
        nx = None
    for n in map(int, sys.argv[1:]):
        t0 = time.time()
        verts, adj = flower_snark(n)
        assert len(adj) == 4 * n and all(len(a) == 3 for a in adj)
        if nx is not None:
            G = nx.Graph([(u, v) for u in range(len(adj)) for v in adj[u]])
            iso = nx.is_isomorphic(G, flower_other(n))
            girth = nx.girth(G)
        else:
            iso, girth = 'n/a', 'n/a'
        w2, _ = solve(adj, 2)
        w3, t3 = solve(adj, 3)
        print(f'J_{n}: isomorphic to cops_fast.flower: {iso}; girth {girth}; '
              f'2 cops win: {w2}; 3 cops win: {w3}; 3-cop capture time: {t3} cop moves  '
              f'[{time.time() - t0:.0f}s]', flush=True)
