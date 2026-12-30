"""Structural facts about J_n used in the paper: cubic, girth, diameter, c(J_3)."""
import itertools, os
from collections import deque

def flower(n):
    V = [(x, i) for x in "abcd" for i in range(n)]
    idx = {v: k for k, v in enumerate(V)}
    E = set()
    def add(u, v): E.add(frozenset((idx[u], idx[v])))
    for i in range(n):
        j = (i + 1) % n
        add(("a", i), ("b", i)); add(("a", i), ("c", i)); add(("a", i), ("d", i))
        add(("b", i), ("b", j))
    for i in range(n - 1):
        add(("c", i), ("c", i + 1)); add(("d", i), ("d", i + 1))
    add(("c", n - 1), ("d", 0)); add(("d", n - 1), ("c", 0))
    adj = [set() for _ in V]
    for e in E:
        u, v = tuple(e); adj[u].add(v); adj[v].add(u)
    return V, adj

def bfs(adj, s):
    d = [-1] * len(adj); d[s] = 0; q = deque([s])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if d[w] < 0: d[w] = d[u] + 1; q.append(w)
    return d

def girth(adj):
    best = 10**9
    for s in range(len(adj)):
        d = [-1] * len(adj); par = [-1] * len(adj); d[s] = 0; q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if d[w] < 0: d[w] = d[u] + 1; par[w] = u; q.append(w)
                elif par[u] != w: best = min(best, d[u] + d[w] + 1)
    return best

def cop_win(adj, k):
    """Brute-force: do k cops (cops move first, then robber places? no: cops place, robber places, cops move) win?"""
    N = len(adj); cl = [adj[v] | {v} for v in range(N)]
    cops = list(itertools.combinations_with_replacement(range(N), k))
    # win[(C, r)] = cops to move and win
    win = set((C, r) for C in cops for r in range(N) if r in C)
    changed = True
    while changed:
        changed = False
        for C in cops:
            moves = [tuple(sorted(m)) for m in itertools.product(*(cl[c] for c in C))]
            for r in range(N):
                if (C, r) in win: continue
                for M in moves:
                    if r in M or all(r2 in M or (M, r2) in win for r2 in cl[r]):
                        win.add((C, r)); changed = True; break
    return any(all((C, r) in win for r in range(N) if r not in C) for C in cops)

out = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "structural_checks.log"), "w")
def p(*a): print(*a); print(*a, file=out)
for n in range(3, 42, 2):
    V, adj = flower(n)
    degs = {len(a) for a in adj}
    diam = max(max(bfs(adj, s)) for s in range(len(adj)))
    p(f"J_{n}: |V|={len(V)} degrees={degs} girth={girth(adj)} diameter={diam}")
V, adj = flower(3)
p(f"J_3: 1 cop wins? {cop_win(adj,1)}  2 cops win? {cop_win(adj,2)}")
V, adj = flower(5)
p(f"J_5: 2 cops win? {cop_win(adj,2)}")
