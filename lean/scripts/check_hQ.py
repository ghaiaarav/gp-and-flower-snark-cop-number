"""Sanity-check the hypothesis hQ used in lean/Flower/LowerBound.lean:
for c != r, the closed neighbourhood N[c] contains at most one neighbour of r."""
from find_starts import flower_adj
for n in range(3, 30):
    adj = flower_adj(n); N = 4 * n; ok = True
    for r in range(N):
        for c in range(N):
            if c == r: continue
            hit = [x for x in adj[r] if x == c or x in adj[c]]
            if len(hit) > 1: ok = False
    print(n, "hQ holds" if ok else "hQ FAILS")
