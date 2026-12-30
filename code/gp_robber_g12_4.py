"""Explicit robber certificate for GP(12,4) (the one small case not covered by the uniform proof).

S_12 = {(C, r): no cop in N[r], and if r = v_i then {cop offsets relative to i} is not one of
        the forbidden pairs P below}. The forbidden pairs are read off from the exact solver
(gp_robber_explore.table), printed, and then S_12 is re-checked from scratch with plain Python:
closure (every cop move has a robber reply staying in S_12) and placement.
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from jn_verify import gp  # noqa: E402
from gp_robber_explore import table  # noqa: E402

n, k = 12, 4
adj = gp(n, k)
N = [set(adj[x]) | {x} for x in range(2 * n)]
V = 2 * n


def off(x, i):
    """offset label of vertex x relative to index i, e.g. 'u+1', 'v-6' (offsets in -5..6)."""
    o = (x % n - i) % n
    if o > n // 2:
        o -= n
    return ('u' if x < n else 'v') + f'{o:+d}'


# forbidden pairs from the exact solver, for the robber on v_0 (rotation-invariant)
pos, idx, CW = table(adj)
forb = set()
for p, (x, y) in enumerate(pos):
    if CW[p, n] and n not in N[x] and n not in N[y]:
        forb.add(frozenset([off(x, 0), off(y, 0)]) if x != y else frozenset([off(x, 0)]))
# sanity: no extra losses with robber on the outer cycle
assert not any(CW[p, 0] and 0 not in N[x] and 0 not in N[y] for p, (x, y) in enumerate(pos))


def in_S(C, r):
    if any(r in N[c] for c in C):
        return False
    if r >= n:
        i = r - n
        lab = frozenset(off(c, i) for c in C)
        if lab in forb:
            return False
    return True


closure = True
for C in itertools.combinations_with_replacement(range(V), 2):
    for r in range(V):
        if not in_S(C, r):
            continue
        for a in N[C[0]]:
            for b in N[C[1]]:
                if not any(in_S((a, b), r2) for r2 in N[r]):
                    closure = False
placement = all(any(in_S(C, r) for r in range(V)) for C in itertools.combinations_with_replacement(range(V), 2))

lines = [f'GP(12,4) certificate: robber on v_i is in danger iff the two cops sit at these offsets from i '
         f'({len(forb)} unordered pairs; robber on u_i: only the adjacency rule):']
for p in sorted(sorted(s) for s in forb):
    lines.append('   {' + ', '.join(p) + '}')
lines.append(f'closure: {closure}   placement: {placement}')
out = '\n'.join(lines)
print(out)
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'gp_robber_g12_4.log'), 'w').write(out + '\n')
