"""Vectorized exact solver for the k-cop game (cops place, robber places, cops move first;
cops win iff they can force capture). Retrograde fixpoint over (cop multiset, robber vertex).
Used for Morris-Runte-Skelton (AJC 83(2) 2022) Problem 6.6: cop number of flower snarks J_n.
Validation: Petersen graph c=3, C5 c=2, dodecahedron c=3, and agreement with flowercops.py."""
import sys, itertools
import numpy as np
import networkx as nx


def flower(n):
    """J_n: claws (a_i; b_i,c_i,d_i); b's form C_n; c's and d's form one 2n-cycle (Isaacs)."""
    G = nx.Graph()
    for i in range(n):
        j = (i + 1) % n
        G.add_edges_from([(('a', i), ('b', i)), (('a', i), ('c', i)), (('a', i), ('d', i)),
                          (('b', i), ('b', j))])
        if i < n - 1:
            G.add_edges_from([(('c', i), ('c', j)), (('d', i), ('d', j))])
        else:
            G.add_edges_from([(('c', i), ('d', 0)), (('d', i), ('c', 0))])
    return nx.convert_node_labels_to_integers(G)


def cops_win(G, k):
    n = G.number_of_nodes()
    cl = [sorted(set(G[v]) | {v}) for v in range(n)]
    confs = list(itertools.combinations_with_replacement(range(n), k))
    cid = {c: i for i, c in enumerate(confs)}
    C = len(confs)
    maxdeg = max(len(x) for x in cl)
    moves = np.empty((C, maxdeg ** k), dtype=np.int32)
    for i, c in enumerate(confs):
        ms = sorted({cid[tuple(sorted(m))] for m in itertools.product(*[cl[x] for x in c])})
        ms += [ms[0]] * (maxdeg ** k - len(ms))      # pad with duplicates (harmless for any())
        moves[i] = ms
    occupied = np.zeros((C, n), dtype=bool)
    for i, c in enumerate(confs):
        occupied[i, list(c)] = True
    rob_nbrs = np.full((n, maxdeg), -1, dtype=np.int32)
    for v in range(n):
        rob_nbrs[v, :len(cl[v])] = cl[v]
        rob_nbrs[v, len(cl[v]):] = cl[v][0]
    # R[i, r]: robber to move at r, cops at confs[i]; True = cops win
    # Cw[i, r]: cops to move; True = cops win
    Cw = occupied.copy()
    R = occupied.copy()
    while True:
        R_new = occupied | Cw[:, rob_nbrs].all(axis=2)          # every robber move loses
        Cw_new = occupied.copy()
        for start in range(0, C, 2048):                          # chunk to bound memory
            sl = slice(start, min(C, start + 2048))
            Cw_new[sl] |= R_new[moves[sl]].any(axis=1)
        if (R_new == R).all() and (Cw_new == Cw).all():
            break
        R, Cw = R_new, Cw_new
    return bool(Cw.all(axis=1).any())


def cop_number(G, kmax=4):
    for k in range(1, kmax + 1):
        if cops_win(G, k):
            return k
    return None


if __name__ == '__main__':
    checks = [('Petersen', nx.petersen_graph(), 3), ('C5', nx.cycle_graph(5), 2),
              ('dodecahedron', nx.dodecahedral_graph(), 3), ('K4', nx.complete_graph(4), 1)]
    for name, G, want in checks:
        got = cop_number(G)
        print(f'validation {name}: c={got} (expected {want})', flush=True)
        assert got == want
    for n in map(int, sys.argv[1:]):
        G = flower(n)
        assert all(d == 3 for _, d in G.degree()) and G.number_of_nodes() == 4 * n
        print(f'J_{n} ({4*n} vertices, girth {nx.girth(G)}): 2 cops win? {cops_win(G, 2)}; '
              f'3 cops win? {cops_win(G, 3)}', flush=True)
