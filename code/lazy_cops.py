"""Lazy cops and robbers on J_n: on each cop turn at most one cop moves.
Same retrograde fixpoint as cops_fast.py, with lazy cop moves."""
import sys, time, itertools, os
import numpy as np
import networkx as nx
from cops_fast import flower

def lazy_win(G, k):
    n = G.number_of_nodes()
    cl = [sorted(set(G[v]) | {v}) for v in range(n)]
    confs = list(itertools.combinations_with_replacement(range(n), k))
    cid = {c: i for i, c in enumerate(confs)}
    C = len(confs); maxdeg = max(len(x) for x in cl); W = k * maxdeg
    moves = np.empty((C, W), dtype=np.int32)
    for i, c in enumerate(confs):
        ms = {cid[tuple(sorted(c[:j] + (w,) + c[j + 1:]))] for j in range(k) for w in cl[c[j]]}
        ms = sorted(ms); ms += [ms[0]] * (W - len(ms)); moves[i] = ms
    occ = np.zeros((C, n), dtype=bool)
    for i, c in enumerate(confs): occ[i, list(c)] = True
    rn = np.array([cl[v] + [cl[v][0]] * (maxdeg - len(cl[v])) for v in range(n)], dtype=np.int32)
    Cw = occ.copy()
    while True:
        R = occ | Cw[:, rn].all(axis=2)
        new = occ.copy()
        for s in range(0, C, 4096):
            sl = slice(s, min(C, s + 4096)); new[sl] |= R[moves[sl]].any(axis=1)
        if (new == Cw).all(): break
        Cw = new
    return bool(Cw.all(axis=1).any())

def lazy_number(G, kmax=5):
    for k in range(1, kmax + 1):
        if lazy_win(G, k): return k
    return None

if __name__ == '__main__':
    # validation: lazy cop number of Petersen is 3 (Offner–Ojakian), C_n is 2, K4 is 1
    for name, G, want in [('C5', nx.cycle_graph(5), 2), ('K4', nx.complete_graph(4), 1),
                          ('Petersen', nx.petersen_graph(), 3)]:
        got = lazy_number(G); print(f'validation {name}: lazy c={got} (expected {want})', flush=True)
        assert got == want
    log = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lazy_cops.log'), 'a')
    for n in map(int, sys.argv[1:]):
        t0 = time.time(); G = flower(n)
        res = {k: lazy_win(G, k) for k in (2, 3, 4)}
        line = f'J_{n}: lazy 2 cops win? {res[2]}; 3? {res[3]}; 4? {res[4]}  [{time.time()-t0:.0f}s]'
        print(line, flush=True); print(line, file=log, flush=True)
