"""3-cop capture time on J_n via the cops_fast fixpoint, counting iterations.
After t iterations, Cw[i, r] holds iff the cops at confs[i], to move, capture the robber at r
within t cop moves. The capture time is the least t at which some cop start beats every robber start.
This shares the graph and solver with cops_fast.py, so it is NOT independent; see jn_verify.py."""
import sys, time, itertools, os
import numpy as np
from cops_fast import flower

def capture_time(G, k=3, tmax=200):
    n = G.number_of_nodes()
    cl = [sorted(set(G[v]) | {v}) for v in range(n)]
    confs = list(itertools.combinations_with_replacement(range(n), k))
    cid = {c: i for i, c in enumerate(confs)}
    C = len(confs); maxdeg = max(len(x) for x in cl)
    moves = np.empty((C, maxdeg ** k), dtype=np.int32)
    for i, c in enumerate(confs):
        ms = sorted({cid[tuple(sorted(m))] for m in itertools.product(*[cl[x] for x in c])})
        ms += [ms[0]] * (maxdeg ** k - len(ms)); moves[i] = ms
    occ = np.zeros((C, n), dtype=bool)
    for i, c in enumerate(confs): occ[i, list(c)] = True
    rn = np.array([cl[v] + [cl[v][0]] * (maxdeg - len(cl[v])) for v in range(n)], dtype=np.int32)
    Cw = occ.copy()
    for t in range(1, tmax + 1):
        R = occ | Cw[:, rn].all(axis=2)
        new = occ.copy()
        for s in range(0, C, 2048):
            sl = slice(s, min(C, s + 2048)); new[sl] |= R[moves[sl]].any(axis=1)
        if new.all(axis=1).any(): return t
        if (new == Cw).all(): return None
        Cw = new

if __name__ == '__main__':
    log = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'snark_capture.log'), 'a')
    for n in map(int, sys.argv[1:]):
        t0 = time.time(); ct = capture_time(flower(n))
        line = f'J_{n}: 3-cop capture time {ct} cop moves  [{time.time()-t0:.0f}s]'
        print(line, flush=True); print(line, file=log, flush=True)
