"""Independent verifier for small cop numbers of generalized Petersen graphs.

Written without reference to gp_cops.py / cops_fast.py / snark_verify.py.

Algorithm: backward-induction fixpoint over (cop multiset, robber) states, vectorised
with numpy.  Cops move first after both sides place (standard Nowakowski-Winkler /
Aigner-Fromme rules; cops may stay put, robber may stay put).

  CW[c, r]  = cops (to move) at multiset c, robber at r: cops can force capture.
  RW[c, r]  = robber to move, same positions: cops can force capture.

  RW[c, r] = r in c  or  AND_{r' in N[r]} CW[c, r']
  CW[c, r] = r in c  or  OR_{c' in N[c]} RW[c', r]

Iterate from the capture set until nothing changes (least fixpoint).
m cops win iff some c has CW[c, r] for all r (robber places after the cops, then
cops move).  Usage:  python gp_verify.py [kmax]
"""
import itertools
import sys
import time

import numpy as np


def gp(n, k):
    """GP(n,k): outer u_i = i, inner v_i = n+i; u_i~u_{i+1}, u_i~v_i, v_i~v_{i+k}."""
    adj = [set() for _ in range(2 * n)]

    def add(a, b):
        if a != b:
            adj[a].add(b)
            adj[b].add(a)

    for i in range(n):
        add(i, (i + 1) % n)
        add(i, n + i)
        add(n + i, n + (i + k) % n)
    return [sorted(s) for s in adj]


def cycle(n):
    return [sorted({(i - 1) % n, (i + 1) % n}) for i in range(n)]


def cops_win(adj, m):
    """Return True iff m cops capture the robber on graph adj (list of neighbour lists)."""
    V = len(adj)
    closed = [[v] + list(adj[v]) for v in range(V)]
    pos = list(itertools.combinations_with_replacement(range(V), m))
    index = {p: i for i, p in enumerate(pos)}
    P = len(pos)

    # capture mask: robber on a cop
    cap = np.zeros((P, V), dtype=bool)
    for i, p in enumerate(pos):
        cap[i, list(p)] = True

    # robber closed neighbourhoods, padded by repeating v itself
    D = max(len(c) for c in closed)
    rnb = np.array([c + [c[0]] * (D - len(c)) for c in closed], dtype=np.int64)  # (V, D)

    # cop-move successors: each cop independently moves within its closed nbhd
    succ_lists = []
    for p in pos:
        s = {tuple(sorted(t)) for t in itertools.product(*(closed[x] for x in p))}
        succ_lists.append([index[t] for t in s])
    S = max(len(s) for s in succ_lists)
    succ = np.array([s + [s[0]] * (S - len(s)) for s in succ_lists], dtype=np.int64)  # (P, S)

    CW = cap.copy()
    it = 0
    while True:
        it += 1
        RW = cap.copy()
        allnb = np.ones((P, V), dtype=bool)
        for j in range(D):
            allnb &= CW[:, rnb[:, j]]
        RW |= allnb
        new = cap.copy()
        for j in range(S):
            new |= RW[succ[:, j], :]
        if np.array_equal(new, CW):
            break
        CW = new
    return bool(CW.all(axis=1).any()), it


def cop_number_upto(adj, mmax):
    for m in range(1, mmax + 1):
        if cops_win(adj, m)[0]:
            return m
    return None  # > mmax


def main():
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    out = open("gp_verify.log", "w", buffering=1)

    def log(s):
        print(s, flush=True)
        out.write(s + "\n")

    log("gp_verify.py: independent backward-induction fixpoint solver")
    # ---- sanity checks ----
    checks = []
    for n in (3, 4, 5, 8):
        exp = 1 if n == 3 else 2
        checks.append((f"C_{n}", cycle(n), 3, exp))
    checks.append(("Petersen GP(5,2)", gp(5, 2), 3, 3))
    checks.append(("prism GP(6,1)", gp(6, 1), 3, 2))
    checks.append(("Dodecahedron GP(10,2)", gp(10, 2), 3, 3))  # known c = 3
    checks.append(("K4 (prism-free test)", [[1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2]], 3, 1))
    ok_all = True
    for name, g, mm, exp in checks:
        got = cop_number_upto(g, mm)
        ok = got == exp
        ok_all &= ok
        log(f"sanity {name}: cop number {got} (expected {exp}) {'OK' if ok else 'MISMATCH'}")
    # Ball et al.: c(GP(n,k)) <= 4; spot-check 3 cops suffice on small GP's (implies <= 4)
    for n, k in [(7, 2), (7, 3), (8, 3), (9, 2), (9, 4)]:
        t = time.time()
        w3, _ = cops_win(gp(n, k), 3)
        log(f"sanity GP({n},{k}): 3 cops win? {w3}  (consistent with Ball et al. <= 4)  [{time.time()-t:.1f}s]")
        ok_all &= w3
    log(f"sanity all OK: {ok_all}")

    # ---- main runs ----
    for k in range(2, kmax + 1):
        for mult in (3, 4):
            n = mult * k
            g = gp(n, k)
            t = time.time()
            w1, _ = cops_win(g, 1)
            w2, it = cops_win(g, 2)
            log(f"GP({n},{k}) [{2*n} vertices]: 1 cop wins? {w1}  2 cops win? {w2}  "
                f"(fixpoint iters {it})  [{time.time()-t:.1f}s]")
    out.close()


if __name__ == "__main__":
    main()
