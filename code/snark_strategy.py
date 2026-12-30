"""Strategy exploration for cops & robbers on flower snarks J_n (AJC 83(2) 2022, Problem 6.6).

Cops are distinguishable here, and cop j may be confined to a vertex set S_j. That lets us test
structural hypotheses ("cop 1 never leaves the inner n-cycle") that suggest a proof strategy.
Rules: cops place, robber places, then cops move first; every cop may move (or stay) each turn.

Vertex naming: a_i = claw centre, b_i = inner n-cycle, c_i/d_i = outer 2n-cycle
(c_0..c_{n-1}, d_0..d_{n-1}, with the twist c_{n-1}~d_0, d_{n-1}~c_0).
Exploratory and unpublished: verify independently before relying on it.
"""
import sys, itertools
import numpy as np

TYPES = 'abcd'


def flower(n):
    idx = lambda t, i: 4 * (i % n) + TYPES.index(t)
    E = []
    for i in range(n):
        E += [(idx('a', i), idx(t, i)) for t in 'bcd']
        E.append((idx('b', i), idx('b', i + 1)))
        if i < n - 1:
            E += [(idx('c', i), idx('c', i + 1)), (idx('d', i), idx('d', i + 1))]
        else:
            E += [(idx('c', i), idx('d', 0)), (idx('d', i), idx('c', 0))]
    N = 4 * n
    adj = [set() for _ in range(N)]
    for u, v in E:
        adj[u].add(v); adj[v].add(u)
    assert all(len(a) == 3 for a in adj)
    return N, adj


def name(v):
    return f'{TYPES[v % 4]}{v // 4}'


def solve(N, adj, allowed):
    """allowed: list (one per cop) of vertex sets. Returns (win, rounds) where
    rounds[conf_index, r] = number of cop moves needed to capture with optimal play
    (cops to move), or -1 if the robber escapes forever."""
    k = len(allowed)
    cl = [sorted(adj[v] | {v}) for v in range(N)]
    confs = list(itertools.product(*[sorted(s) for s in allowed]))
    cid = {c: i for i, c in enumerate(confs)}
    C = len(confs)
    maxm = 4 ** k
    moves = np.empty((C, maxm), dtype=np.int32)
    for i, c in enumerate(confs):
        ms = sorted({cid[m] for m in itertools.product(
            *[[y for y in cl[x] if y in allowed[j]] for j, x in enumerate(c)])})
        moves[i] = ms + [ms[0]] * (maxm - len(ms))
    occ = np.zeros((C, N), dtype=bool)
    for i, c in enumerate(confs):
        occ[i, list(c)] = True
    rn = np.array([cl[v] + [cl[v][0]] * (4 - len(cl[v])) for v in range(N)], dtype=np.int32)
    rounds = np.where(occ, 0, -1).astype(np.int32)
    Cw, R = occ.copy(), occ.copy()
    t = 0
    while True:
        t += 1
        R_new = occ | Cw[:, rn].all(axis=2)
        Cw_new = occ.copy()
        for s in range(0, C, 1024):
            sl = slice(s, min(C, s + 1024))
            Cw_new[sl] |= R_new[moves[sl]].any(axis=1)
        newly = Cw_new & ~Cw
        rounds[newly] = t
        if not newly.any() and (R_new == R).all():
            break
        R, Cw = R_new, Cw_new
    starts = Cw.all(axis=1)
    return confs, starts, rounds


def report(n, label, allowed):
    N, adj = flower(n)
    confs, starts, rounds = solve(N, adj, allowed)
    win = starts.any()
    line = f'J_{n:<3} {label:<38} cops win: {str(win):<5}'
    if win:
        worst = rounds.max(axis=1)              # robber picks the start that delays most
        best = worst[starts].min()
        good = [confs[i] for i in np.flatnonzero(starts & (worst == best))]
        # up to rotation: canonical type/offset pattern of optimal starts
        pats = sorted({tuple(sorted((TYPES[v % 4], (v // 4 - c[0] // 4) % n) for v in c))
                       for c in good})
        line += f' capture within {best} cop moves; {len(good)} optimal starts, e.g. ' \
                f'{[name(v) for v in good[0]]}; {len(pats)} patterns'
    print(line, flush=True)
    return win


if __name__ == '__main__':
    ns = [int(x) for x in sys.argv[1:]] or [5, 7, 9]
    for n in ns:
        N, _ = flower(n)
        V = set(range(N))
        typ = lambda ts: {v for v in V if TYPES[v % 4] in ts}
        report(n, 'free (3 cops)', [V, V, V])
        report(n, 'cop1 confined to inner cycle b', [typ('b'), V, V])
        report(n, 'cop1 confined to b + centres a', [typ('ab'), V, V])
        report(n, 'cop1 confined to outer cycle c,d', [typ('cd'), V, V])
        report(n, 'cop1 on b, cop2 on outer c,d', [typ('b'), typ('cd'), V])
        report(n, 'cop1 on ab, cop2 on acd', [typ('ab'), typ('acd'), V])
        print()


def strict(ns):
    """Stricter hypotheses: how little freedom do the cops need?"""
    for n in ns:
        N, _ = flower(n)
        V = set(range(N))
        typ = lambda ts: {v for v in V if TYPES[v % 4] in ts}
        report(n, 'free (3 cops)', [V, V, V])
        report(n, 'cop1 b, cop2 cd, cop3 free', [typ('b'), typ('cd'), V])
        report(n, 'cop1 b, cop2 cd, cop3 cd', [typ('b'), typ('cd'), typ('cd')])
        report(n, 'cop1 b, cop2 cd, cop3 ab', [typ('b'), typ('cd'), typ('ab')])
        report(n, 'cop1 b, cop2 b, cop3 free', [typ('b'), typ('b'), V])
        report(n, 'cop1 cd, cop2 cd, cop3 free', [typ('cd'), typ('cd'), V])
        print()
