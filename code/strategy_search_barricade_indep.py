"""Independent re-check of the rolling-barricade strategy (strategies/uniform_barricade.py).

Shares no code with strategy_checker.py or the strategy file: the graph comes from
jn_verify.flower (a_i = i, b_i = n+i, c_i = 2n+i, d_i = 3n+i), the rules are re-implemented
below, and the game tree is solved by retrograde analysis (least fixpoint) over all reachable
(cops, robber, f, front) states, with the robber free to start anywhere and to make any move.

Usage: python strategy_search_barricade_indep.py 3 5 7 ... (odd n)
"""
import os
import sys
from collections import deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from jn_verify import flower  # noqa: E402


def run(n):
    adj = flower(n)
    N = [set(adj[v]) | {v} for v in range(len(adj))]
    A, B = (lambda i: i), (lambda i: n + i)

    def cop_turn(cops, r, f, front):
        """Rules in words: capture if adjacent; else walker steps a_j->b_j, b_j->b_{j+1}
        (j<=f), b_{f+1}->a_{f+1}; on reaching a_{f+1} it becomes the front wall."""
        for k in range(3):
            if r in N[cops[k]]:
                new = list(cops); new[k] = r
                return tuple(new), f, front, True
        w = 3 - front
        x = cops[w]
        if x < n:                       # on a_j
            y = B(x)
        elif x < 2 * n:                 # on b_j
            j = x - n
            y = B(j + 1) if j < f + 1 else A(f + 1)
        else:
            raise AssertionError('walker left its route')
        new = list(cops); new[w] = y
        assert y in N[x], 'illegal cop move'
        if y == A(f + 1):
            return tuple(new), f + 1, w, False
        return tuple(new), f, front, False

    start = (A(0), A(0), A(0))
    roots = [(start, r, 0, 1) for r in range(4 * n) if r not in start]
    succ, seen, q = {}, set(roots), deque(roots)
    while q:
        s = q.popleft()
        cops, r, f, front = s
        new, f2, fr2, caught = cop_turn(cops, r, f, front)
        nxt = [] if caught else [(new, r2, f2, fr2) for r2 in N[r] if r2 not in new]
        succ[s] = nxt
        for t in nxt:
            if t not in seen:
                seen.add(t); q.append(t)
    # retrograde: rounds-to-capture by least fixpoint
    pred = {}
    for s, ts in succ.items():
        for t in ts:
            pred.setdefault(t, []).append(s)
    left = {s: len(ts) for s, ts in succ.items()}
    val = {s: 1 for s, ts in succ.items() if not ts}
    q = deque(val)
    while q:
        t = q.popleft()
        for s in pred.get(t, []):
            left[s] -= 1
            if left[s] == 0:
                val[s] = 1 + max(val[u] for u in succ[s]); q.append(s)
    lost = [s for s in roots if s not in val]
    return (not lost), (max(val[s] for s in roots) if not lost else None), len(succ)


if __name__ == '__main__':
    log = open(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                            'strategy_search_barricade_indep.log'), 'w', buffering=1)
    for n in map(int, sys.argv[1:]):
        ok, t, S = run(n)
        line = f'J_{n}: {"WIN" if ok else "ESCAPE"}; worst-case capture {t} cop moves; 4n-4 = {4*n-4}; {S} states'
        print(line, flush=True); log.write(line + '\n')
