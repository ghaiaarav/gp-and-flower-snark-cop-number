"""Mechanical check of the hand proof in research/gp_robber_proof.md.

1. replay: implements EXACTLY the robber reply rule used in the proof (no search) and checks,
   for every (C, r) in S and every cop move C -> C', that the prescribed reply r' is legal
   (r' in N[r]) and lands in S. Also checks the placement lemma's choice.
2. facts: checks each index fact F1..F12 of the write-up for k = 2..60 and reports the least
   k from which it holds for all larger k (in that range).

Usage: python gp_robber_replay.py
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from jn_verify import gp  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))


class G:
    def __init__(self, mult, k):
        self.mult, self.k, self.n = mult, k, mult * k
        n = self.n
        adj = gp(n, k)
        self.N = [frozenset(adj[x]) | {x} for x in range(2 * n)]

    def u(self, j):
        return j % self.n

    def v(self, j):
        return self.n + j % self.n

    def is_inner(self, x):
        return x >= self.n

    def idx(self, x):
        return x % self.n

    def A(self, i):
        k = self.k
        if self.mult == 3:
            return {self.u(i - k), self.u(i + k)}
        return {self.v(i + 2 * k), self.u(i + 2 * k)}

    def B(self, i):
        return {self.u(i - 2), self.u(i - 1), self.u(i + 1), self.u(i + 2), self.v(i - 1), self.v(i + 1)}

    def dominated(self, y, C):
        return any(y in self.N[c] for c in C)

    def in_S(self, C, r):
        c1, c2 = C
        if r in self.N[c1] or r in self.N[c2]:
            return False
        if self.is_inner(r):
            i = self.idx(r)
            A, B = self.A(i), self.B(i)
            if (c1 in A and c2 in B) or (c2 in A and c1 in B):
                return False
        return True

    # ---- the reply rule, exactly as written in the proof ----
    def reply(self, C, r):
        n, k = self.n, self.k
        i = self.idx(r)
        if not self.is_inner(r):                      # outer case
            for y in (self.u(i), self.u(i - 1), self.u(i + 1)):
                if not self.dominated(y, C):
                    return y, 'O1'
            return self.v(i), 'O2'
        ui = self.u(i)                                # inner case
        if not self.dominated(ui, C):
            return ui, 'I1'
        t_plus, t_minus = self.v(i + k), self.v(i - k)
        if self.mult == 4:
            for t in (t_plus, t_minus):
                if not self.dominated(t, C):
                    return t, 'I2-4k'
            raise AssertionError('4k: both inner neighbours dominated')
        # 3k
        c1, c2 = C
        if c1 == ui or c2 == ui:
            Y = c2 if c1 == ui else c1
            for t in (t_plus, t_minus):
                if not self.dominated(t, C) and Y not in self.B(self.idx(t)):
                    return t, 'I2b-3k'
            raise AssertionError('3k, X\'=u_i: no admissible t')
        for t in (t_plus, t_minus):
            if not self.dominated(t, C):
                return t, 'I2a-3k'
        raise AssertionError('3k: both inner neighbours dominated')


def replay(mult, k):
    g = G(mult, k)
    V = 2 * g.n
    cases = {}
    for C in itertools.combinations_with_replacement(range(V), 2):
        for r in range(V):
            if not g.in_S(C, r):
                continue
            for c1n in g.N[C[0]]:
                for c2n in g.N[C[1]]:
                    Cn = (c1n, c2n)
                    try:
                        rn, tag = g.reply(Cn, r)
                    except AssertionError as e:
                        return False, f'fail: cops {C}->{Cn}, robber {r}: {e}'
                    assert rn in g.N[r], 'illegal robber move'
                    if not g.in_S(Cn, rn):
                        return False, f'fail: cops {C}->{Cn}, robber {r}->{rn} ({tag})'
                    cases[tag] = cases.get(tag, 0) + 1
    # placement: some outer vertex outside N[C]
    for C in itertools.combinations_with_replacement(range(V), 2):
        if not any(g.in_S(C, g.u(j)) for j in range(g.n)):
            return False, f'placement fails for {C}'
    return True, cases


# ---- index facts (stated for i = 0 by rotation symmetry) ----
def facts(mult, k):
    g = G(mult, k)
    n = g.n
    u, v = g.u, g.v
    Nv0 = g.N[v(0)]
    f = {}
    f['F1 v_{±1} not in N[v_0]'] = v(1) not in Nv0 and v(-1) not in Nv0
    f['F2 N[u_-1] ∩ N[u_1] = {u_0}'] = (g.N[u(-1)] & g.N[u(1)]) == {u(0)}
    f['F3 u_1,u_-1,u_-2,v_-1 not in A_0'] = not ({u(1), u(-1), u(-2), v(-1), u(2), v(1)} & g.A(0))
    f['F4 u_e (|e|<=1) not in N[v_k] ∪ N[v_-k]'] = all(u(e) not in g.N[v(k)] and u(e) not in g.N[v(-k)] for e in (-1, 0, 1))
    if mult == 3:
        T = {v(0), v(k), v(-k)}
        NT = set().union(*(g.N[t] for t in T))
        f['F5(3k) N[T] − N[v_0] = A_0'] = (NT - Nv0) == g.A(0)
        f['F6(3k) N[v_k] ∩ N[v_-k] = T'] = (g.N[v(k)] & g.N[v(-k)]) == T
    else:
        w = v(2 * k)
        f['F5(4k) N[w] − N[v_0] = A_0'] = (g.N[w] - Nv0) == g.A(0)
        f['F6(4k) N[v_k] ∩ N[v_-k] = {v_0, w}'] = (g.N[v(k)] & g.N[v(-k)]) == {v(0), w}
    f['F7 u_e (|e|<=1) not in B_{±k}'] = all(u(e) not in g.B(k) and u(e) not in g.B(-k) for e in (-1, 0, 1))
    f['F8 u_e in A_{±k} iff (3k and e=0)'] = all(
        ((u(e) in g.A(s)) == (mult == 3 and e == 0)) for e in (-1, 0, 1) for s in (k, -k))
    if mult == 3:
        f['F9(3k) B_k ∩ B_-k = ∅'] = not (g.B(k) & g.B(-k))
        f['F10(3k) u_k not in B_-k, u_-k not in B_k'] = u(k) not in g.B(-k) and u(-k) not in g.B(k)
    f['F11 placement: n > 6'] = n > 6
    return f


if __name__ == '__main__':
    sys.stdout.reconfigure(encoding='utf-8')
    out = open(os.path.join(HERE, 'gp_robber_replay.log'), 'w', buffering=1, encoding='utf-8')

    def log(s):
        print(s, flush=True); out.write(s + '\n')
    log('== replay of the proof\'s reply rule ==')
    for mult in (3, 4):
        for k in range(2, 31):
            ok, info = replay(mult, k)
            log(f'GP({mult*k},{k}): {"OK" if ok else "FAIL"}  {info}')
    log('== index facts: least k0 such that the fact holds for all k0 <= k <= 60 ==')
    for mult in (3, 4):
        table = {k: facts(mult, k) for k in range(2, 61)}
        for name in table[60]:
            good = [k for k in range(2, 61) if table[k][name]]
            k0 = next(k for k in range(2, 61) if all(table[j][name] for j in range(k, 61)))
            log(f'  GP({mult}k,k)  {name:<45} holds for all k >= {k0}'
                + ('' if set(range(k0, 61)) == set(good) else f'   (also at k = {sorted(set(good) - set(range(k0, 61)))})'))
