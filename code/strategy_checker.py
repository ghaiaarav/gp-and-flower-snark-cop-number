"""Strategy checker for cops & robbers on flower snarks J_n.

You write a cop strategy as a small Python file (see code/strategies/). The checker plays it
against EVERY possible robber: every start vertex and every reply at every turn. It reports:
  * WIN    - the strategy catches every robber; prints the worst-case capture time;
  * ESCAPE - some robber survives forever; prints an explicit escape line (start, moves, and the
             loop the robber repeats) so you can see exactly where the idea breaks;
  * ILLEGAL - the strategy tried an illegal move (a cop moving more than one step);
  * INVARIANT VIOLATED - an optional invariant you declared fails in some reachable position.

A strategy file defines:
    def start(G):                      -> list of cop vertices, e.g. [('b',0), ('c',0), ('a',3)]
    def move(G, cops, robber, memory): -> (new_cops, new_memory)
    invariant(G, cops, robber, memory) (optional) -> True/False, checked at every cops' turn
`memory` starts as None and can be anything hashable (e.g. a phase number), so strategies can
have phases. The strategy sees the robber's position (perfect information), as in the real game.

Vertices are tuples (type, index) with type in 'abcd' and 0 <= index < n:
  a_i = claw centre; b_i = inner n-cycle; c_i, d_i = outer 2n-cycle
  (c_0 .. c_{n-1} d_0 .. d_{n-1} back to c_0; the twist edges are c_{n-1}-d_0 and d_{n-1}-c_0).

Usage:  python code/strategy_checker.py code/strategies/greedy_chase.py 5 7 9 11
"""
import sys, importlib.util
from collections import deque


class Snark:
    """J_n with helpers that strategies can use."""

    def __init__(self, n):
        self.n = n
        self.V = [(t, i) for i in range(n) for t in 'abcd']
        nb = {v: set() for v in self.V}

        def edge(u, v):
            nb[u].add(v); nb[v].add(u)
        for i in range(n):
            j = (i + 1) % n
            for t in 'bcd':
                edge(('a', i), (t, i))
            edge(('b', i), ('b', j))
            if i < n - 1:
                edge(('c', i), ('c', j)); edge(('d', i), ('d', j))
            else:
                edge(('c', i), ('d', 0)); edge(('d', i), ('c', 0))
        self.nbrs = {v: sorted(s) for v, s in nb.items()}
        self.closed = {v: sorted(s | {v}) for v, s in nb.items()}
        self._dist = {v: self._bfs(v) for v in self.V}

    def _bfs(self, s):
        d = {s: 0}; q = deque([s])
        while q:
            x = q.popleft()
            for y in self.nbrs[x]:
                if y not in d:
                    d[y] = d[x] + 1; q.append(y)
        return d

    def dist(self, u, v):
        return self._dist[u][v]

    def index(self, v):
        """The 'piece' index i of vertex (t, i)."""
        return v[1]

    def index_dist(self, i, j):
        """Distance between indices i and j around the n-cycle."""
        d = abs(i - j) % self.n
        return min(d, self.n - d)

    def step_toward(self, u, target, allowed=None):
        """A neighbour of u (or u itself) on a shortest path to target, optionally restricted to
        the vertex set `allowed` (distance then measured inside the full graph). Deterministic."""
        opts = [w for w in self.closed[u] if allowed is None or w in allowed]
        return min(opts, key=lambda w: (self.dist(w, target), w))


def load(path):
    spec = importlib.util.spec_from_file_location('strategy', path)
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
    return m


def fmt(v):
    return f'{v[0]}{v[1]}'


def check(strategy, n, max_states=3_000_000, verbose=True):
    G = Snark(n)
    start = tuple(strategy.start(G))
    for v in start:
        assert v in G.closed, f'start(): {v} is not a vertex of J_{n}'
    inv = getattr(strategy, 'invariant', None)
    cache = {}

    def cop_move(cops, r, mem):
        key = (cops, r, mem)
        if key not in cache:
            new, mem2 = strategy.move(G, list(cops), r, mem)
            new = tuple(new)
            if len(new) != len(cops) or any(w not in G.closed[c] for c, w in zip(cops, new)):
                raise IllegalMove(cops, r, mem, new)
            cache[key] = (new, mem2)
        return cache[key]

    # state = (cops, robber, memory) with cops to move. Robber picks any start not on a cop.
    roots = [(start, r, None) for r in G.V if r not in start]
    WHITE, GRAY, BLACK = 0, 1, 2
    color, worst, parent = {}, {}, {}
    try:
        for root in roots:
            if root in color:
                continue
            stack = [(root, None)]
            while stack:
                s, it = stack[-1]
                if it is None:
                    if s in color:
                        stack.pop(); continue
                    color[s] = GRAY
                    if len(color) > max_states:
                        return 'TOO BIG', f'more than {max_states} reachable states'
                    cops, r, mem = s
                    if inv is not None and not inv(G, list(cops), r, mem):
                        return 'INVARIANT VIOLATED', trace(parent, s, None)
                    new, mem2 = cop_move(cops, r, mem)
                    if r in new:                        # capture on this cop move
                        worst[s] = 1; color[s] = BLACK; stack.pop(); continue
                    succ = [(new, r2, mem2) for r2 in G.closed[r] if r2 not in new]
                    if not succ:                        # robber has no safe move: caught next turn
                        worst[s] = 2; color[s] = BLACK; stack.pop(); continue
                    stack[-1] = (s, iter(succ))
                    continue
                nxt = next(it, None)
                if nxt is None:
                    cops, r, mem = s
                    new, mem2 = cop_move(cops, r, mem)
                    worst[s] = 1 + max(worst[(new, r2, mem2)] for r2 in G.closed[r] if r2 not in new)
                    color[s] = BLACK; stack.pop(); continue
                c = color.get(nxt, WHITE)
                if c == GRAY:                           # robber can loop forever
                    return 'ESCAPE', short_escape(G, roots, cop_move, max_states)
                if c == WHITE:
                    parent[nxt] = s
                    stack.append((nxt, None))
    except IllegalMove as e:
        return 'ILLEGAL', str(e)
    t = max(worst[r] for r in roots)
    return 'WIN', f'every robber is caught within {t} cop moves ({len(color)} positions checked)'


class IllegalMove(Exception):
    def __init__(self, cops, r, mem, new):
        super().__init__(f'cops {[fmt(c) for c in cops]} (robber {fmt(r)}, memory {mem!r}) '
                         f'-> {[fmt(c) for c in new]}: some cop moved more than one step')


def short_escape(G, roots, cop_move, max_states):
    """Find a short escape line: explore all reachable positions, keep those from which the
    robber can avoid capture forever, then walk from the closest start, always stepping to an
    escaping position nearest the start, until a position repeats."""
    succ, depth, q = {}, {}, deque()
    for r0 in roots:
        depth[r0] = 0; q.append(r0)
    while q:
        s = q.popleft()
        cops, r, mem = s
        new, mem2 = cop_move(cops, r, mem)
        succ[s] = [] if r in new else [(new, r2, mem2) for r2 in G.closed[r] if r2 not in new]
        for t in succ[s]:
            if t not in depth:
                depth[t] = depth[s] + 1; q.append(t)
        if len(depth) > max_states:
            return ' (escape exists; state space too large to shorten the trace)'
    # cop-won positions: least fixpoint
    won = {s for s, ss in succ.items() if not ss}
    pred = {}
    for s, ss in succ.items():
        for t in ss:
            pred.setdefault(t, []).append(s)
    left = {s: len(ss) for s, ss in succ.items()}
    q = deque(won)
    while q:
        t = q.popleft()
        for s in pred.get(t, []):
            if s not in won:
                left[s] -= 1
                if left[s] == 0:
                    won.add(s); q.append(s)
    esc = [r0 for r0 in roots if r0 not in won]
    s, seen, path = esc[0], {}, []
    while s not in seen:
        seen[s] = len(path); path.append(s)
        # close a loop as soon as possible (and make it as short as possible); otherwise stay
        # close to the start
        s = min((t for t in succ[s] if t not in won),
                key=lambda t: (t not in seen, -seen.get(t, 0), depth[t]))
    lines = []
    for k, (cops, r, mem) in enumerate(path):
        tag = '   <-- loop starts here' if k == seen[s] else ''
        lines.append(f'  turn {k:>3}: cops {" ".join(fmt(c) for c in cops):<14} robber {fmt(r):<4}'
                     f' memory {mem!r}{tag}')
    lines.append(f'  ... after the last line the robber returns to the marked position '
                 f'and repeats forever.')
    return '\n' + '\n'.join(lines)


def trace(parent, s, loop_to):
    path = [s]
    while path[-1] in parent:
        path.append(parent[path[-1]])
    path.reverse()
    lines = []
    for k, (cops, r, mem) in enumerate(path):
        tag = ''
        if loop_to is not None and (cops, r, mem) == loop_to:
            tag = '   <-- loop starts here'
        lines.append(f'  turn {k:>3}: cops {" ".join(fmt(c) for c in cops):<14} robber {fmt(r):<4}'
                     f' memory {mem!r}{tag}')
    if loop_to is not None:
        lines.append('  ... and from the last line the robber can return to the marked position, '
                     'repeating forever.')
    return '\n' + '\n'.join(lines)


if __name__ == '__main__':
    if len(sys.argv) < 3:
        print(__doc__); sys.exit(1)
    strat = load(sys.argv[1])
    for n in map(int, sys.argv[2:]):
        status, info = check(strat, n)
        print(f'J_{n}: {status}  {info}', flush=True)
