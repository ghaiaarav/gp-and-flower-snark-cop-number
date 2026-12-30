"""Uniform 3-cop strategy for J_n ("rolling barricade").

Key fact: a_i is adjacent to b_i, c_i, d_i, so a cop standing on a_i captures any robber
that enters column i = {a_i, b_i, c_i, d_i}. Every edge of J_n joins column i to column i
or i +- 1 (the twist edges c_{n-1}d_0, d_{n-1}c_0 included), so the robber can never get
past such a cop: a cop on a claw centre is a WALL.

Roles (memory = (f, front) where cops[front] is the front wall, the other mobile cop walks):
  * cop 0, the BACK WALL, sits on a_0 for the whole game.
  * the FRONT WALL sits on a_f. The robber is trapped in columns f+1, ..., n-1.
  * the WALKER goes along the b-rail behind the front wall: ... -> b_f -> b_{f+1} -> a_{f+1}.
    When it reaches a_{f+1} it becomes the new front wall (f increases by 1), and the old
    front wall becomes the walker.
  * Whoever can capture the robber (robber in its closed neighbourhood) does so at once.
Start: back wall a_0, front wall a_0 (f = 0), walker a_0.
"""


def start(G):
    return [('a', 0), ('a', 0), ('a', 0)]


def walker_step(G, w, f):
    """Walker route toward a_{f+1}: up to the b-rail, along it, then into a_{f+1}."""
    t, i = w
    if t == 'a':
        return ('b', i)
    if t == 'b':
        return ('b', i + 1) if i < f + 1 else ('a', f + 1)
    raise ValueError(f'walker off route: {w}')


def move(G, cops, robber, memory):
    f, front = memory if memory is not None else (0, 1)
    walker = 3 - front
    # capture if possible
    for k, c in enumerate(cops):
        if robber in G.closed[c]:
            new = list(cops)
            new[k] = robber
            return new, (f, front)
    new = list(cops)
    new[walker] = walker_step(G, cops[walker], f)
    if new[walker] == ('a', f + 1):            # promotion: walker becomes the front wall
        return new, (f + 1, walker)
    return new, (f, front)


def invariant(G, cops, robber, memory):
    """At every cops' turn: the robber is about to be caught, or it is in columns f+1..n-1."""
    f, front = memory if memory is not None else (0, 1)
    if any(robber in G.closed[c] for c in cops):
        return True
    return (cops[0] == ('a', 0) and cops[front] == ('a', f)
            and f + 1 <= G.index(robber) <= G.n - 1)
