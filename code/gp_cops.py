"""Groundwork for the companion conjecture (Morris-Runte-Skelton, AJC 83(2) 2022, Section 5):
the only generalized Petersen graphs with cop number 2 are GP(n,1) and GP(3k,k), GP(4k,k) for
k in {2,3}. Equivalently: GP(3k,k) and GP(4k,k) need 3 or more cops for every k >= 4.
Here we compute whether 2 cops win on GP(3k,k) and GP(4k,k) for k far beyond the published range
(n <= 40), using the validated solver in cops_fast.py. Exploratory; unpublished."""
import sys, time
import networkx as nx
from cops_fast import cops_win


def gp(n, k):
    G = nx.Graph()
    for i in range(n):
        G.add_edge(('u', i), ('u', (i + 1) % n))
        G.add_edge(('u', i), ('v', i))
        G.add_edge(('v', i), ('v', (i + k) % n))
    return nx.convert_node_labels_to_integers(G)


if __name__ == '__main__':
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    print('validation: GP(5,2) = Petersen needs 3 cops:', not cops_win(gp(5, 2), 2) and cops_win(gp(5, 2), 3), flush=True)
    for k in range(2, kmax + 1):
        for mult in (3, 4):
            n = mult * k
            t = time.time()
            two = cops_win(gp(n, k), 2)
            print(f'GP({n},{k}) [{2*n} vertices]: 2 cops win? {two}   [{time.time()-t:.0f}s]', flush=True)
