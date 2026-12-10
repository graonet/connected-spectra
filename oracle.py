"""Brute-force oracle for connected realizability under local incidence profiles.

This module enumerates graphs directly. It knows nothing about spanning-tree
certificates, switching, Parikh or Presburger: it is the independent reference
that the certificate construction is tested against.

A model is (types, colours, Q) where
  types   : dict  type -> anything (presence only)
  colours : dict  colour -> frozenset/tuple of the two endpoint types
  Q       : dict  type -> list of profiles, each profile a tuple indexed by the
            colour order given in `colours_order`.

Graphs are simple across all colours: at most one edge between any vertex pair
and no loops.
"""
import itertools
from functools import lru_cache


# ---------------------------------------------------------------------------
# labelled enumeration
# ---------------------------------------------------------------------------

def _pairs(n):
    return list(itertools.combinations(range(n), 2))


def connected(n, edges):
    """edges: iterable of (u,v). Vertex set is range(n)."""
    if n == 0:
        return False
    if n == 1:
        return True
    adj = {i: set() for i in range(n)}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    seen = {0}
    stack = [0]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return len(seen) == n


def enumerate_coloured_graphs(n, colours_order, max_colours_per_pair=1):
    """Yield every labelled simple graph on n vertices whose edges carry one
    colour each. An edge is (u, v, colour_index); absence is colour None.

    This is the raw object the oracle filters. Cost is
    (|E|+1)^{n choose 2}, so keep n and |E| small.
    """
    pp = _pairs(n)
    options = [None] + list(range(len(colours_order)))
    for assignment in itertools.product(options, repeat=len(pp)):
        edges = [(u, v, c) for (u, v), c in zip(pp, assignment) if c is not None]
        yield edges


# ---------------------------------------------------------------------------
# the oracle
# ---------------------------------------------------------------------------

class Model:
    def __init__(self, types, colours, Q):
        """colours: dict name -> (type_a, type_b). Q: dict type -> list of
        profiles (tuples indexed by sorted colour names)."""
        self.colours_order = sorted(colours)
        self.colours = colours
        self.types = sorted(types)
        self.Q = {t: [tuple(p) for p in Q.get(t, [])] for t in self.types}
        self.profiles = []          # list of (type, profile)
        for t in self.types:
            for q in self.Q[t]:
                self.profiles.append((t, q))
        self.profile_index = {p: i for i, p in enumerate(self.profiles)}
        self.Delta = max((sum(q) for _, q in self.profiles), default=0)

    def endpoints(self, ci):
        return self.colours[self.colours_order[ci]]

    def histogram(self, n, typing, edges):
        """-> histogram tuple over self.profiles, or None if inadmissible."""
        inc = [[0] * len(self.colours_order) for _ in range(n)]
        for u, v, c in edges:
            ta, tb = self.endpoints(c)
            tu, tv = typing[u], typing[v]
            if {tu, tv} != {ta, tb} and not (ta == tb and tu == tv == ta):
                return None
            inc[u][c] += 1
            inc[v][c] += 1
        h = [0] * len(self.profiles)
        for i in range(n):
            key = (typing[i], tuple(inc[i]))
            j = self.profile_index.get(key)
            if j is None:
                return None
            h[j] += 1
        return tuple(h)

    def connected_spectrum(self, nmax):
        """Set of histograms of connected admissible graphs with <= nmax
        vertices. Exhaustive over labelled graphs and typings."""
        out = set()
        for n in range(1, nmax + 1):
            for typing in itertools.product(self.types, repeat=n):
                for edges in enumerate_coloured_graphs(n, self.colours_order):
                    if not connected(n, [(u, v) for u, v, _ in edges]):
                        continue
                    h = self.histogram(n, typing, edges)
                    if h is not None:
                        out.add(h)
        return out

    def all_spectrum(self, nmax):
        """Same but without the connectivity requirement."""
        out = set()
        for n in range(1, nmax + 1):
            for typing in itertools.product(self.types, repeat=n):
                for edges in enumerate_coloured_graphs(n, self.colours_order):
                    h = self.histogram(n, typing, edges)
                    if h is not None:
                        out.add(h)
        return out


# ---------------------------------------------------------------------------
# uncoloured degree-constrained oracle (faster path for Section 14.1)
# ---------------------------------------------------------------------------

def connected_degree_histograms(nmax, allowed_degrees):
    """Set of (count of degree d for d in sorted(allowed_degrees)) over all
    connected simple graphs with every degree in allowed_degrees."""
    degs = sorted(allowed_degrees)
    out = set()
    for n in range(1, nmax + 1):
        pp = _pairs(n)
        for mask in range(1 << len(pp)):
            edges = [pp[i] for i in range(len(pp)) if mask >> i & 1]
            d = [0] * n
            for u, v in edges:
                d[u] += 1
                d[v] += 1
            if any(x not in allowed_degrees for x in d):
                continue
            if not connected(n, edges):
                continue
            out.add(tuple(sum(1 for x in d if x == g) for g in degs))
    return out
