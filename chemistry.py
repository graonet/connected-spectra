"""The chemical alphabet of Section 15, and verification of the exponent.

Alphabet taken from Table 1 of the earlier preprint (Zombie Compositions,
arXiv:2606.21363v3). Five atom types with weighted valence ceilings; nineteen
bond colours, each with a bond order used as the weight.

S denotes the NUMBER OF EDGES, not total bond order and not an assembly index.
R(S) counts distinct bond-colour histograms of connected admissible graphs.
F(S) = binom(S+18,18) counts all formal histograms.
"""
import itertools
from math import comb

VALENCE = {"C": 4, "N": 3, "O": 2, "S": 2, "Cl": 1}

# (name, endpoint types, bond order)
BONDS = [
    ("C-C",  ("C", "C"), 1), ("C-N",  ("C", "N"), 1), ("N-N",  ("N", "N"), 1),
    ("C-O",  ("C", "O"), 1), ("C-S",  ("C", "S"), 1), ("N-O",  ("N", "O"), 1),
    ("N-S",  ("N", "S"), 1), ("O-S",  ("O", "S"), 1), ("S-S",  ("S", "S"), 1),
    ("C-Cl", ("C", "Cl"), 1),
    ("C=C",  ("C", "C"), 2), ("C=N",  ("C", "N"), 2), ("N=N",  ("N", "N"), 2),
    ("C=O",  ("C", "O"), 2), ("C=S",  ("C", "S"), 2), ("N=O",  ("N", "O"), 2),
    ("O=S",  ("O", "S"), 2), ("S=S",  ("S", "S"), 2),
    ("C#C",  ("C", "C"), 3),
]

NAMES = [b[0] for b in BONDS]
INDEX = {n: i for i, n in enumerate(NAMES)}
M = len(BONDS)                      # 19


def counts_by_order():
    out = {}
    for _, _, w in BONDS:
        out[w] = out.get(w, 0) + 1
    return out


def saturating_both_endpoints():
    """Colours whose bond order saturates the valence of BOTH endpoints.
    Such an edge is a whole two-vertex component, so it cannot occur in a
    connected graph with at least two edges."""
    out = []
    for name, (a, b), w in BONDS:
        if VALENCE[a] == w and VALENCE[b] == w:
            out.append(name)
    return out


# ---------------------------------------------------------------------------
# the explicit lower-bound construction of Section 15
# ---------------------------------------------------------------------------

FRAGMENT_ENDPOINT = {
    "C-N": "C", "C-O": "C", "C-S": "C", "C-Cl": "C", "C=C": "C", "C=N": "C",
    "C=O": "C", "C=S": "C", "C#C": "C",
    "N-N": "N", "N-O": "N", "N-S": "N", "N=N": "N", "N=O": "N",
    "O-S": "O",
    "S-S": "S",
}
CONNECTOR = {"C": "C-C", "N": "C-N", "O": "C-O", "S": "C-S"}


def allowed_colours():
    bad = set(saturating_both_endpoints())
    return [n for n in NAMES if n not in bad]


def fragment_vectors():
    """g_i = e_i + e_{connector(i)} for each allowed colour other than C-C."""
    out = {}
    for name in allowed_colours():
        if name == "C-C":
            continue
        ep = FRAGMENT_ENDPOINT[name]
        conn = CONNECTOR[ep]
        v = [0] * M
        v[INDEX[name]] += 1
        v[INDEX[conn]] += 1
        out[name] = tuple(v)
    return out


def check_fragment_valences():
    """Every fragment endpoint must retain a free valence unit for the
    connector, and every other atom must respect its ceiling."""
    problems = []
    for name, (a, b), w in BONDS:
        if name not in FRAGMENT_ENDPOINT:
            continue
        ep = FRAGMENT_ENDPOINT[name]
        if ep not in (a, b):
            problems.append((name, "endpoint %s not in bond" % ep))
            continue
        other = b if ep == a else a
        conn = CONNECTOR[ep]
        conn_w = dict((n, ww) for n, _, ww in BONDS)[conn]
        used_ep = w + conn_w
        if used_ep > VALENCE[ep]:
            problems.append((name, "endpoint %s uses %d > %d"
                             % (ep, used_ep, VALENCE[ep])))
        if w > VALENCE[other]:
            problems.append((name, "other atom %s uses %d > %d"
                             % (other, w, VALENCE[other])))
        # the chain carbon: two chain bonds plus one connector
        if 2 + conn_w > VALENCE["C"]:
            problems.append((name, "chain carbon over valence"))
    return problems


def generator_matrix():
    """Rows: e_CC and the sixteen g_i, restricted to the 17 allowed colours."""
    cols = allowed_colours()
    ci = {n: i for i, n in enumerate(cols)}
    rows = []
    labels = []
    e = [0] * len(cols)
    e[ci["C-C"]] = 1
    rows.append(e)
    labels.append("e_C-C")
    frags = fragment_vectors()
    for name in cols:
        if name == "C-C":
            continue
        g = frags[name]
        rows.append([g[INDEX[c]] for c in cols])
        labels.append("g_" + name)
    return rows, labels, cols


def kappa_max(S):
    """Largest number of fragments the chain construction supports.

    L = S + 1 - 2*kappa must satisfy L >= kappa (enough distinct attachment
    positions) and L >= 1. The first gives 3*kappa <= S + 1. For S >= 2 that
    also forces 2*kappa <= S, so the binding constraint is the first.
    """
    return (S + 1) // 3


def build_graph(k_vector, S):
    """Realize the composition of Section 7 as an explicit graph.

    Returns (atoms, edges) with atoms a list of element symbols and edges a
    list of (u, v, colour name), or None if the parameters are infeasible.
    """
    K = sum(k_vector.values())
    L = S + 1 - 2 * K
    if L < K or L < 1:
        return None
    atoms = ["C"] * L
    edges = [(i, i + 1, "C-C") for i in range(L - 1)]
    pos = 0
    for name, k in k_vector.items():
        for _ in range(k):
            ep = FRAGMENT_ENDPOINT[name]
            conn = CONNECTOR[ep]
            a, b = dict((n, t) for n, t, _ in BONDS)[name]
            other = b if ep == a else a
            u = len(atoms)
            atoms.append(ep)
            v = len(atoms)
            atoms.append(other)
            edges.append((u, v, name))
            edges.append((pos, u, conn))
            pos += 1
    return atoms, edges


def verify_graph(atoms, edges):
    """Check simplicity, connectivity and weighted valence ceilings."""
    w = dict((n, ww) for n, _, ww in BONDS)
    types = dict((n, t) for n, t, _ in BONDS)
    n = len(atoms)
    seen = set()
    load = [0] * n
    for u, v, name in edges:
        if u == v:
            return "loop"
        key = (min(u, v), max(u, v))
        if key in seen:
            return "parallel edge %s" % (key,)
        seen.add(key)
        a, b = types[name]
        if {atoms[u], atoms[v]} != {a, b} and not (a == b and atoms[u] == atoms[v] == a):
            return "endpoint types wrong for %s: %s-%s" % (name, atoms[u], atoms[v])
        load[u] += w[name]
        load[v] += w[name]
    for i in range(n):
        if load[i] > VALENCE[atoms[i]]:
            return "valence exceeded at %d (%s): %d > %d" % (
                i, atoms[i], load[i], VALENCE[atoms[i]])
    adj = {i: set() for i in range(n)}
    for u, v, _ in edges:
        adj[u].add(v)
        adj[v].add(u)
    seenv, stack = {0}, [0]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seenv:
                seenv.add(y)
                stack.append(y)
    if len(seenv) != n:
        return "disconnected"
    return None


def composition_of(edges):
    h = [0] * M
    for _, _, name in edges:
        h[INDEX[name]] += 1
    return tuple(h)


def R_lower(S):
    """binom(floor((S+1)/3) + 16, 16).

    The earlier bound used floor(S/4), which is valid but weaker; the chain
    construction supports kappa up to floor((S+1)/3).
    """
    return comb(kappa_max(S) + 16, 16)


def R_upper(S):
    return comb(S + 16, 16)


def F(S):
    return comb(S + 18, 18)


def fragments_by_order():
    """-> {bond order: [fragment colour names]} over the 16 fragments."""
    order = dict((n, w) for n, _, w in BONDS)
    out = {}
    for n in fragment_vectors():
        out.setdefault(order[n], []).append(n)
    return {k: sorted(v) for k, v in out.items()}
