"""Constructive side of the main theorem, tested end to end against the oracle.

Given a target histogram, this module tries to build an actual connected simple
admissible graph by the route of the proof:

  1. choose a split of each vertex's profile into a tree part a and a residual
     part b, with a + b = q;
  2. build a rooted tree realizing the tree parts (this is the decorated-tree
     certificate; here it is searched directly rather than via the automaton,
     so the test exercises the CONSTRUCTION, not a re-reading of the criterion);
  3. add the residual edges as a multigraph by matching stubs per colour;
  4. protect the tree plus the rare residual edges and apply the protected
     switching lemma;
  5. verify the result is simple, connected, and has exactly the target
     histogram.

Step 5 is checked against `oracle.Model.histogram`, which is independent of
everything above.
"""
import itertools

from switching import make_simple, potential, threshold


def tree_sequences(tree_degrees):
    """All rooted trees on n labelled vertices with prescribed degrees, as
    edge lists. tree_degrees[i] is the total tree degree of vertex i.

    Uses the Prufer correspondence: a sequence of length n-2 over [n] gives a
    tree in which vertex i has degree (occurrences of i) + 1.
    """
    n = len(tree_degrees)
    if n == 1:
        if tree_degrees[0] == 0:
            yield []
        return
    if sum(tree_degrees) != 2 * (n - 1):
        return
    if any(d < 1 for d in tree_degrees):
        return
    need = [d - 1 for d in tree_degrees]
    for seq in _sequences_with_multiplicities(need, n - 2):
        yield _prufer_decode(seq, n)


def _sequences_with_multiplicities(need, length):
    """All sequences of the given length in which i occurs need[i] times."""
    if sum(need) != length:
        return
    pool = []
    for i, k in enumerate(need):
        pool += [i] * k
    seen = set()
    for perm in itertools.permutations(pool):
        if perm not in seen:
            seen.add(perm)
            yield list(perm)


def _prufer_decode(seq, n):
    deg = [1] * n
    for x in seq:
        deg[x] += 1
    edges = []
    import heapq
    leaves = [i for i in range(n) if deg[i] == 1]
    heapq.heapify(leaves)
    s = list(seq)
    for x in s:
        leaf = heapq.heappop(leaves)
        edges.append((leaf, x))
        deg[x] -= 1
        if deg[x] == 1:
            heapq.heappush(leaves, x)
    u = heapq.heappop(leaves)
    v = heapq.heappop(leaves)
    edges.append((u, v))
    return edges


def build_witness(model, hist, verbose=False):
    """Try to realize `hist` by the construction. Returns an edge list
    (u, v, colour_index) and the typing, or None."""
    nc = len(model.colours_order)
    # expand the histogram into a vertex list
    verts = []
    for i, cnt in enumerate(hist):
        verts += [model.profiles[i]] * cnt
    n = len(verts)
    if n == 0:
        return None
    typing = [t for t, q in verts]
    if n == 1:
        return ([], typing) if sum(verts[0][1]) == 0 else None

    # split each profile q into tree part a and residual part b
    def splits(q):
        ranges = [range(x + 1) for x in q]
        for a in itertools.product(*ranges):
            yield a, tuple(q[i] - a[i] for i in range(nc))

    for choice in itertools.product(*[list(splits(q)) for _, q in verts]):
        a_parts = [c[0] for c in choice]
        b_parts = [c[1] for c in choice]
        tree_deg = [sum(a) for a in a_parts]
        if sum(tree_deg) != 2 * (n - 1):
            continue
        if any(d < 1 for d in tree_deg):
            continue

        for tedges in tree_sequences(tree_deg):
            # assign a colour to each tree edge consistent with a_parts
            rem = [list(a) for a in a_parts]
            coloured = _colour_tree(model, tedges, rem, typing)
            if coloured is None:
                continue

            # residual stubs
            stubs = {c: [] for c in range(nc)}
            for i, b in enumerate(b_parts):
                for c in range(nc):
                    stubs[c] += [i] * b[c]
            residual = _match_stubs(model, stubs, typing)
            if residual is None:
                continue

            edges = [(u, v, c) for (u, v, c) in coloured]
            protected = set(range(len(edges)))
            edges += residual

            # the lemma's hypothesis: each colour has 0 or >= K unprotected
            K = threshold(model.Delta)
            counts = {}
            for idx in range(len(protected), len(edges)):
                counts[edges[idx][2]] = counts.get(edges[idx][2], 0) + 1
            if any(0 < v < K for v in counts.values()):
                # rare colours: protect them and require simplicity directly
                for idx in range(len(protected), len(edges)):
                    if counts.get(edges[idx][2], 0) < K:
                        protected.add(idx)
                if potential_on_protected(n, edges, protected) > 0:
                    continue
            # If the lemma's hypothesis holds, an AssertionError inside
            # make_simple is a REFUTATION of the lemma, not a failed split.
            # Swallowing it here would destroy the only diagnostic we have,
            # so we re-raise in that case and only skip otherwise.
            unprot = {}
            for idx in range(len(edges)):
                if idx not in protected:
                    unprot[edges[idx][2]] = unprot.get(edges[idx][2], 0) + 1
            hypothesis_holds = all(v >= K for v in unprot.values())
            try:
                final, _ = make_simple(n, edges, protected, nc)
            except AssertionError:
                if hypothesis_holds:
                    raise
                continue
            if potential(n, final) != 0:
                continue
            if model.histogram(n, typing, final) != tuple(hist):
                continue
            if not _connected(n, final):
                continue
            return final, typing
    return None


def potential_on_protected(n, edges, protected):
    sub = [edges[i] for i in sorted(protected)]
    return potential(n, sub)


def _connected(n, edges):
    from oracle import connected
    return connected(n, [(u, v) for u, v, _ in edges])


def _colour_tree(model, tedges, rem, typing):
    """Assign colours to tree edges so that each vertex uses exactly rem[i]."""
    nc = len(model.colours_order)

    def rec(k, rem):
        if k == len(tedges):
            return [] if all(all(x == 0 for x in r) for r in rem) else None
        u, v = tedges[k]
        for c in range(nc):
            ta, tb = model.endpoints(c)
            tu, tv = typing[u], typing[v]
            if {tu, tv} != {ta, tb} and not (ta == tb and tu == tv == ta):
                continue
            if rem[u][c] == 0 or rem[v][c] == 0:
                continue
            rem[u][c] -= 1
            rem[v][c] -= 1
            sub = rec(k + 1, rem)
            rem[u][c] += 1
            rem[v][c] += 1
            if sub is not None:
                return [(u, v, c)] + sub
        return None

    return rec(0, rem)


def _match_stubs(model, stubs, typing):
    """Pair up residual stubs per colour, respecting endpoint types. Loops and
    repeated pairs are allowed here; the switching lemma repairs them."""
    out = []
    for c, lst in stubs.items():
        if not lst:
            continue
        if len(lst) % 2:
            return None
        ta, tb = model.endpoints(c)
        if ta == tb:
            if any(typing[i] != ta for i in lst):
                return None
            for i in range(0, len(lst), 2):
                out.append((lst[i], lst[i + 1], c))
        else:
            left = [i for i in lst if typing[i] == ta]
            right = [i for i in lst if typing[i] == tb]
            if len(left) != len(right) or len(left) + len(right) != len(lst):
                return None
            for i, j in zip(left, right):
                out.append((i, j, c))
    return out
