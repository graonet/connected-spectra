"""Protected switching lemma: implementation and stress test.

Lemma. Let G be a typed multigraph of maximum incidence degree Delta (a loop
counts twice). Let H be a protected simple subgraph on the same vertex set.
Suppose each colour has either zero or at least K unprotected edges, with
K = 2*Delta*(Delta-1)+1 for Delta >= 2 and K = 1 for Delta <= 1. Then G can be
made simple while preserving H and every vertex's incidence count per colour.

The potential is

    Phi = #loops + sum over unordered distinct pairs {u,v} of max(m_uv - 1, 0)

where m_uv counts edges of all colours between u and v.
"""
import itertools
import random


def potential(n, edges):
    """edges: list of (u, v, colour). Returns Phi."""
    loops = 0
    mult = {}
    for u, v, c in edges:
        if u == v:
            loops += 1
        else:
            k = (min(u, v), max(u, v))
            mult[k] = mult.get(k, 0) + 1
    return loops + sum(max(m - 1, 0) for m in mult.values())


def incidence_profile(n, edges, ncolours):
    inc = [[0] * ncolours for _ in range(n)]
    for u, v, c in edges:
        inc[u][c] += 1
        inc[v][c] += 1        # a loop therefore contributes 2, as required
    return [tuple(r) for r in inc]


def threshold(delta):
    return 1 if delta <= 1 else 2 * delta * (delta - 1) + 1


def make_simple(n, edges, protected, ncolours, max_steps=100000):
    """edges: list of (u,v,colour). protected: set of indices into `edges`.

    Returns (new_edges, steps). Raises AssertionError if it gets stuck, which
    is the event the lemma forbids.
    """
    edges = list(edges)
    steps = 0
    while True:
        phi = potential(n, edges)
        if phi == 0:
            return edges, steps
        assert steps < max_steps, "did not terminate"

        # locate a defective unprotected edge
        mult = {}
        for i, (u, v, c) in enumerate(edges):
            if u != v:
                mult.setdefault((min(u, v), max(u, v)), []).append(i)
        defect = None
        for i, (u, v, c) in enumerate(edges):
            if i in protected:
                continue
            if u == v:
                defect = i
                break
            if len(mult[(min(u, v), max(u, v))]) >= 2:
                defect = i
                break
        assert defect is not None, "Phi>0 but every defective edge is protected"

        u, v, col = edges[defect]

        # S = N[u] union N[v], closed neighbourhoods over all colours
        adj = {i: set() for i in range(n)}
        for a, b, _ in edges:
            adj[a].add(b)
            adj[b].add(a)
        S = {u, v} | adj[u] | adj[v]

        # another unprotected edge of the same colour, both ends outside S
        partner = None
        for j, (x, y, c2) in enumerate(edges):
            if j == defect or j in protected or c2 != col:
                continue
            if x not in S and y not in S:
                partner = j
                break
        assert partner is not None, (
            "no partner edge outside S: |S|=%d, colour %d has %d unprotected "
            "edges" % (len(S), col,
                       sum(1 for k, (_, _, c2) in enumerate(edges)
                           if c2 == col and k not in protected)))

        x, y, _ = edges[partner]
        # swap endpoints: uv, xy -> uy, xv
        edges[defect] = (u, y, col)
        edges[partner] = (x, v, col)
        steps += 1

        newphi = potential(n, edges)
        assert newphi < phi, "potential did not decrease: %d -> %d" % (phi, newphi)


# ---------------------------------------------------------------------------
# stress test
# ---------------------------------------------------------------------------

def random_instance(rng, delta, ncolours, nvert):
    """Random typed multigraph of max incidence degree <= delta with a
    protected simple subgraph meeting the colour-abundance hypothesis.

    Vertices carry types and each colour has an ordered pair of endpoint types,
    so the orientation step of the proof -- replace uv, xy by uy, xv with u,x
    on the tau_1 side -- is genuinely exercised. An earlier version of this
    file was type-blind and never tested that step.
    """
    K = threshold(delta)
    ntypes = rng.randrange(1, 3)
    typing = [rng.randrange(ntypes) for _ in range(nvert)]
    # each colour gets an ordered endpoint-type pair
    ends = [(rng.randrange(ntypes), rng.randrange(ntypes))
            for _ in range(ncolours)]
    cap = [delta] * nvert
    edges, protected = [], set()

    def legal(a, b, c):
        t1, t2 = ends[c]
        return typing[a] == t1 and typing[b] == t2

    order = list(range(nvert))
    rng.shuffle(order)
    for i in range(1, nvert):
        a, b = order[i], order[rng.randrange(i)]
        if cap[a] < 1 or cap[b] < 1:
            continue
        cands = [c for c in range(ncolours)
                 if legal(a, b, c) or legal(b, a, c)]
        if not cands:
            continue
        c = rng.choice(cands)
        if not legal(a, b, c):
            a, b = b, a
        protected.add(len(edges))
        edges.append((a, b, c))
        cap[a] -= 1
        cap[b] -= 1

    for c in range(ncolours):
        if rng.random() < 0.3:
            continue
        target = K + rng.randrange(0, 2 * K)
        added, tries = 0, 0
        while added < target and tries < 600 * target:
            tries += 1
            a, b = rng.randrange(nvert), rng.randrange(nvert)
            if not legal(a, b, c):
                continue
            if a == b:
                if cap[a] < 2:
                    continue
                cap[a] -= 2
            else:
                if cap[a] < 1 or cap[b] < 1:
                    continue
                cap[a] -= 1
                cap[b] -= 1
            edges.append((a, b, c))
            added += 1
        if added and added < K:
            return None
    return edges, protected, typing, ends


def check_orientation(edges, typing, ends):
    """Every edge must still run from the tau_1 type to the tau_2 type."""
    for u, v, c in edges:
        t1, t2 = ends[c]
        if typing[u] != t1 or typing[v] != t2:
            return (u, v, c, typing[u], typing[v], t1, t2)
    return None


def stress(trials=400, seed=20261209, verbose=False):
    """-> (instances run, swaps, by-Delta counts, instances discarded).

    Discarded instances are those where the random builder could not meet the
    abundance hypothesis within its capacity budget; they are counted and
    reported rather than silently dropped.
    """
    rng = random.Random(seed)
    run = swaps = discarded = 0
    deltas = {}
    for _ in range(trials):
        delta = rng.randrange(2, 9)
        ncolours = rng.randrange(1, 4)
        K = threshold(delta)
        nvert = max(6, (3 * K * ncolours) // delta + rng.randrange(2, 10))
        inst = random_instance(rng, delta, ncolours, nvert)
        if inst is None:
            discarded += 1
            continue
        edges, protected, typing, ends = inst
        before = incidence_profile(nvert, edges, ncolours)
        prot_before = sorted(edges[i] for i in protected)
        assert check_orientation(edges, typing, ends) is None, "bad setup"

        new, steps = make_simple(nvert, edges, protected, ncolours)

        assert potential(nvert, new) == 0, "not simple at the end"
        assert incidence_profile(nvert, new, ncolours) == before, \
            "incidence profile changed"
        assert sorted(new[i] for i in protected) == prot_before, \
            "a protected edge moved"
        bad = check_orientation(new, typing, ends)
        assert bad is None, "orientation broken: %s" % (bad,)
        run += 1
        swaps += steps
        deltas[delta] = deltas.get(delta, 0) + 1
        if verbose:
            print("  delta=%d colours=%d n=%d swaps=%d"
                  % (delta, ncolours, nvert, steps))
    return run, swaps, deltas, discarded


if __name__ == "__main__":
    import sys
    t = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    print("protected switching lemma, randomized stress test")
    print("thresholds K(Delta): %s"
          % {d: threshold(d) for d in range(1, 9)})
    run, swaps, deltas, discarded = stress(t)
    print("\ninstances attempted: %d" % t)
    print("instances run      : %d" % run)
    print("instances discarded: %d  (builder could not meet the hypothesis)"
          % discarded)
    print("total swaps        : %d" % swaps)
    print("instances by Delta : %s" % dict(sorted(deltas.items())))
    print("\nevery instance ended simple, with protected edges intact,")
    print("every vertex's per-colour incidence count preserved, and every")
    print("edge still oriented from its tau_1 type to its tau_2 type.")
