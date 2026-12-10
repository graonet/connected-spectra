"""Targeted edge cases for the protected switching lemma (dossier item 4).

Covers: two loops of the same colour (the only case where the two new pairs
coincide), cross-colour parallel pairs, a protected edge duplicated by an
unprotected one, exactly K unprotected edges, and Delta <= 1.
"""
import sys

from switching import (make_simple, potential, incidence_profile, threshold,
                       stress)

FAIL = []


def check(label, fn):
    try:
        fn()
        print("  %-60s OK" % label)
    except AssertionError as e:
        print("  %-60s FAIL  %s" % (label, e))
        FAIL.append(label)


def run_case(n, edges, protected, ncolours):
    before = incidence_profile(n, edges, ncolours)
    prot = sorted(edges[i] for i in protected)
    new, steps = make_simple(n, edges, set(protected), ncolours)
    assert potential(n, new) == 0, "result not simple"
    assert incidence_profile(n, new, ncolours) == before, "profile changed"
    assert sorted(new[i] for i in protected) == prot, "protected edge moved"
    return new, steps


def case_two_loops():
    """Two loops of the same colour: Phi must drop by exactly one as the pair
    becomes two parallel edges, then drop again."""
    n, K = 40, threshold(2)
    edges = [(0, 0, 0), (1, 1, 0)]
    # pad the colour to the threshold with disjoint simple edges
    v = 2
    while len(edges) < K + 2:
        edges.append((v, v + 1, 0))
        v += 2
    run_case(n, edges, set(), 1)


def case_cross_colour_parallel():
    """Edges of two different colours between the same pair: a defect under
    the all-colour multiplicity, with each colour separately simple."""
    n = 40
    K = threshold(2)
    edges = [(0, 1, 0), (0, 1, 1)]
    v = 2
    for c in (0, 1):
        added = 1
        while added < K:
            edges.append((v, v + 1, c))
            v += 2
            added += 1
    run_case(n, edges, set(), 2)


def case_protected_duplicate():
    """A protected edge duplicated by an unprotected one of another colour.
    Only the unprotected copy may move."""
    n = 40
    K = threshold(2)
    edges = [(0, 1, 0), (0, 1, 1)]
    protected = {0}
    v = 2
    added = 1
    while added < K:
        edges.append((v, v + 1, 1))
        v += 2
        added += 1
    new, _ = run_case(n, edges, protected, 2)
    assert new[0] == (0, 1, 0), "the protected edge was moved"


def case_exactly_K():
    """Exactly K unprotected edges of the colour, AND an instance whose actual
    maximum incidence degree really is Delta.

    An earlier version of this test padded with disjoint edges only, so every
    instance had max degree 2 whatever Delta was nominally set to, and the
    Delta=3,4 thresholds were never exercised. The assertion below pins that
    down so the mistake cannot recur.
    """
    for delta in (2, 3, 4):
        K = threshold(delta)
        edges = [(0, 1, 0), (0, 1, 0)]        # the defect, 2 incidences each
        v = 2
        # raise vertices 0 and 1 to degree delta
        for endpoint in (0, 1):
            while _deg(edges, endpoint) < delta and len(edges) < K:
                edges.append((endpoint, v, 0))
                v += 1
        # pad with hubs of degree delta until exactly K edges
        while len(edges) < K:
            hub = v
            v += 1
            while _deg(edges, hub) < delta and len(edges) < K:
                edges.append((hub, v, 0))
                v += 1
        assert len(edges) == K, "setup: wanted exactly K edges, got %d" % len(edges)
        dmax = max(_deg(edges, i) for i in range(v))
        assert dmax == delta, \
            "setup: max incidence degree is %d, not Delta=%d" % (dmax, delta)
        run_case(v, edges, set(), 1)


def _deg(edges, x):
    d = 0
    for u, w, _ in edges:
        if u == x:
            d += 1
        if w == x:
            d += 1
    return d


def case_delta_one():
    """Delta <= 1 needs no repair."""
    edges = [(0, 1, 0), (2, 3, 0)]
    new, steps = run_case(10, edges, set(), 1)
    assert steps == 0, "no switch should be needed"


def case_all_protected_is_simple():
    """If every edge is protected, H simple forces Phi = 0 and no work."""
    edges = [(0, 1, 0), (1, 2, 0), (2, 3, 0)]
    new, steps = run_case(10, edges, {0, 1, 2}, 1)
    assert steps == 0


if __name__ == "__main__":
    print("protected switching lemma, targeted edge cases")
    print("-" * 62)
    check("two loops of the same colour", case_two_loops)
    check("cross-colour parallel pair", case_cross_colour_parallel)
    check("protected edge duplicated by an unprotected one",
          case_protected_duplicate)
    check("exactly K unprotected edges, max degree really Delta (2,3,4)",
          case_exactly_K)
    check("Delta <= 1 needs no repair", case_delta_one)
    check("all edges protected and H simple", case_all_protected_is_simple)

    print("\nrandomized stress, second seed")
    print("-" * 62)
    run, swaps, deltas, disc = stress(trials=400, seed=777)
    print("  instances %d (discarded %d), swaps %d, by Delta %s"
          % (run, disc, swaps, dict(sorted(deltas.items()))))

    print("\n" + "=" * 62)
    if FAIL:
        print("FAILURES: %s" % FAIL)
        sys.exit(1)
    print("All edge cases pass.")
