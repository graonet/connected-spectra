"""Verify the chemical alphabet, the fragment construction and the exponent."""
import random
import sys
from fractions import Fraction
from math import comb

from sympy import Matrix

import chemistry as ch

FAIL = []


def check(label, ok, detail=""):
    print("  %-62s %s%s" % (label, "OK" if ok else "FAIL",
                            "" if ok else "  " + detail))
    if not ok:
        FAIL.append(label)


def section(t):
    print("\n" + t)
    print("-" * len(t))


def main():
    section("alphabet")
    byorder = ch.counts_by_order()
    check("19 bond colours in total", ch.M == 19, str(ch.M))
    check("10 single, 8 double, 1 triple",
          byorder == {1: 10, 2: 8, 3: 1}, str(byorder))
    check("5 atom types", len(ch.VALENCE) == 5, str(sorted(ch.VALENCE)))
    sat = ch.saturating_both_endpoints()
    check("exactly O=S and S=S saturate both endpoints",
          sorted(sat) == ["O=S", "S=S"], str(sat))
    allowed = ch.allowed_colours()
    check("17 colours survive in a connected graph with >= 2 edges",
          len(allowed) == 17, str(len(allowed)))

    section("fragment construction (Section 15 lower bound)")
    probs = ch.check_fragment_valences()
    check("every fragment respects its valence ceilings",
          not probs, str(probs[:3]))
    frags = ch.fragment_vectors()
    check("16 fragments, one per allowed colour other than C-C",
          len(frags) == 16, str(len(frags)))
    byorder_f = ch.fragments_by_order()
    counts_f = {k: len(v) for k, v in sorted(byorder_f.items())}
    check("fragments split 9 single / 6 double / 1 triple "
          "(8 doubles in the alphabet minus the 2 forbidden)",
          counts_f == {1: 9, 2: 6, 3: 1}, str(counts_f))

    rows, labels, cols = ch.generator_matrix()
    Mx = Matrix(rows)
    det = Mx.det()
    check("the 17 generator vectors are independent (det = +/-1)",
          abs(det) == 1, "det = %s" % det)
    check("generator matrix is 17 x 17",
          Mx.shape == (17, 17), str(Mx.shape))

    section("explicit graphs from the construction")
    rng = random.Random(20261209)
    names = sorted(frags)
    tested = 0
    bad = []
    used = {n: 0 for n in names}

    # Every one of the sixteen fragments must appear in a constructed graph.
    # An earlier version used a geometric sampler in which names[0] absorbed
    # the remainder, so seven fragments -- every double bond and the triple --
    # were never built at all, which is exactly where the valence budget is
    # tightest.
    for name in names:
        for S in (20, 80):
            kv = {name: max(1, S // 8)}
            built = ch.build_graph(kv, S)
            if built is None:
                bad.append((S, kv, "infeasible"))
                continue
            atoms, edges = built
            err = ch.verify_graph(atoms, edges)
            tested += 1
            used[name] += 1
            if err:
                bad.append((S, kv, err))
            elif len(edges) != S:
                bad.append((S, kv, "edge count %d" % len(edges)))

    # plus random mixtures
    for S in (20, 40, 80, 160):
        for _ in range(40):
            K = rng.randrange(0, S // 4 + 1)
            kv = {}
            left = K
            order = names[:]
            rng.shuffle(order)
            for n in order:
                if left == 0:
                    break
                take = rng.randrange(0, left + 1)
                if take:
                    kv[n] = take
                    left -= take
            if left:
                n = rng.choice(order)
                kv[n] = kv.get(n, 0) + left
            built = ch.build_graph(kv, S)
            if built is None:
                continue
            atoms, edges = built
            err = ch.verify_graph(atoms, edges)
            tested += 1
            for n in kv:
                used[n] += 1
            if err:
                bad.append((S, kv, err))
                continue
            if len(edges) != S:
                bad.append((S, kv, "edge count %d != %d" % (len(edges), S)))
                continue
            want = [0] * ch.M
            Ksum = sum(kv.values())
            want[ch.INDEX["C-C"]] += S - 2 * Ksum
            for n, k in kv.items():
                g = frags[n]
                for i in range(ch.M):
                    want[i] += k * g[i]
            if ch.composition_of(edges) != tuple(want):
                bad.append((S, kv, "composition mismatch"))

    check("%d constructed graphs are simple, connected, within valence, "
          "with exactly S edges" % tested, not bad, str(bad[:2]))
    never = [n for n, c in used.items() if c == 0]
    check("all 16 fragments actually appear in a constructed graph",
          not never, "never built: %s" % (never,))
    mult = [n for n in names if any(ch.BONDS[ch.INDEX[n]][2] > 1 for _ in (0,))]
    print("     fragments exercised: %s"
          % ", ".join("%s:%d" % (n, used[n]) for n in names))

    section("injectivity at fixed S")
    # distinct k-vectors with sum <= floor(S/4) give distinct compositions
    S = 60
    seen = {}
    coll = []
    for _ in range(4000):
        K = rng.randrange(0, S // 4 + 1)
        kv = {}
        left = K
        for n in names:
            if left == 0:
                break
            take = rng.randrange(0, left + 1)
            if take:
                kv[n] = take
                left -= take
        if left:
            kv[names[0]] = kv.get(names[0], 0) + left
        key = tuple(sorted(kv.items()))
        want = [0] * ch.M
        Ksum = sum(kv.values())
        want[ch.INDEX["C-C"]] += S - 2 * Ksum
        for n, k in kv.items():
            g = frags[n]
            for i in range(ch.M):
                want[i] += k * g[i]
        comp = tuple(want)
        if comp in seen and seen[comp] != key:
            coll.append((seen[comp], key))
        seen[comp] = key
    check("no two distinct k-vectors share a composition (S=%d, %d samples)"
          % (S, len(seen)), not coll, str(coll[:2]))

    section("improved lower bound: kappa <= floor((S+1)/3)")
    bad_k = []
    for S in range(2, 500):
        k = ch.kappa_max(S)
        L = S + 1 - 2 * k
        if not (L >= k and L >= 1 and (L - 1) + 2 * k == S):
            bad_k.append((S, k, L))
        # one past the bound must fail at least one requirement
        k2 = k + 1
        L2 = S + 1 - 2 * k2
        if L2 >= k2 and L2 >= 1:
            bad_k.append((S, "kappa+1 still feasible", k2))
    check("kappa = floor((S+1)/3) is feasible and kappa+1 is not, S in 2..499",
          not bad_k, str(bad_k[:4]))

    # build graphs AT the boundary kappa
    bad_b = []
    for S in (2, 3, 7, 20, 61, 200):
        k = ch.kappa_max(S)
        kv, left, i = {}, k, 0
        fnames = sorted(frags)
        while left:
            take = min(left, 3)
            kv[fnames[i % len(fnames)]] = kv.get(fnames[i % len(fnames)], 0) + take
            left -= take
            i += 1
        built = ch.build_graph(kv, S)
        if built is None:
            bad_b.append((S, k, "infeasible at boundary"))
            continue
        atoms, edges = built
        err = ch.verify_graph(atoms, edges)
        if err or len(edges) != S:
            bad_b.append((S, k, err or "edge count %d" % len(edges)))
    check("graphs built AT the boundary kappa are valid, S in {2,3,7,20,61,200}",
          not bad_b, str(bad_b[:3]))
    print("     R(S) >= binom(floor((S+1)/3)+16,16):"
          "  S=12 -> %d,  S=60 -> %d" % (ch.R_lower(12), ch.R_lower(60)))

    section("exponent and sparsity")
    print("     S        R_lower        R_upper              F(S)   "
          "R_up/F        ratio bound")
    for S in (50, 100, 200, 400, 800):
        lo, up, f = ch.R_lower(S), ch.R_upper(S), ch.F(S)
        bound = Fraction(306, (S + 18) * (S + 17))
        print("  %5d  %13d  %13d  %16d  %.3e   %.3e"
              % (S, lo, up, f, up / f, float(bound)))
        if abs(up / f - float(bound)) > 1e-12 * max(1.0, float(bound)):
            FAIL.append("ratio bound at S=%d" % S)
    check("R_upper/F equals 306/((S+18)(S+17)) exactly",
          "ratio bound at S=50" not in FAIL)

    # degree check: log-log slope of the bounds
    import math
    def slope(fn, a, b):
        return (math.log(fn(b)) - math.log(fn(a))) / (math.log(b) - math.log(a))
    # finite-size correction: d log binom(S+k,k) / d log S = k - (k(k+1)/2)/S
    # + O(S^-2), so the slope approaches the exponent only slowly. Use S large
    # enough that the first-order term is below the tolerance, and check the
    # correction itself against the prediction.
    LO, HI = 10**6, 2 * 10**6
    s_lo = slope(ch.R_lower, LO, HI)
    s_up = slope(ch.R_upper, LO, HI)
    s_f = slope(ch.F, LO, HI)
    print("\n  empirical log-log slopes on [%d, %d]:" % (LO, HI))
    print("    R_lower %.5f   R_upper %.5f   F %.5f" % (s_lo, s_up, s_f))
    print("  predicted first-order slopes at the geometric mean S*:")
    import math
    Sstar = math.sqrt(LO * HI)
    print("    R_lower %.5f   R_upper %.5f   F %.5f"
          % (16 - 136 * 3 / Sstar, 16 - 136 / Sstar, 18 - 171 / Sstar))
    check("lower bound grows like S^16", abs(s_lo - 16) < 0.01, "%.5f" % s_lo)
    check("upper bound grows like S^16", abs(s_up - 16) < 0.01, "%.5f" % s_up)
    check("formal space grows like S^18", abs(s_f - 18) < 0.01, "%.5f" % s_f)
    check("therefore R(S) = Theta(S^16) and R/F = Theta(S^-2)",
          abs(s_lo - 16) < 0.01 and abs(s_up - 16) < 0.01 and abs(s_f - 18) < 0.01)

    print("\n" + "=" * 72)
    if FAIL:
        print("FAILURES (%d):" % len(FAIL))
        for f in dict.fromkeys(FAIL):
            print("  " + f)
        return 1
    print("Chemical alphabet, construction and exponent all verified.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
