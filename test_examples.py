"""Check the exact spectra claimed in Sections 14.1-14.3 against the oracle.

Every claimed criterion is tested in BOTH directions against brute-force
enumeration, over the whole range where enumeration is feasible. Failures are
printed with the offending histogram.
"""
import itertools
import sys

from oracle import Model, connected_degree_histograms

FAIL = []


def report(label, ok, detail=""):
    print("  %-62s %s%s" % (label, "OK" if ok else "FAIL",
                            "" if ok else "  " + detail))
    if not ok:
        FAIL.append(label)


def section(t):
    print("\n" + t)
    print("-" * len(t))


# ---------------------------------------------------------------------------
# 14.1  uncoloured subcubic:  a <= c+2 and a+c even, for n >= 5
# ---------------------------------------------------------------------------

def test_subcubic(nmax=7):
    section("14.1  subcubic connected realizability  (degrees 1,2,3)")
    obs = connected_degree_histograms(nmax, {1, 2, 3})
    print("  enumerated connected histograms with n <= %d : %d" % (nmax, len(obs)))

    def criterion(a, b, c):
        return a <= c + 2 and (a + c) % 2 == 0

    bad_nec = [(a, b, c) for (a, b, c) in obs
               if a + b + c >= 5 and not criterion(a, b, c)]
    report("necessity: every enumerated histogram with n>=5 satisfies it",
           not bad_nec, str(bad_nec[:3]))

    bad_suf = []
    for a in range(nmax + 1):
        for b in range(nmax + 1):
            for c in range(nmax + 1):
                n = a + b + c
                if n < 5 or n > nmax:
                    continue
                if criterion(a, b, c) and (a, b, c) not in obs:
                    bad_suf.append((a, b, c))
    report("sufficiency: every (a,b,c) with n>=5 meeting it is realized",
           not bad_suf, str(bad_suf[:5]))

    small = sorted(h for h in obs if sum(h) < 5)
    print("  n<5 exceptions, enumerated explicitly: %s" % (small,))
    exc = [h for h in small if not criterion(*h)]
    print("  of those, violating the n>=5 criterion: %s" % (exc,))
    return obs


# ---------------------------------------------------------------------------
# 14.2  two-colour degree-two profiles P=(2,0) Q=(0,2) R=(1,1)
# ---------------------------------------------------------------------------

def test_two_colour_cycles(nmax=7):
    section("14.2  two-colour cycles: P=(2,0), Q=(0,2), R=(1,1)")
    m = Model(types={"v": 1},
              colours={"red": ("v", "v"), "blue": ("v", "v")},
              Q={"v": [(2, 0), (0, 2), (1, 1)]})
    print("  profile order: %s" % (m.profiles,))
    obs = m.connected_spectrum(nmax)
    print("  enumerated connected histograms with n <= %d : %d" % (nmax, len(obs)))

    # profiles sorted: ('v',(0,2)) ('v',(1,1)) ('v',(2,0))  -> q, r, p
    iq = m.profile_index[("v", (0, 2))]
    ir = m.profile_index[("v", (1, 1))]
    ip = m.profile_index[("v", (2, 0))]

    def criterion(h):
        p, q, r = h[ip], h[iq], h[ir]
        if r % 2:
            return False
        s = r // 2
        if s == 0:
            return (p >= 3 and q == 0) or (q >= 3 and p == 0)
        return p + q + 2 * s >= 3

    bad_nec = [h for h in obs if not criterion(h)]
    report("necessity: every enumerated histogram satisfies the criterion",
           not bad_nec, str(bad_nec[:3]))

    bad_suf = []
    for p in range(nmax + 1):
        for q in range(nmax + 1):
            for r in range(nmax + 1):
                if p + q + r == 0 or p + q + r > nmax:
                    continue
                h = [0, 0, 0]
                h[ip], h[iq], h[ir] = p, q, r
                h = tuple(h)
                if criterion(h) and h not in obs:
                    bad_suf.append((p, q, r))
    report("sufficiency: every (p,q,r) meeting the criterion is realized",
           not bad_suf, str(bad_suf[:5]))
    return obs


# ---------------------------------------------------------------------------
# 14.3  capacity obstruction  A=(3,0) B=(1,0) C=(0,1) D=(1,1)
# ---------------------------------------------------------------------------

def test_capacity_obstruction(nmax=7):
    section("14.3  capacity obstruction: A=(3,0), B=(1,0), C=(0,1), D=(1,1)")
    m = Model(types={"v": 1},
              colours={"red": ("v", "v"), "blue": ("v", "v")},
              Q={"v": [(3, 0), (1, 0), (0, 1), (1, 1)]})
    ia = m.profile_index[("v", (3, 0))]
    ib = m.profile_index[("v", (1, 0))]
    ic = m.profile_index[("v", (0, 1))]
    idd = m.profile_index[("v", (1, 1))]
    print("  profile order: %s" % (m.profiles,))
    obs = m.connected_spectrum(nmax)
    print("  enumerated connected histograms with n <= %d : %d" % (nmax, len(obs)))

    def abcd(h):
        return h[ia], h[ib], h[ic], h[idd]

    # c <= d is necessary only on MORE THAN TWO vertices: the two-vertex
    # graph C--C realizes (0,0,2,0). The other three hold throughout.
    def necessary_big(a, b, c, d):
        return (c <= d and (d - c) % 2 == 0 and (a + b + c) % 2 == 0
                and b + c <= a + 2)

    def necessary_small(a, b, c, d):
        return (d - c) % 2 == 0 and (a + b + c) % 2 == 0 and b + c <= a + 2

    bad_big = [abcd(h) for h in obs
               if sum(h) > 2 and not necessary_big(*abcd(h))]
    report("necessity on n>2 of c<=d, d-c even, a+b+c even, b+c<=a+2",
           not bad_big, str(bad_big[:5]))
    bad_small = [abcd(h) for h in obs
                 if sum(h) <= 2 and not necessary_small(*abcd(h))]
    report("on n<=2 the other three conditions still hold",
           not bad_small, str(bad_small[:5]))
    print("  enumerated histograms on n<=2 violating c<=d: %s"
          % (sorted(abcd(h) for h in obs
                    if sum(h) <= 2 and abcd(h)[2] > abcd(h)[3]),))

    # The family (4k, k, 2k, k). Brute force cannot reach n = 8k, so the claim
    # is tested as the composition of two things that CAN be tested: that
    # c <= d is necessary on n > 2 (checked by enumeration just above), and
    # that the family violates c <= d while passing every other filter. An
    # earlier version of this file only PRINTED these facts.
    fam_bad, fam_filters = [], []
    for k in range(1, 40):
        a, b, c, d = 4 * k, k, 2 * k, k
        if c <= d:
            fam_bad.append(k)
        red = (3 * a + b + d) % 2 == 0
        blue = (c + d) % 2 == 0
        edges_ok = b + c <= a + 2
        if k % 2 == 0 and not (red and blue and edges_ok):
            fam_filters.append((k, red, blue, edges_ok))
    report("(4k,k,2k,k) violates c<=d for every k in 1..39",
           not fam_bad, str(fam_bad[:5]))
    report("for EVEN k it passes both parities and the edge-count bound",
           not fam_filters, str(fam_filters[:5]))
    odd_pass = [k for k in range(1, 40, 2) if (2 * k + k) % 2 == 0]
    report("for ODD k the blue parity c+d=3k fails, so the family is a "
           "counterexample only for even k", not odd_pass, str(odd_pass[:5]))

    # The manuscript's criterion is asserted only for REDUCED size >= 5
    # (Proposition: delete the C-leaves and contract the blue D-D edges; the
    # reduced red multigraph has degree counts (b+c, (d-c)/2, a)). Testing it
    # below that threshold would be testing a statement the paper does not
    # make. We therefore test three things: necessity everywhere, sufficiency
    # at reduced size >= 5, and the exact exception list below it -- the last
    # so that a regression in the small cases cannot pass unnoticed.
    def claimed(a, b, c, d):
        return (c <= d and (d - c) % 2 == 0 and (a + b + c) % 2 == 0
                and b + c <= a + 2)

    def reduced_size(a, b, c, d):
        return (b + c) + (d - c) // 2 + a

    big_bad, exceptions = [], []
    for a in range(nmax + 1):
        for b in range(nmax + 1):
            for c in range(nmax + 1):
                for d in range(nmax + 1):
                    n = a + b + c + d
                    # the WHOLE enumerated range, n >= 1. An earlier version
                    # skipped n < 3, suppressing three exceptions and giving a
                    # published count of seven instead of ten.
                    if n < 1 or n > nmax:
                        continue
                    h = [0, 0, 0, 0]
                    h[ia], h[ib], h[ic], h[idd] = a, b, c, d
                    real = tuple(h) in obs
                    if not claimed(a, b, c, d):
                        continue
                    if reduced_size(a, b, c, d) >= 5:
                        if not real:
                            big_bad.append((a, b, c, d))
                    elif not real:
                        exceptions.append((a, b, c, d))

    report("sufficiency at reduced size >= 5 (the stated claim)",
           not big_bad, str(big_bad[:5]))

    EXPECTED = [(0, 0, 0, 2), (1, 0, 1, 1), (1, 1, 0, 0), (2, 0, 0, 0),
                (2, 0, 0, 2), (2, 0, 2, 2), (2, 1, 1, 1), (2, 2, 0, 0),
                (3, 0, 1, 1), (3, 1, 0, 0)]
    report("exception list below reduced size 5 is exactly as published "
           "(%d of them)" % len(EXPECTED),
           sorted(exceptions) == EXPECTED, str(sorted(exceptions)))
    report("every exception has reduced size <= 4",
           all(reduced_size(*e) <= 4 for e in exceptions),
           str([(e, reduced_size(*e)) for e in exceptions]))
    print("  exceptions (claimed by the criterion, not realizable):")
    for e in sorted(exceptions):
        print("     (a,b,c,d)=%s  n=%d  reduced=%d"
              % (e, sum(e), reduced_size(*e)))
    return obs, exceptions


if __name__ == "__main__":
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    test_subcubic(min(nmax + 1, 7))
    test_two_colour_cycles(nmax)
    test_capacity_obstruction(nmax)
    print("\n" + "=" * 70)
    if FAIL:
        print("FAILURES: %d" % len(FAIL))
        for f in FAIL:
            print("  " + f)
        sys.exit(1)
    print("All example spectra agree with brute-force enumeration.")
