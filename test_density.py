"""Section 14.3: the asymptotic excluded fraction is 1/3.

The realizable direction polytope is  a+b+c+d=1, a,b,c,d>=0, c<=d, b+c<=a.
The formal comparison polytope drops only  c<=d.

Claim: the normalized volume ratio is 2/3, so the excluded fraction relative to
the parity-and-edge-count formal filter is 1/3.

Two independent checks:
  (1) the unimodular substitution predicted in the dossier, giving a ratio of
      weight products;
  (2) direct lattice-point counting at growing size, with the parity cosets
      imposed on both sides.
"""
import sys
from fractions import Fraction

FAIL = []


def check(label, ok, detail=""):
    print("  %-62s %s%s" % (label, "OK" if ok else "FAIL",
                            "" if ok else "  " + detail))
    if not ok:
        FAIL.append(label)


def parities(a, b, c, d):
    """Red degree sum 3a+b+d even; blue degree sum c+d even."""
    return (3 * a + b + d) % 2 == 0 and (c + d) % 2 == 0


def count_at(N, realizable):
    """Lattice points with a+b+c+d = N satisfying the filter."""
    t = 0
    for a in range(N + 1):
        for b in range(N - a + 1):
            for c in range(N - a - b + 1):
                d = N - a - b - c
                if not parities(a, b, c, d):
                    continue
                if b + c > a:
                    continue
                if realizable and c > d:
                    continue
                t += 1
    return t


def main():
    print("Section 14.3: asymptotic density of the realizable cone")
    print("=" * 66)

    print("\n(1) unimodular substitution, derived symbolically")
    print("-" * 66)
    # Derive the slice weights from the polytope DEFINITIONS rather than
    # writing them down. An earlier version hardcoded (1,2,2,1) and (1,2,3,1)
    # and then asserted 4/6 == 2/3, which cannot fail and therefore checked
    # nothing.
    from sympy import symbols, Matrix, expand, Poly, Rational

    a_, b_, c_, d_, u_, v_ = symbols("a b c d u v", nonnegative=True)

    # formal:     a+b+c+d = 1 with a = u+b+c
    expr_f = expand((u_ + b_ + c_) + b_ + c_ + d_)
    pf_poly = Poly(expr_f, u_, b_, c_, d_)
    wf = tuple(int(pf_poly.coeff_monomial(m)) for m in (u_, b_, c_, d_))
    # realizable: additionally d = v+c
    expr_r = expand(expr_f.subs(d_, v_ + c_))
    pr_poly = Poly(expr_r, u_, b_, c_, v_)
    wr = tuple(int(pr_poly.coeff_monomial(m)) for m in (u_, b_, c_, v_))

    # the substitutions must be unimodular
    Sf = Matrix([[1, -1, -1, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
    Sr = Matrix([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, -1, 1]])
    print("  derived formal slice      weights %s  (a = u+b+c)" % (wf,))
    print("  derived realizable slice  weights %s  (d = v+c)" % (wr,))
    check("the a = u+b+c substitution is unimodular", abs(Sf.det()) == 1,
          str(Sf.det()))
    check("the d = v+c substitution is unimodular", abs(Sr.det()) == 1,
          str(Sr.det()))
    pf = wf[0] * wf[1] * wf[2] * wf[3]
    pr = wr[0] * wr[1] * wr[2] * wr[3]
    ratio = Fraction(pf, pr)
    print("  weight products: formal %d, realizable %d" % (pf, pr))
    check("derived volume ratio is 2/3", ratio == Fraction(2, 3), str(ratio))

    print("\n(2) direct lattice-point counting")
    print("-" * 66)
    print("      N      formal   realizable      ratio")
    last = None
    for N in (40, 80, 160, 320, 640):
        f = count_at(N, False)
        r = count_at(N, True)
        last = r / f
        print("  %5d  %10d   %10d   %.6f" % (N, f, r, last))
    print("\n  predicted limit 2/3 = %.6f" % (2 / 3))
    check("counted ratio converges to 2/3 (|err| < 0.01 at N=640)",
          abs(last - 2 / 3) < 0.01, "%.6f" % last)
    check("excluded fraction converges to 1/3",
          abs((1 - last) - 1 / 3) < 0.01, "%.6f" % (1 - last))

    print("\n(2b) lattice-point ratio with NO parity constraint")
    print("-" * 66)
    def count_noparity(N, realizable):
        t = 0
        for a in range(N + 1):
            for b in range(N - a + 1):
                for c in range(N - a - b + 1):
                    d = N - a - b - c
                    if b + c > a:
                        continue
                    if realizable and c > d:
                        continue
                    t += 1
        return t
    last_np = None
    print("      N      formal   realizable      ratio")
    for N in (80, 160, 320, 640):
        f = count_noparity(N, False)
        r = count_noparity(N, True)
        last_np = r / f
        print("  %5d  %10d   %10d   %.6f" % (N, f, r, last_np))
    check("parity-free ratio also converges to 2/3",
          abs(last_np - 2 / 3) < 0.01, "%.6f" % last_np)

    print("\n(3) the parity cosets have equal density on both polytopes")
    print("-" * 66)
    for N in (320, 640):
        f_all = r_all = f_par = r_par = 0
        for a in range(N + 1):
            for b in range(N - a + 1):
                for c in range(N - a - b + 1):
                    d = N - a - b - c
                    if b + c > a:
                        continue
                    f_all += 1
                    if parities(a, b, c, d):
                        f_par += 1
                    if c <= d:
                        r_all += 1
                        if parities(a, b, c, d):
                            r_par += 1
        print("  N=%d  formal parity share %.6f   realizable parity share %.6f"
              % (N, f_par / f_all, r_par / r_all))
        if abs(f_par / f_all - r_par / r_all) > 0.01:
            FAIL.append("parity shares differ at N=%d" % N)
    check("parity shares agree, so parity does not bias the ratio",
          not any(x.startswith("parity shares") for x in FAIL))

    print("\n" + "=" * 66)
    if FAIL:
        print("FAILURES: %s" % FAIL)
        return 1
    print("The 2/3 volume ratio and the 1/3 excluded fraction are confirmed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
