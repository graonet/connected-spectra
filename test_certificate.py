"""Compare the constructive certificate against the brute-force oracle.

For each small model the oracle enumerates graphs directly; the certificate
builds witnesses through the tree/stub/switching route of the proof. The two
must agree on which histograms are achievable.
"""
import sys

from oracle import Model
from certificate import build_witness

FAIL = []
SUMMARY = []

MODELS = {
    "two-colour degree two (14.2)": Model(
        types={"v": 1}, colours={"red": ("v", "v"), "blue": ("v", "v")},
        Q={"v": [(2, 0), (0, 2), (1, 1)]}),
    "capacity obstruction (14.3)": Model(
        types={"v": 1}, colours={"red": ("v", "v"), "blue": ("v", "v")},
        Q={"v": [(3, 0), (1, 0), (0, 1), (1, 1)]}),
    "heterotypic single colour": Model(
        types={"s": 1, "t": 1}, colours={"st": ("s", "t")},
        Q={"s": [(1,), (2,)], "t": [(1,), (2,)]}),
    "heterotypic two colours": Model(
        types={"s": 1, "t": 1},
        colours={"st": ("s", "t"), "ss": ("s", "s")},
        Q={"s": [(1, 0), (0, 1), (1, 1), (2, 0)], "t": [(1, 0), (2, 0)]}),
    "parallel colours, same endpoints": Model(
        types={"v": 1}, colours={"c1": ("v", "v"), "c2": ("v", "v")},
        Q={"v": [(1, 0), (0, 1), (1, 1), (2, 0), (0, 2)]}),
    "zero-degree profile present": Model(
        types={"v": 1}, colours={"e": ("v", "v")},
        Q={"v": [(0,), (1,), (2,)]}),
}


def run(name, model, nmax):
    print("\n%s" % name)
    print("-" * len(name))
    print("  profiles: %s" % (model.profiles,))
    oracle_set = model.connected_spectrum(nmax)
    # The oracle enumerates LABELLED graphs: every assignment of colours to the
    # n(n-1)/2 vertex pairs, and every typing, for each n <= nmax. It collects
    # the SET of histograms, so labelling causes repetition but never changes
    # the set; no isomorphism reduction is performed or needed.
    pairs = nmax * (nmax - 1) // 2
    print("  oracle: %d distinct connected histograms with n <= %d"
          % (len(oracle_set), nmax))
    print("          (labelled enumeration; up to %d^%d colourings x %d^%d "
          "typings at n=%d)"
          % (len(model.colours_order) + 1, pairs, len(model.types), nmax, nmax))

    # candidate histograms: everything with total <= nmax
    import itertools
    k = len(model.profiles)
    cert_set = set()
    for total in range(1, nmax + 1):
        for h in _compositions(total, k):
            if build_witness(model, h) is not None:
                cert_set.add(h)

    missing = sorted(oracle_set - cert_set)
    extra = sorted(cert_set - oracle_set)
    ok = not missing and not extra
    print("  certificate: %d histograms" % len(cert_set))
    SUMMARY.append((name, len(model.profiles), len(oracle_set), len(cert_set)))
    if missing:
        print("  MISSING (oracle realizes, certificate does not): %s"
              % (missing[:6],))
    if extra:
        print("  EXTRA (certificate claims, oracle refutes): %s" % (extra[:6],))
    print("  %s" % ("AGREE" if ok else "DISAGREE"))
    if not ok:
        FAIL.append(name)
    return ok


def _compositions(total, k):
    if k == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in _compositions(total - first, k - 1):
            yield (first,) + rest


if __name__ == "__main__":
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    print("certificate construction vs brute-force oracle (n <= %d)" % nmax)
    print("=" * 62)
    for name, model in MODELS.items():
        run(name, model, nmax)
    print("\n" + "=" * 62)
    print("per-system summary (n <= %d, labelled enumeration)" % nmax)
    print("  %-34s %8s %8s %8s" % ("system", "profiles", "oracle", "cert"))
    for nm, np_, no, nc in SUMMARY:
        print("  %-34s %8d %8d %8d" % (nm, np_, no, nc))
    print("=" * 62)
    if FAIL:
        print("DISAGREEMENTS: %s" % FAIL)
        sys.exit(1)
    print("Certificate and oracle agree on every model tested.")
