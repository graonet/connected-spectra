# Arithmetic spectra of connected graphs with local incidence constraints

Manuscript, proofs and reproduction package. This supersedes the *Zombie
Compositions* preprint (arXiv:2606.21363v3) as the author's statement on
chemical composition space; it does **not** revisit that preprint's
assembly-index results, and it carries over none of its toric-matroid or
chemical-space-growth claims.

## The single thesis

For an arbitrary finite system of typed vertex profiles and edge colours, the
set of profile histograms of **connected** simple admissible graphs is
effectively semilinear.

The *disconnected* version of that statement is an immediate consequence of
Kopczynski and Tan's 2015 semilinearity theorem for two-variable counting
spectra (their Corollary 9.1). Connectivity is not expressible in that logic.
Supplying it — via a protected switching lemma and rooted spanning-tree
certificates — is the contribution.

## Layout

| file | what it is |
|------|------------|
| `manuscript/connected_spectra.tex`, `.pdf` | the manuscript |
| `oracle.py` | brute-force enumeration of typed coloured graphs; the independent reference |
| `switching.py` | the protected switching lemma, plus randomized stress testing |
| `certificate.py` | the constructive route of the proof: tree, stub matching, switching |
| `chemistry.py` | the nineteen-colour alphabet and the fragment construction |
| `test_*.py` | the checks |
| `run_all.sh` | runs everything, writes `logs/` |

## Repository

`https://github.com/graonet/connected-spectra`

The version accompanying the manuscript is tag **`v1.0`**.

## Reproducing

```bash
bash run_all.sh        # bash, not python3
```

Verified on Python 3.10.12 with sympy 1.14.0 and numpy 1.26.4 (see
`requirements.txt`). Exits non-zero on any disagreement; the current run has 45
checks, all passing.

## What is verified, and what is not

Verified against brute force: the three exact spectra of Section 6, the
switching lemma (697 typed instances, 3759 swaps, plus targeted edge cases),
the constructive certificate against the enumeration oracle on six systems, the
chemical alphabet and fragment construction, and the 2/3 volume ratio by three
routes.

**Not** implemented: the tree automaton, the Parikh step and the Presburger
projection (Sections 4.3-4.5). The certificate tests exercise the constructive
content of the sufficiency proof by searching for a decorated tree directly.

## Lean formalization

A Lean 4 + Mathlib development in `lean/`. Two results are complete and
machine-checked:

- **the protected switching lemma** (Theorem 3.1), hypotheses and conclusion
  unchanged from the paper;
- **the equivalence between tree certificates and connected realizations**
  (Section 4.6), `Realizable L h ↔ HasCertificate L h`, in both directions.

That equivalence is the mathematical core of the main theorem. It needs neither
Parikh's theorem nor Presburger arithmetic; those enter only afterwards, to
deduce semilinearity from it.

`lean/axioms.txt` records `#print axioms` for all 92 declarations of
`Basic`, `Switching` and `Certificate`: every one depends on exactly `propext`,
`Classical.choice` and `Quot.sound`, and none on `sorryAx`. Counting `sorry` in
the sources is not enough — a proof that fails to elaborate is filled with
`sorryAx` and leaves no `sorry` behind — so the axiom report is the thing to
read.

Also machine-checked: the full reduction from graphs to grammar derivations
(`realizable_iff_accepted`), plus the infrastructure it rests on — semilinear
sets with their closure properties, tree automata with the flow and
accessibility conditions, and the certificate encoding. Mathlib has none of
these, so they are built here. 343 declarations, all on the three standard
axioms, none on `sorryAx`.

Parikh's theorem is now proved for these grammars
(`label_histograms_semilinear`), by the flow-equations-plus-accessibility
route. 399 declarations, all on the three standard axioms, none on `sorryAx`.

The main theorem is **not** yet assembled: every piece is present, but no
theorem currently states that the spectrum is semilinear.

In progress: that assembly, and the chemical exponent of Section 7 (5 `sorry`).
See `lean/README.md`.

The manuscript does not cite this development.

## Open gates

1. No systematic treatment of connected realizability for edge-coloured degree
   sequences was located, but the search is not a proof of absence.
2. No independent peer review of the proofs.

The manuscript is ready for review.
