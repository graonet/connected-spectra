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

A Lean 4 + Mathlib development lives on the `lean-formalization` branch, in
`lean/`. The **protected switching lemma (Theorem 3.1) is fully proved**:
`Switching.lean`, 52 results, no `sorry`, with the statement's hypotheses and
conclusion unchanged from the paper. `lean/axioms.txt` records `#print axioms`
for all 49 completed declarations: every one depends on exactly `propext`,
`Classical.choice` and `Quot.sound`, and none on `sorryAx`. The model in `Basic.lean` is likewise complete.

In progress: the certificate equivalence of Section 4.6 (2 `sorry`) and the
chemical exponent of Section 7 (5 `sorry`, with the alphabet, the two forbidden
colours, the sixteen fragments and all valence checks already machine-checked
by `decide`).

Not targeted: effective semilinearity itself, which would need semilinear sets,
Presburger arithmetic, Parikh's theorem and tree automata — none of which
Mathlib has. See `lean/README.md`.

The branch is outside `main` and outside `v1.0`, and the manuscript does not
cite it.

## Open gates

1. The full text of Charatonik and Witkowski (ACM ToCL 2016) is paywalled with
   no repository copy and was not read; the thesis containing the same material
   is not deposited either. See the manuscript's closing section for the
   indirect evidence that was obtained.
2. No systematic treatment of connected realizability for edge-coloured degree
   sequences was located, but the search is not a proof of absence.
3. No independent peer review of the proofs.

The manuscript is ready for review. It is not claimed to be ready for
submission until gate 1 closes.
