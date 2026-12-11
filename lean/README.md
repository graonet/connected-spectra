# Lean formalization

A Lean 4 + Mathlib development covering three results of the paper. The
protected switching lemma is **complete**; the certificate equivalence and the
chemical exponent are **in progress**.

## Status

| file | lines | results | open |
|------|-------|---------|------|
| `Basic.lean` | 398 | 10 | — |
| `Switching.lean` | 1290 | 52 | — |
| `Certificate.lean` | 60 | 4 | 2 `sorry` |
| `Chemistry.lean` | 136 | 19 | 5 `sorry` |

No `native_decide` and no `unsafe`. The seven remaining `sorry`s are listed
below by name.

**Axiom check.** `axioms.txt` records `#print axioms` for the 49 completed
declarations. Every one depends on exactly the three standard Lean axioms —
`propext`, `Classical.choice`, `Quot.sound` — and **none depends on
`sorryAx`**, which is the machine-checkable statement that nothing in the
completed part is assumed. In particular:

```
'ConnectedSpectra.TGraph.protected_switching' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```

Regenerate it by adding `#print axioms ConnectedSpectra.TGraph.protected_switching`
to the end of `Switching.lean`.

## Complete

### The model — `Basic.lean`

Local constraint systems, typed coloured multigraphs carried as
`Multiset (E × Sym2 V)`, incidence counts in which a loop counts twice,
simplicity across all colours as a *predicate* rather than a type (the whole
point of the switching lemma is to repair a multigraph, so `SimpleGraph` cannot
be the base type), admissibility, histograms, `Realizable` and `spectrum`.

### Protected switching — `Switching.lean`

```
theorem protected_switching
    (G H : TGraph L V) (Δ : ℕ)
    (hsub : H.edges ≤ G.edges) (hHsimple : H.IsSimple)
    (hdeg : ∀ v, G.deg v ≤ Δ) (hlegal : ∀ p ∈ G.edges, G.LegalEdge p)
    (habund : ∀ e, (G.unprot H e).card = 0 ∨
                   switchThreshold Δ ≤ (G.unprot H e).card) :
    ∃ G', G'.typing = G.typing ∧ G'.IsSimple ∧ H.edges ≤ G'.edges ∧
          (∀ e v, G'.inc e v = G.inc e v) ∧
          (∀ p ∈ G'.edges, G'.LegalEdge p)
```

This is Theorem 3.1 of the paper with its hypotheses and conclusion unchanged:
the protected subgraph survives, every per-colour incidence count is preserved,
endpoint legality is preserved, and the result is simple across all colours.
The proof is strong induction on the potential

```
Φ(G) = #loops + Σ_{s not a loop} (mult(s) - 1)
```

with the counting step `|W| ≤ 2Δ-2` and `Δ|W| = switchThreshold Δ - 1`.

## In progress

### `Certificate.lean`

| theorem | state |
|---------|-------|
| `certificate_of_realizable` | `sorry` — necessity: spanning tree, rare/abundant split |
| `realizable_of_certificate` | `sorry` — sufficiency: stub matching, then `protected_switching` |
| `realizable_iff_certificate` | follows from the two above |
| `spectrum_eq_certificates` | follows |

The `Certificate` structure itself is complete. Note that this biconditional
needs neither Parikh's theorem nor Presburger arithmetic: those enter only
afterwards, to deduce that the set of certifiable histograms is semilinear.

### `Chemistry.lean`

Machine-checked by `decide`: the alphabet has 19 colours splitting 10/8/1 by
bond order; `SaturatesBoth = {O=S, S=S}`; 17 allowed colours and 16 fragments;
every fragment endpoint lies in its bond, keeps room for its connector and
respects every valence ceiling; the chain carbon stays within valence; each
connector is allowed, differs from its fragment and has strictly lower rank
(the triangularity used by the independence argument).

| theorem | state |
|---------|-------|
| `generators_independent` | `sorry` — triangularity of the 17×17 matrix |
| `comp_injective` | `sorry` — follows from the above |
| `R_upper` | `sorry` |
| `R_lower` | `sorry` |
| `ratio_identity` | `sorry` — binomial algebra |

## Not targeted

The main theorem's conclusion — that the spectrum is **effectively
semilinear** — is not formalized. Mathlib has no semilinear sets or Presburger
arithmetic, no Parikh's theorem (`ContextFreeGrammar` exists; the theorem does
not), no tree automata, and no Erdős–Gallai, which Proposition 6.1 uses.
`realizable_iff_certificate` is the mathematical core; the semilinearity
wrapper would sit on top of it.

## Building

```bash
cd lean
lake exe cache get   # prebuilt Mathlib; without it the build takes hours
lake build
```

`.lake/` is around 5 GB and is not committed. `lake-manifest.json` is, and
pins the exact Mathlib revision the proofs were checked against.

## Relation to the paper

The paper does not cite this development, and this branch is outside `main`
and outside the `v1.0` release. A machine-checked Theorem 3.1 is a fact about
this repository, not a claim made in the manuscript.
