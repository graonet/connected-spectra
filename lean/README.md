# Lean formalization

A Lean 4 + Mathlib development. The **protected switching lemma** and the
**equivalence between tree certificates and connected realizations** are
complete and machine-checked. The chemical exponent is in progress.

## Status

| file | lines | results | open |
|------|-------|---------|------|
| `Basic.lean` | 398 | 10 | — |
| `Switching.lean` | 1290 | 52 | — |
| `Certificate.lean` | 882 | 32 | — |
| `Chemistry.lean` | 136 | 19 | 5 `sorry` |

No `native_decide`, no `unsafe`, no added axioms.

**Axiom check.** `axioms.txt` records `#print axioms` for all 92 declarations
of `Basic`, `Switching` and `Certificate`. Every one depends on exactly the
three standard Lean axioms — `propext`, `Classical.choice`, `Quot.sound` — and
**none depends on `sorryAx`**, which is the machine-checkable statement that
nothing in those three modules is assumed. `Chemistry` is not in the report
because it is not yet closed.

Counting `sorry` in the sources is *not* sufficient: when a proof fails to
elaborate, Lean fills the declaration with `sorryAx` and no `sorry` appears in
the file. The axiom report is the thing to read.

## Complete

### The model — `Basic.lean`

Local constraint systems; typed coloured multigraphs carried as
`Multiset (E × Sym2 V)`; incidence counts in which a loop counts twice;
simplicity across all colours as a *predicate* rather than a type, since the
whole point of the switching lemma is to repair a multigraph, so `SimpleGraph`
cannot be the base type; admissibility; histograms; `Realizable` and
`spectrum`.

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

Theorem 3.1 of the paper, hypotheses and conclusion unchanged. Strong induction
on the potential `Φ(G) = #loops + Σ_{s not a loop} (mult(s) - 1)`, with the
counting step `|W| ≤ 2Δ-2` and `Δ|W| = switchThreshold Δ - 1`.

### Certificate equivalence — `Certificate.lean`

```
theorem realizable_iff_certificate (h : Histogram L) :
    Realizable L h ↔ HasCertificate L h

theorem spectrum_eq_certificates : spectrum L = {h | HasCertificate L h}
```

This is the exactness half of Section 4.6: a histogram is realizable by a
connected admissible graph exactly when it admits a tree certificate.
`Realizable` requires `Admissible ∧ Connected`, and the `Certificate` structure
carries `tree_isTree`, which is what delivers connectivity on the way back.

Both directions are closed:

- `certificate_of_realizable` — necessity: spanning tree, rare/abundant split.
- `realizable_of_certificate` — sufficiency: stub matching into a multigraph,
  then `protected_switching` repairs it while preserving the spanning tree.

Note that this biconditional needs neither Parikh's theorem nor Presburger
arithmetic. Those enter only afterwards, to deduce that the set of certifiable
histograms is semilinear.

## In progress — `Chemistry.lean`

Machine-checked by `decide`: the alphabet has 19 colours splitting 10/8/1 by
bond order; `SaturatesBoth = {O=S, S=S}`; 17 allowed colours and 16 fragments;
every fragment endpoint lies in its bond, keeps room for its connector and
respects every valence ceiling; the chain carbon stays within valence; each
connector is allowed, differs from its fragment and has strictly lower rank.

| theorem | state |
|---------|-------|
| `generators_independent` | `sorry` — triangularity of the 17×17 matrix |
| `comp_injective` | `sorry` — follows from the above |
| `R_upper` | `sorry` |
| `R_lower` | `sorry` |
| `ratio_identity` | `sorry` — binomial algebra |

## Not targeted

Effective semilinearity itself is not formalized. Mathlib has no semilinear
sets or Presburger arithmetic, no Parikh's theorem (`ContextFreeGrammar`
exists; the theorem does not), no tree automata, and no Erdős–Gallai, which
Proposition 6.1 uses. `realizable_iff_certificate` is the mathematical core;
the semilinearity wrapper would sit on top of it.

## Building

```bash
cd lean
lake exe cache get   # prebuilt Mathlib; without it the build takes hours
lake build 2>&1 | tee lean_errors.log
grep -E "error|sorryAx" lean_errors.log    # expect nothing but Chemistry
```

`.lake/` is around 5 GB and is not committed. `lake-manifest.json` is, and pins
the exact Mathlib revision the proofs were checked against.

## Relation to the paper

The paper does not cite this development. A machine-checked Theorem 3.1 and a
machine-checked Section 4.6 equivalence are facts about this repository, not
claims made in the manuscript.
