# Lean formalization

A Lean 4 + Mathlib development, complete and machine-checked: the main
theorem, the protected switching lemma, the certificate equivalence, Parikh's
theorem for these grammars, the chemical exponent, and effectiveness: a
computable semilinear presentation of the connected spectrum, proved sound and
complete. No `sorry` remains.

## Status

| file | lines | results | open |
|------|-------|---------|------|
| `Basic.lean` | 398 | 10 | — |
| `Switching.lean` | 1290 | 52 | — |
| `Certificate.lean` | 882 | 32 | — |
| `Semilinear.lean` | 477 | 27 | — |
| `TreeAutomata.lean` | 147 | 6 | — |
| `Parikh.lean` | 1283 | 63 | — |
| `MainTheorem.lean` | 332 | 8 | — |
| `CertificateEncoding.lean` | 4435 | 218 | — |
| `Chemistry.lean` | 1605 | 53 | — |
| `EffectiveDiophantine.lean` | 431 | 13 | — |
| `EffectiveSystems.lean` | 239 | 9 | — |
| `EffectiveGrammar.lean` | 403 | 12 | — |
| `EffectiveBalances.lean` | 460 | 15 | — |
| `EffectiveFinite.lean` | 462 | 10 | — |
| `EffectiveSpectrum.lean` | 508 | 24 | — |

No `native_decide`, no `unsafe`, no added axioms.

> **Counting `sorry` is not enough.** A proof that fails to elaborate is
> filled with `sorryAx` and leaves no `sorry` in the file. After editing, run
> `lake build 2>&1 | tee lean_errors.log` and read the axiom report, not the
> sources.

**Axiom check.** `axioms.txt` records `#print axioms` for 506 declarations
across all fifteen modules, 52 of them in the six `Effective*.lean` modules.
Every one depends only on the three standard Lean axioms — `propext`,
`Classical.choice`, `Quot.sound` — or a subset of them (eight use none), and **none depends on `sorryAx`**, which is
the machine-checkable statement that nothing reported there is assumed. The
development now has **no open goals**: no `sorry` remains anywhere.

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

## The chemical corollary — `Chemistry.lean`

Machine-checked by `decide`: the alphabet has 19 colours splitting 10/8/1 by
bond order; `SaturatesBoth = {O=S, S=S}`; 17 allowed colours and 16 fragments;
every fragment endpoint lies in its bond, keeps room for its connector and
respects every valence ceiling; the chain carbon stays within valence; each
connector is allowed, differs from its fragment and has strictly lower rank.

```
theorem R_bounds (S : ℕ) (hS : 2 ≤ S) :
    Nat.choose ((S + 1) / 3 + 16) 16 ≤ R S ∧ R S ≤ Nat.choose (S + 16) 16
```

The asymptotic form is stated in Mathlib's own `Asymptotics.IsTheta`, along
`Filter.atTop` on ℕ after coercion to ℝ:

```
theorem R_isTheta     : IsTheta atTop (fun S => (R S : ℝ)) (fun S => (S : ℝ) ^ 16)
theorem F_isTheta     : IsTheta atTop (fun S => (F S : ℝ)) (fun S => (S : ℝ) ^ 18)
theorem ratio_isTheta : IsTheta atTop (fun S => (R S : ℝ) / (F S : ℝ))
                                      (fun S => ((S : ℝ) ^ 2)⁻¹)
```

They follow from `R_power_bounds` and `F_power_bounds`, explicit two-sided
polynomial bounds valid for `S ≥ 18`.

Both bounds are proved, as are `generators_independent` (triangularity of the
17×17 generator matrix), `comp_injective` and `ratio_identity` — the last
without `Classical.choice`. `R S` counts bond-colour compositions realized by
connected admissible graphs with `S` edges; it counts compositions, not graphs
and not molecules.


## Towards semilinearity — complete but not yet assembled

Mathlib has no semilinear sets, no Presburger arithmetic, no Parikh's theorem
(`ContextFreeGrammar` exists; the theorem does not) and no tree automata, so
these are built here. All of the following is machine-checked.

`Semilinear.lean` — `LinearPresentation`, `denote`, `IsSemilinear`; closure
under translation (`semilinear_translate`), under images along additive maps
(`LinearPresentation.map`), and under intersection with fibres of a group
homomorphism (`semilinear_inter_fibre`, `diophantine_fibre_semilinear`). This
is the closure machinery that Section 4.5 uses to impose the residual balance
equations and then project.

`TreeAutomata.lean` — grammars, derivations, production and label histograms,
and the two conditions that characterize which production multisets come from
a derivation: the flow equations (`tree_balance`, `forest_balance`) and
accessibility (`tree_accessible`, `forest_accessible`). This is the
characterization discussed in the paper's remark on
Verma–Seidl–Schwentick.

`CertificateEncoding.lean` — the encoding itself: local labels and marks, the
rare configuration, `certificateGrammar`, `AcceptedDerivation`, and the
construction `acceptedGraph` together with `acceptedGraph_isTree`, which shows
that an accepted derivation yields a spanning tree.

The reduction from graphs to grammar derivations is now **complete**:

```
theorem realizable_iff_accepted (h : Histogram L) :
    Realizable L h ↔ ∃ (C : RareConfig L) (d : AcceptedDerivation C)
                       (rab : L.E → ℕ),
      HistogramBalances d.histogram rab ∧ histogramProfile d.histogram = h
```

A histogram is realizable by a connected admissible graph exactly when some
accepted derivation of the certificate grammar has a label histogram that
satisfies the residual balance equations and projects to it. Everything
graph-theoretic is done.

Parikh's theorem is now proved for the grammars used here, in `Parikh.lean`:

```
theorem label_histograms_semilinear (s : Q) :
    IsSemilinear {y : A → ℕ | ∃ d : G.Tree s, G.labelHistogram d = y}
```

for any grammar with `Q`, `P`, `A` finite. The route is the one the paper
describes: the production histograms of derivation trees are characterized by
the flow equations together with accessibility, each fixed support contributes
a semilinear piece (`balanced_fixed_support_semilinear`), the union over
supports is finite, and the label histograms are the image under
`labelMap`. Mathlib has none of this.

## The main theorem

`MainTheorem.lean` closes it:

```
theorem spectrum_semilinear (L : LCS) : Arithmetic.IsSemilinear (spectrum L)
```

where `spectrum L` is, from `Basic.lean`, the set of profile histograms of
connected admissible graphs. The proof composes `spectrum_eq_profile_image`
with `semilinear_image` and `balancedAccepted_semilinear`, which in turn rest
on `realizable_iff_accepted` and `label_histograms_semilinear`.

## Effectiveness

`spectrum_semilinear` is existential:

```
IsSemilinear S := ∃ P : SemilinearPresentation I, denote P = S
```

The paper claims more — that the presentation is *computable* from the input.
The six `Effective*.lean` modules prove that form with a function rather than
an existential:

```
def computeSpectrum : SemilinearPresentation L.Profile
theorem computeSpectrum_correct : denote D.computeSpectrum = spectrum L
```

`D : LCSLists L` supplies explicit enumerations of the types and colours of
`L`; nothing else is assumed. The pipeline is: bounded Diophantine fibres
(`EffectiveDiophantine`), linear systems over presentations
(`EffectiveSystems`), Parikh images of finite grammars (`EffectiveGrammar`),
balance equations (`EffectiveBalances`), finite enumerations
(`EffectiveFinite`), and the assembly with Boolean checkers for every
certificate predicate (`EffectiveSpectrum`). No definition is
`noncomputable`; the correctness *proofs* still use `Classical.choice`, the
functions do not need it to run.

`computeSpectrumIndexed` and `exportSpectrum` give the same presentation as
plain lists of natural-number vectors. The `#eval` lines at the end of
`EffectiveSpectrum.lean` run the whole pipeline on the smallest system (one
type, no colours): the only connected admissible graph is an isolated vertex
and the computed presentation is the single point `[1]`. This is a smoke
test of executability; the construction is correctness-first and makes no
claim of efficiency.

Also not targeted: Erdős–Gallai, which Proposition 6.1 of the paper uses.

## Building

```bash
cd lean
lake exe cache get   # prebuilt Mathlib; without it the build takes hours
lake build 2>&1 | tee lean_errors.log
grep -E "error|sorryAx" lean_errors.log    # expect nothing
```

`.lake/` is around 5 GB and is not committed. `lake-manifest.json` is, and pins
the exact Mathlib revision the proofs were checked against.

## Relation to the paper

The paper does not cite this development. A machine-checked Theorem 3.1 and a
machine-checked Section 4.6 equivalence are facts about this repository, not
claims made in the manuscript.
