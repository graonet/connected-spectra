# Revision against `connected_spectra_revision_checklist.md`

Each item maps to the revised section and the evidence for it. Nothing is
marked done without evidence; three items are explicitly **not** closed.

## P0 — blocking mathematical and novelty issues

| item | status | where | evidence |
|------|--------|-------|----------|
| Prop 5.4: rational coefficients, zero periods | **done** | Prop 5.4 proof | Zero periods now discarded before the argument, and pieces with no periods omitted. The converse clears denominators of the *coefficients* `λ_i` of a rational solution to `u = Σ λ_i p_ji` (a feasible rational linear system has a rational solution), not of the coordinates of `u`. |
| Prop 6.2: false nonconvexity claim | **done** | after Prop 6.2 | The old sentence said the direction set "is not a single polytope". It is: the whole 2-simplex. Verified numerically — 20 000 random simplex points approximated to worst L1 error 1.6e-04 by spectrum members with `r` positive and even (`r = 2` when the limiting frequency is zero). Nonconvexity now illustrated by *removing* `R`, which leaves two isolated points. |
| Prop 6.4: necessity for multigraphs | **done** | Prop 6.4 proof | Necessity no longer invokes Prop 6.1, which concerns simple graphs, since the contraction may create loops or parallel edges. Derived directly: `n' = a+b+c+(d−c)/2`, red degree sum `3a+b+d`; handshake gives `a+b+c` even (using `c+d` even); `m' ≥ n'−1` rearranges to `b+c ≤ a+2`. Both valid for multigraphs. Prop 6.1 is used only for sufficiency at `n' ≥ 5`, and the expansion step now explains why simplicity and connectivity survive. |
| Small exceptions and Prop 6.1 | **done** | Prop 6.1, Example 6.3, §9 | Range stated explicitly as total original size ≤ 6. The list is ten, not seven — an undocumented `n < 3` filter in `test_examples.py` had suppressed three. The claim is now that these are the exceptions *in that range*, not for every reduced size below five. Empty histogram excluded throughout (enumeration starts at `n = 1`). |
| Prop 6.5: lattice volume and parity cosets | **done** | Prop 6.5 proof | Rewritten in common lattice coordinates: eliminate `u = a−b−c`, giving `2b+2c+d ≤ 1` and, after `v = d−c`, `2b+3c+v ≤ 1`; coordinate volumes `1/(3!·4)` and `1/(3!·6)`; both substitutions have determinant one; ratio 2/3. Parity cosets shown common for either parity of the total size. "1/3 relative to the parity-and-edge-count filter" stated explicitly. |
| Formal automaton transitions and exactness induction | **done** | §4.3 | Transitions now written as five explicit conditions (label legality including zero rare residual for unmarked vertices; child parent-flags and the incidence they consume; coordinatewise incidence equation; block disjointness and union; no rare edge duplicating a tree edge). Zero-child and singleton cases included. Two induction claims stated and proved: each block occurs exactly once, and tree-plus-rare-edges is simple across all colours. |
| Remark 3.3 and switching wording | **done** | Remark 3.3, Thm 3.1, proof | The false assertion that every bounded-degree multigraphic sequence has a simple realization is deleted; `(2,2)` is given as the counterexample. Protected simplicity now says *at most one edge in total per unordered pair*, counting all colours. The vague "not all coincident" is replaced by the precise argument that `{u,y} = {x,v}` forces `u = v` and `x = y`, since `{u,v} ∩ {x,y} = ∅`. |
| Read Charatonik & Witkowski (2016) | **NOT CLOSED** | Discussion, "What remains unresolved" | Full text not obtained. Routes tried and their outcomes are recorded below. Evidence now cited is indirect but read: the authors' own 2018 reworking contains no occurrence of *semilinear*, *Presburger*, *spectrum* or *histogram*, and imports its numerical core as a guess-and-check decision procedure; the archived referee reports on the corresponding thesis chapter describe its result as decidability of finite satisfiability. No priority claim is made. |
| Related-work comparison and bibliography | **partly done** | §1 | Benedikt–Kostylev–Tan added as a second antecedent covering the disconnected ground: effectively computable existential Presburger formulas for achievable cardinality vectors of 1-type × behaviour classes. Cited without a lemma number, because arXiv and journal numbering differ and we verified only the content. |

## P1 — quantitative and reproducibility

| item | status | evidence |
|------|--------|----------|
| Improve lower bound to `floor((S+1)/3)` | **done** | `chemistry.py:kappa_max`. Tested feasible with `κ+1` infeasible for every `S` in 2..499, and graphs built at the boundary `κ` for `S ∈ {2,3,7,20,61,200}`. Manuscript now states `binom(floor((S+1)/3)+16,16) ≤ R(S) ≤ binom(S+16,16)` for `S ≥ 2`. Slope prediction updated from `16 − 544/S` to `16 − 408/S`. |
| Audit alphabet, fragments, matrix, filter | **done** | 19 colours = 10+8+1; only O=S and S=S saturate both endpoints; 16 fragments split 9 single / 6 double / 1 triple. §9 previously said "all seven doubles" — wrong: eight doubles in the alphabet less the two forbidden is six. Corrected against the logs, not the prose. |
| Re-run all scripts, preserve logs | **done** | `logs/`, regenerated after every edit. |
| Repository URL, version, per-system counts | **partly done** | Per-system distinct-histogram counts added (18, 12, 7, 7, 39, 8) and reported in §9. Python 3.10.12, sympy 1.14.0, numpy 1.26.4 recorded. **Repository URL and immutable tag still to be supplied** — the code is not yet pushed. |
| Computational coverage and oracle independence | **done** | §9 states that the oracle enumerates *labelled* graphs with no isomorphism reduction; that soundness holds by construction because the builder's final admissibility check is the oracle's own routine, so only completeness is genuinely tested; and that the automaton, Parikh step and Presburger projection are not implemented. |

## P2 — editorial

| item | status |
|------|--------|
| Replacement abstract | **done**, used verbatim from the checklist |
| Remove unbounded-degree and defensive prose | **done** — "unbounded-degree structures" replaced; "We claim no new technique" and "We state the boundary plainly" removed; section retitled "Relation to known results"; the Čibej comparison no longer rests on a degree-bound distinction |
| Integrate Open gates into Discussion | **done** — now §8 "What remains unresolved"; the standalone section is gone |
| Corollaries 5.2, 5.3, 5.5 | **done** — 5.2 distinguishes coordinate projections from Presburger-definable images and counts distinct output vectors; 5.3 specifies `m ≥ 1` and the univariate denominator form; 5.5 retains the infinite-set assumption |
| Compile cleanly, check references | **done** — 18 pages, zero errors, zero undefined references |
| Independent final review | **not done** — not performed for this revision |

## Items deliberately not acted on

- Cut sufficiency: not reopened, per the checklist.
- Exact quasipolynomial coefficients and period: not claimed.
- Assembly index, molecules, isomer counts, stability, synthesis: no claims.

## Charatonik & Witkowski — routes attempted

Obtained and read: the 2018 LPAR-22 paper in full (open access); both archived
referee reports on Witkowski's 2015 thesis; Kopczyński–Tan and
Benedikt–Kostylev–Tan arXiv full texts; Charatonik–Witkowski LMCS 2016
(a different paper, no semilinear content).

Not obtained: the 2016 ToCL paper, the LICS 2013 version, and the thesis
itself. The thesis is identified — *Complexity of some logics extended with
monadic Datalog programs*, Wrocław, defended 20 October 2015 — but only the
abstract and referee reports are deposited, and the abstract PDF was
unreachable. CORE, BASE, OpenAIRE, CiteSeerX, Google Scholar and the Internet
Archive all failed for access reasons rather than returning negatives, so they
should be treated as untested.

Realistic remaining routes: institutional ACM DL access, or writing to the
authors for an author copy.
