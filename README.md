<div align="center">

# Arithmetic Spectra of Connected Graphs
### with Local Incidence Constraints

**Local rules. Global connectivity. Arithmetic structure.**

[![Lean](https://img.shields.io/badge/Lean-4.14.0-34495e)](lean/README.md)
[![Mathlib](https://img.shields.io/badge/Mathlib-formal%20proofs-5865a8)](lean/README.md)
[![Parikh](https://img.shields.io/badge/Parikh-machine%20checked-238636)](lean/README.md)
[![Audit](https://img.shields.io/badge/audited%20declarations-506-238636)](lean/axioms.txt)
[![Python](https://img.shields.io/badge/Python-45%20checks%20passing-3776ab)](#reproduce-the-experiments)
[![Status](https://img.shields.io/badge/main%20theorem-machine%20checked-238636)](#formal-verification)
[![arXiv](https://img.shields.io/badge/arXiv-2612.16420-b31b1b)](https://arxiv.org/abs/2612.16420)

[Read the paper on arXiv](https://arxiv.org/abs/2612.16420) · [Without mathematics](EXPLAINED.md) · [Lean development](lean/README.md) · [Reproduce](#reproduce-the-experiments)

</div>

---

## One question. One theorem.

Can we describe the possible compositions of a connected graph using only a finite collection of local incidence rules?

> **Main theorem (manuscript).** For any finite system of typed vertex profiles and edge colours, the set of profile histograms of connected, simple, admissible graphs is effectively semilinear.

In other words, a potentially infinite universe of connected graphs admits a finite arithmetic description of its possible histograms. This is a statement about realizability, not an enumeration of individual graphs.

The disconnected analogue follows from Kopczyński and Tan's 2015 theorem on two-variable counting spectra (Corollary 9.1). Connectivity is not expressible in that logic in general. Our contribution is to handle it explicitly through protected switching and rooted spanning-tree certificates.

## What this project contributes

| Contribution | Why it matters |
| :-- | :-- |
| **Protected switching** | Repairs loops and repeated vertex pairs while preserving typed incidences and a designated simple subgraph, under the abundance hypotheses. |
| **Exact tree certificates** | Replaces global connected realizability with a tree, rare edges and balanced residual incidences. Both directions are proved. |
| **Finite grammar encoding** | Encodes the certificates using finite local labels, states and productions. |
| **A self-contained Parikh formalization** | Proves the flow-plus-accessibility characterization and semilinearity of label histograms for finite tree grammars in Lean. |
| **Arithmetic infrastructure** | Develops semilinear presentations, closure properties and nonnegative Diophantine fibres using Dickson's lemma. |
| **Chemical composition asymptotics** | Establishes a sharp growth exponent for connected bond-count recipes in a specified nineteen-colour valence model. |

## Anatomy of the proof

```mermaid
flowchart TD
    G[Connected typed simple graphs] <-->|Exact equivalence| C[Spanning-tree certificates]
    S[Protected switching] --> C
    C <-->|Finite encoding and residual balances| T[Finite tree grammars]
    T --> P[Parikh: production and label histograms]
    D[Dickson lemma and Diophantine fibres] --> P
    P --> R[Residual arithmetic constraints]
    D --> R
    R --> H[Projection to profile histograms]
    H --> M[Semilinear spectrum]
```

The diagram describes the manuscript's proof. Every arrow in it is formalized, up to and including the semilinear spectrum, and no `sorry` remains. *Effectiveness* is formalized too: the semilinear presentation is **computed** from the input by an executable Lean function, with machine-checked soundness and completeness.

## Formal verification

<div align="center">

| **506** | **0** | **45** |
| :---: | :---: | :---: |
| audited Lean declarations | depending on `sorryAx` | passing Python checks |

</div>

The Lean development goes beyond translating the paper's graph lemmas: it builds the arithmetic and grammar machinery needed to prove Parikh's theorem in the form used here. Every audited declaration rests on the three standard axioms `propext`, `Classical.choice` and `Quot.sound`, or a subset of them, and on nothing else.

| Module | Milestone | Status |
| :-- | :-- | :-- |
| `Basic.lean` | Typed graphs, profiles, histograms | ✅ Checked |
| `Switching.lean` | `protected_switching` | ✅ Checked |
| `Certificate.lean` | `realizable_iff_certificate` | ✅ Checked |
| `Semilinear.lean` | Arithmetic closure and Diophantine fibres | ✅ Checked |
| `TreeAutomata.lean` | Finite tree grammar infrastructure | ✅ Checked |
| `CertificateEncoding.lean` | `realizable_iff_accepted` | ✅ Checked |
| `Parikh.lean` | `productionHistogram_iff`, `label_histograms_semilinear` | ✅ Checked |
| `MainTheorem.lean` | `spectrum_semilinear` | ✅ Checked |
| `Chemistry.lean` | `R_bounds`, `R_isTheta`, `F_isTheta`, `ratio_isTheta` | ✅ Checked |
| `Effective*.lean` (6 modules) | `computeSpectrum`, `computeSpectrum_correct` | ✅ Checked |

### The main theorem

```
theorem spectrum_semilinear (L : LCS) : Arithmetic.IsSemilinear (spectrum L)
```

For any finite system of typed vertex profiles and edge colours, the set of profile histograms of connected, simple, admissible graphs is semilinear — proved, not assumed, and resting on nothing but `propext`, `Classical.choice` and `Quot.sound`.

### Effectiveness

```
def computeSpectrum : SemilinearPresentation L.Profile
theorem computeSpectrum_correct : denote D.computeSpectrum = spectrum L
```

The paper states the result as *effectively* semilinear, and Lean now proves that form. `computeSpectrum` is an ordinary executable definition — no `noncomputable`, no `native_decide` — that builds the presentation from the system `L` and explicit enumerations of its types and colours. `computeSpectrum_correct` is an equality of sets, so it gives soundness and completeness at once. The function runs end to end under `#eval` on a minimal system (one isolated vertex, sole histogram `[1]`); it is a correctness-first construction, not an efficient algorithm.

### A theorem inside the theorem

The Parikh development proves that a production histogram comes from a derivation tree exactly when it satisfies the flow equations and its active productions are accessible from the start state. It constructs a complete execution, reconstructs a derivation tree, then proves semilinearity by taking a finite union over accessible supports and projecting to label histograms.

This is reusable mathematical infrastructure, not an assumed Parikh axiom.

See [the Lean README](lean/README.md) and [the axiom report](lean/axioms.txt).

A successful build is **not** the audit. When a proof fails to elaborate, Lean fills the declaration with `sorryAx` and no `sorry` appears in the source, so counting `sorry` finds nothing. Only `#print axioms` exposes it. The figures above cover the audited declarations; they are not a claim that every line of the repository is hole-free. The manuscript does not cite the Lean development.

## A chemical consequence

In the paper's fixed model of five atom types and nineteen bond colours, let S count graph edges (not bond order). All formal bond-count recipes grow as Θ(S¹⁸); connected realizable recipes grow as Θ(S¹⁶). Their fraction is Θ(S⁻²).

Two colours, O=S and S=S, saturate both endpoints under the model's valence ceilings and cannot appear in a connected graph with more than one edge. A carbon-chain fragment construction supplies the matching lower bound.

This counts **bond-count compositions**, not molecular isomers, stable compounds or assembly indices. Read [the illustrated, nontechnical explanation](EXPLAINED.md).

## Reproduce the experiments

```bash
git clone https://github.com/graonet/connected-spectra.git
cd connected-spectra
python -m pip install -r requirements.txt
bash run_all.sh
```

Verified on Python 3.10.12 with SymPy 1.14.0 and NumPy 1.26.4. The script writes `logs/` and exits nonzero on any disagreement.

| Evidence | Coverage |
| :-- | :-- |
| Independent enumeration | Three exact spectra (Section 6) |
| Switching stress tests | 697 typed instances, 3,759 swaps, targeted edge cases |
| Certificate vs. oracle | Six systems |
| Chemical model | Alphabet and fragment construction |
| Volume ratio | 2/3 by three routes |

The Python package searches decorated trees directly; it does not implement the full tree automaton, Parikh step or Presburger projection. The Lean development is separate evidence, not a Python test suite.

To build the formalization with its pinned toolchain and dependencies:

```bash
cd lean
lake build
```

## Repository map

| Path | Contents |
| :-- | :-- |
| `manuscript/` | The manuscript, as PDF (also on [arXiv](https://arxiv.org/abs/2612.16420)) |
| `oracle.py` | Independent brute-force reference |
| `switching.py` | Switching algorithm and stress tests |
| `certificate.py` | Constructive certificate route |
| `chemistry.py` | Bond alphabet and fragments |
| `test_*.py`, `run_all.sh` | Reproduction suite |
| `lean/` | Formal proofs and audit |
| `EXPLAINED.md` | Accessible introduction |

## Scientific status and provenance

The manuscript is a preprint, [arXiv:2612.16420](https://arxiv.org/abs/2612.16420). The reproduction package accompanying it is tagged `v1.0`; the Lean development continues on `main`. Independent peer review has not been completed. The literature search did not locate a systematic treatment covering the same connected edge-coloured realizability problem; this is not proof of priority.

This manuscript supersedes *Zombie Compositions* (arXiv:2606.21363v3) as the author's statement on chemical composition space. It does not revisit the assembly-index results and carries forward none of that preprint's toric-matroid or chemical-space-growth claims.

---

<div align="center">

**From local constraints to global structure — with every formal step accounted for.**

[arXiv:2612.16420](https://arxiv.org/abs/2612.16420) · [Source repository](https://github.com/graonet/connected-spectra)

</div>
