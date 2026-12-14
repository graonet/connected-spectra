# Which molecules can actually be built?

### A mathematical result, explained without mathematics

> Having the right ingredients is not the same as being able to build something in one piece.

[← Back to the project](README.md) · [Read the manuscript on arXiv](https://arxiv.org/abs/2612.16420)

## 1. Imagine atoms with hands

Imagine that atoms have a limited number of hands with which to hold on to other atoms. In our simplified model, carbon has four hands, nitrogen three, oxygen and sulphur two each, and chlorine one. A double bond uses two hands on each atom; a triple bond uses three.

Now imagine a shopping list: 40 carbon–carbon single bonds, 12 carbon–nitrogen single bonds, five carbon–oxygen double bonds and three carbon–chlorine bonds. Nobody tells you how to connect them. You only know how many of each kind you must use.

**Can you build one connected structure from that recipe?**

There are nineteen bond types in our chosen alphabet. Counting all possible recipes is relatively easy. Finding out which recipes can actually be assembled is much harder.

## 2. Two ways to fail

The first is local: some atoms simply run out of hands.

```mermaid
flowchart LR
    subgraph A[No spare hands]
        O((O)) === S((S))
    end
    subgraph B[Room to grow]
        C((C)) --- N((N))
        C -.- X[3 free hands]
        N -.- Y[2 free hands]
    end
```

In our model, an oxygen–sulphur double bond uses all the available hands on both atoms. Nothing else can attach to that pair. The same happens with a sulphur–sulphur double bond. Neither can occur inside a connected structure containing more than one bond. Only seventeen of the nineteen colours remain available for larger connected structures.

The second failure is global. Every atom may obey its own rules, yet the result may be several disconnected pieces instead of one object.

```mermaid
flowchart LR
    subgraph A[Locally valid but disconnected]
        a((A)) --- b((B))
        c((C)) --- d((D))
        e((E)) --- f((F))
    end
    subgraph B[One connected structure]
        g((A)) --- h((B)) --- i((C)) --- j((D)) --- k((E)) --- l((F))
    end
```

*These are schematic graphs, not specific chemical recipes.*

Checking each atom individually cannot tell you whether the whole structure is connected. That is the mathematical difficulty at the heart of this project.

## 3. The surprising result

As the number of bonds grows, the fraction of recipes that can be assembled into one connected graph shrinks — and the paper pins down exactly how fast. The decline is inverse-square: double the number of bonds and the fraction falls to roughly a quarter.

With 50 bonds, about 6.7% of recipes survive. With 200, about 0.6%. (These follow the asymptotic rate; they are not exact predictions for a particular molecule.)

There are two sides to the result. The two unusable bond colours impose a ceiling on the number of possible recipes. But we can also construct a sufficiently rich family of valid recipes: imagine a carbon backbone with small, carefully chosen fragments attached along it. Each fragment has enough free hands to join the backbone. Varying the numbers of fragments gives enough distinct recipes to match the growth rate of that ceiling.

This is stronger than merely showing that many recipes are impossible: it pins down how the number of possible recipes grows.

## 4. Untangling a necklace without breaking it

Suppose we have connected our pieces, but two vertices have accidentally been joined twice by separate graph edges. We want to repair that mistake without changing anyone's local bond counts.

Find another edge of the same colour, sufficiently far from the mistake. Swap the endpoints, respecting their types.

```mermaid
flowchart LR
    subgraph Before[Before]
        A((A)) --- B((B))
        A --- B
        X((X)) --- Y((Y))
    end
    subgraph After[After]
        A2((A)) --- B2((B))
        A2 --- Y2((Y))
        X2((X)) --- B2
    end
```

Every vertex keeps exactly the same number of incident edges of each colour. The unwanted repetition disappears. A double chemical bond is itself a single coloured graph edge in this model; it is not the error depicted here.

The crucial trick is to protect a skeleton before beginning. The repair operation is forbidden to touch its edges. With enough spare edges of the relevant colours, the proof guarantees that we can keep repairing the graph without losing the skeleton or creating an endless sequence of new defects.

That is the **protected switching lemma**.

## 5. Every connected object has a skeleton

Take any connected structure. Remove redundant links one at a time, but never disconnect it. Eventually you obtain a minimal skeleton that still holds everything together: a spanning tree.

```mermaid
flowchart TD
    A((A)) --- B((B))
    A --- C((C))
    B --- D((D))
    B --- E((E))
    C --- F((F))
    D -.- E
    E -.- F
```

*Solid links form a spanning tree; dotted links are extra edges.*

Instead of asking whether an entire complicated graph can be built, we can ask whether there is a valid skeleton and a compatible supply of extra links. Rare extra links are recorded explicitly. Abundant ones can be matched and repaired using protected switching.

Trees can be described from the root down, one vertex and its children at a time. Because the local rules are finite and degrees are bounded, a finite grammar can describe the relevant decorated trees. A grammar is like a collection of construction instructions: each instruction says which piece can be placed next and what children it needs.

## 6. From a grammar to a finite arithmetic description

Imagine recording how often each construction instruction is used, rather than recording the order in which the instructions are applied. The counts must balance: every requested child must eventually be supplied. The instructions must also be reachable from the starting piece; otherwise they could describe an unrelated object.

Parikh's theorem gives the bridge from grammatical constructions to arithmetic descriptions. In the form developed here, balance and accessibility characterize the possible production counts exactly. Those counts can be described by finitely many starting recipes and repeatable increments.

Combining that fact with the remaining constraints gives the manuscript's main result: the possible histograms of connected graphs have a finite arithmetic description, even though there are infinitely many graphs to consider.

## 7. How science checks itself

**Part of the story was already known.** Kopczyński and Tan proved a result in 2015 that covers the case without the requirement that everything be connected. Our manuscript explicitly credits that work. The point of the new approach is to handle connectivity, the condition that cannot generally be checked with their logic.

**A computer can check the proof, not just examples.** We have translated the switching argument, certificate equivalence, grammar encoding and the required Parikh theorem into Lean, a language in which proofs are checked by a small logical kernel. Its axiom report lets us detect whether a result depends on an unfinished proof (`sorryAx`). At the current checkpoint, 399 declarations have been audited and none depends on an unfinished proof. The final spectrum theorem is still being assembled in Lean, and the chemical formalization is unfinished.

The independent Python experiments complement these proofs by checking small examples and stress-testing the constructions. Neither machine checking nor testing establishes that the chemical model captures all real chemistry, and independent peer review remains important.

## What this does — and does not — tell us about chemistry

We count bond-type recipes that can be realized by connected simple graphs under a specified alphabet and valence ceilings. Real molecules can have additional constraints involving geometry, charge, electronic structure and stability. Different molecules may also share the same recipe. The result is not a count of actual molecules or a claim about their assembly complexity.

---

**The central idea:** protect what keeps an object together, repair what is locally wrong, and use the resulting skeleton to describe the possible compositions.

[Code, proofs and verification](https://github.com/graonet/connected-spectra)
