# Induced sun encodings on weakly chordal graphs

Given a Boolean formula, can its satisfying assignments be read directly from the vertex sets that induce suns in a weakly chordal graph? The answer is yes. The constructions here also specify a vertex for each Boolean variable. Its membership in the chosen set gives the value of that variable.

## The two theorems

The input has `q` declared Boolean variables and `r` ordered clauses. Each clause has three signed occurrences. Repeated occurrences and unused variables are allowed. The output is a simple graph specified by a Boolean adjacency matrix on a finite interval. A clique and a set inducing maximum degree at most one partition the vertices. The graph and its complement have no induced cycle of length five or more.

| Compared theorem | Vertices | Number of centers in each sun |
|---|---|---|
| [SunCoding.inducedSunCoding](SunCoding.lean) | $11q+76r+6$ | May depend on the assignment |
| [SunCoding.uniformSunCoding](SunTable.lean) | $11q+228r+6$ | $3q+43r+3$ |

For both rows the set of satisfying assignments and the family of all induced sun images are in bijection. An image is one **unordered vertex subset**. It is counted once regardless of orientation, starting point, or embedding. Its pattern has $k$ clique vertices and $k$ independent tips, with $k\ge 3$. Tip $i$ is adjacent to exactly the centers $i,i+1$ modulo $k$. An unsatisfiable input produces a graph with no induced sun.

The uniform construction inserts two tautological clauses for each input clause. The proof counts selected conflict endpoints, showing that each group of three contributes the same amount. For an empty list of clauses, all $2^q$ assignments survive. With no variables and no clauses the image is the six-vertex graph on three centers and three tips.

## How to check the result

The [statement module](Challenge.lean) imports only Std. Its two instances of `by sorry` are open comparison targets. The independent [solution root](Solution.lean) imports the proofs, with zero placeholders in its dependency tree. The [configuration](comparator.json) allows only `propext`, `Quot.sound` and `Classical.choice`. The [mathematical guide](Proof.md) links the construction and proofs.

Use Lean 4.37.1 with Lake and Python 3.11 or newer. No external Lean dependency is needed. From a clean checkout, run the following command to check the hashes, build one module at a time and compare the output of `#print axioms` with [the local report](evidence/axioms.txt).

```text
python -I -B -X utf8 tools/rebuild.py
```

The script requires the pinned `lean` and `lake` on the executable path. To build directly, run `lake build`. Two placeholder warnings from the statement file are expected.

## Verification boundary

The local exporter produced separate declaration streams. The [default Lean kernel](evidence/leanchecker.out) and [con-ron](evidence/conron.out) accepted the proof export with 3,162 declarations. The [verified comparison](evidence/compare-path-redacted.txt) and the [Lake type and axiom comparison](evidence/lakepure.out) accepted both targets. In the former output the full machine path was replaced with the export filename. [Checksums](evidence/checks.json) for that comparison refer to its original output. These are local checks. We make no claim of registry acceptance or human peer review.

This formalization proves finite graph encodings and the two exact counting identities. It does not formalize an asymptotic running time, a complexity class, a regularity restriction on the auxiliary graph, a matching reconfiguration result, or a result about toric ideals. A short-clause normalization is included in [SunPadding](SunPadding.lean). It is separate from the compared statements.

## Context and prior work

The original motivation was the recognition question for weakly chordal and perfect inputs posed by [Eschen, Hoàng, Spinrad and Sritharan, p. 21](https://arxiv.org/pdf/0910.1808v1#page=21). [Hoàng](https://arxiv.org/abs/0807.0462v1) had already proved hardness for unrestricted graphs. Here the central objects are unordered induced images in a more structured family.

Several components have precedents. Routing cycles through incompatible choices occurs in [Cabello, Section 5](https://users.fmf.uni-lj.si/cabello/publications/cabello-shortestcontractible-2008.pdf) and [Eppstein's 2012 note](https://11011110.github.io/blog/2012/09/10/finding-peripheral-cycles.html). [Nguyên, Lemma 5.6](https://arxiv.org/pdf/1901.07028v2#page=17) treats related rainbow-path constructions. The first-true rule is also used for independent sets in [Changing the Domain of a Mathematical Problem, Proposition 2.1](https://hexagonmath.org/pdf/2612.03193v1#page=9). We cite that AI-assisted manuscript for its documented use of the rule. The Lean proofs here verify both graph constructions from definitions. No claim of priority is made.

## Research disclosure

OpenAI Codex (GPT-6) with native research agents produced the mathematical derivations, Lean development, exposition, literature searches and automated reviews. No human mathematical verification is claimed.
