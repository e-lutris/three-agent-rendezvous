# Lean 4 proofs

[日本語](README.ja.md) · [Paper](../paper/paper-en.pdf) · [Axiom report](axioms.txt) · [Repository](../README.md)

Every numbered result of the paper is proved in Lean 4.19.0 with mathlib v4.19.0: Theorem 1, Propositions 1 and 2, and Corollaries 1 and 2. Section 8 reports a floating-point computation. The paper claims no theorem there, and nothing in that section is formalized.

## What to read

1. [Defs.lean](Rendezvous/Defs.lean) contains the definitions: maps, the two starting rules, the score, classical, quantum and no-signalling behaviours, intersection graphs and tree decompositions. Compare it with Sections 2 and 7 of the paper.
2. [Statements.lean](Rendezvous/Statements.lean) contains the statements of all results except the inclusions in the last row of the table, which are in [ClassicalQuantum.lean](Rendezvous/ClassicalQuantum.lean) and [Quantum.lean](Rendezvous/Quantum.lean).
3. [Checks.lean](Rendezvous/Checks.lean) tests the definitions on small examples. For instance, `NoGain` is false for three agents on M₇, and a behaviour that signals is rejected.

| Paper | Declaration | Remarks |
| --- | --- | --- |
| Theorem 1(a) | `card_starts`, `theorem1a`, `theorem1a_prob` | 7 is the maximum over all classical behaviours, and 1/30 the best winning probability. |
| Theorem 1(b) | `theorem1b` | Score 317/45. The statement includes the dimensions 3, 3 and 1, real entries and the deterministic agent 3. |
| Theorem 1(c) | `theorem1c` | Score (38 + 8√2)/7 and winning probability (19 + 4√2)/735. |
| "Optimizing the state and one angle" | `Fano.score_family`, `exists_optimal`, `family_le` | The score formula (7), its largest value, and the proof that no member of the family does better. |
| Corollary 1 | `corollary1_classical`, `corollary1_quantum`, `card_starts_heawood`, `heawood_spec` | The graph is defined as in Section 6. Its degree, colours and girth condition are checked. |
| Proposition 1 | `proposition1`, `NoGain.quantum` | For every number of agents from 1 on, and both rules. |
| Corollary 2 | `corollary2_cycle`, `corollary2_path` | The path may carry loops at any set of vertices. |
| Proposition 2 | `proposition2` | For two or more agents, and both rules. |
| Trees without loops | `no_gain_on_trees` | Holds for forests as well. |
| Classical ⊆ quantum ⊆ no-signalling | `IsClassical.isQuantum`, `IsQuantum.isNoSignalling` | Section 2 uses these inclusions. |

## Where the Lean proofs differ from the paper

- Theorem 1(a). The score is written as a sum of seven permanents, as in the paper. The four cases are replaced by a branch and bound over the seven starts, in [Search.lean](Rendezvous/Search.lean). The Lean kernel evaluates it in about half a minute. So Lean confirms the theorem, and not each case of the printed proof.
- Proposition 1. The bags are processed in the order of their distance from a root. Two finite distributions are glued at each step.
- Proposition 2. The random moves are built one start at a time instead of from one uniform variable on [0, 1].
- Theorem 1(c). The optimal state and angle are written down explicitly, and a sum of squares shows that no other choice in the family is better. The paper uses the larger eigenvalue and concavity.
- Corollary 2 for cycles. An explicit tree decomposition is given. The paper argues that the intersection graph has degree at most two.
- Trees without loops. This is proved directly, and not derived from Proposition 2.
- Theorem 1(b), the score formula (7), Corollary 1, and Corollary 2 for paths follow the paper.

## Check the proofs

With [elan](https://github.com/leanprover/elan) installed, run in this directory

~~~sh
lake exe cache get
lake build
lake env lean Axioms.lean
~~~

The first command downloads compiled files of mathlib. Without it, `lake build` compiles the required part of mathlib first, which took about 40 minutes on a machine with four cores. The last command prints the axioms behind every result. Its output should equal [axioms.txt](axioms.txt).

The proofs use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.

## Limits

- Lean checks that the proofs establish the formal statements. Whether the definitions say what the paper says has to be checked by reading.
- Quantum strategies are defined with finite-dimensional systems, a density matrix and general measurements. Propositions 1 and 2 hold for all no-signalling behaviours, which include these.
- Under the distinct rule, a map with fewer vertices than agents has no starting tuple. All scores are then zero, and the propositions hold trivially.
- Cycles and paths are stated on the vertices 0, …, n − 1. That the properties in `heawood_spec` determine the Heawood graph is a known fact that is not proved here.
- Remarks outside the numbered results are not formalized unless they are listed above. Examples are the noise threshold, the comparison of normalizations, the state-discrimination form, and the values under the free rule.
- Novelty and the comparison with the literature are outside the scope of a formal proof.
