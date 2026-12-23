# Three Agents Can Gain from Entanglement in Single-Step Rendezvous on a Graph

**Masaki Kitsugi** · Preprint · Third draft · [日本語](README.ja.md)

[Read the paper (English PDF)](paper/paper-en.pdf) · [Explore the Lean 4 proofs](lean/README.md) · [Run the checks](verify/README.md) · [日本語 PDF](paper/paper-ja.pdf)

Three agents are placed on a known graph. Without communicating, each makes one move along an edge, and they win if all end at the same vertex. Shared entanglement is known to help two agents on many graphs. Can it ever help three?

It can, on this seven-vertex map. Vertices $i$ and $j$ are joined when $i+j \bmod 7$ is 0, 1 or 3. Staying is allowed at 0, 4 and 5.

| Start | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Can move to | 0, 1, 3 | 0, 2, 6 | 1, 5, 6 | 0, 4, 5 | 3, 4, 6 | 2, 3, 5 | 1, 2, 4 |

The three starting vertices are pairwise different and uniformly random (210 ordered triples).

| | Winning probability | Basis |
| --- | --- | --- |
| Best classical strategy | 7/210 = 0.033333… | proved by hand, in Lean 4 and by exhaustive search |
| Strategy with small integer vectors | (317/45)/210 = 0.033544… | proved by hand, in Lean 4 and in exact arithmetic |
| Best state and angle in the same family | (19 + 4√2)/735 = 0.033546… | proved by hand, in Lean 4 and in exact arithmetic |

The gain is 0.64% of the winning probability, and for these starts no larger gain is possible on this map while one of the three agents is classical. The loopless Heawood graph has the same relative gain.

The gain grows to 1/21, about 4.8%, for the following biased starts. Choose a vertex a, with probability 1/9 for a = 4 and 2/9 for each of 0, 1, 2 and 5. Then place the agents at the three neighbours of a in random order.

| Biased starts | Winning probability | Basis |
| --- | --- | --- |
| Best classical strategy | 2/9 = 0.222222… | proved on paper with a computed certificate, in Lean 4 and in exact arithmetic |
| Same family of quantum strategies, and the best with a classical agent | 44/189 = 0.232804… | proved on paper with a computed certificate, in Lean 4 and in exact arithmetic |

## Limits of the result

- The gain is proved for pairwise different starts. The paper that raised the question, [Viola and Mironowicz](https://arxiv.org/abs/2311.11817), does not define its restricted rule for three agents by a formula. This reading is ours.
- When agents may start at the same vertex, the question for three agents remains open.
- Only two agents share entanglement. The third moves deterministically.
- The 0.64% limit holds for uniformly random, pairwise different starts on this map when some agent holds no quantum system. The other two may share any finite-dimensional state. We do not know the best score when all three agents may be entangled.
- The 4.8% gain needs the biased starts. We found that distribution by a numerical search and do not claim that it is the best one.
- Two propositions show when no gain is possible. They cover cycles without loops and all paths for three or more agents, and trees without loops for two or more. Their ingredients are known, and the paper cites them.
- We found no earlier example in our literature search. That does not prove priority.

## Formal verification

All numbered results of the paper are proved in Lean 4: Theorems 1, 2 and 3, Propositions 1 and 2, and Corollaries 1 and 2. The [proof guide](lean/README.md) maps each result to its declaration, explains how to check the proofs from source, and says where they differ from the printed ones. The proofs use only the three standard axioms of Lean.

## Checks by program

[verify/](verify/README.md) contains short programs for Theorems 1, 2 and 3. They use exact arithmetic only and take a few seconds. The programs for Theorem 1 are independent of Lean. The program for Theorems 2 and 3 reads the same lists of numbers as the Lean proof and checks them with its own code.

The paper is a preprint and has not been peer reviewed.

## Research materials

- [SHA256SUMS](SHA256SUMS) covers the tracked files other than the manifest itself. Run `shasum -a 256 -c SHA256SUMS` from the repository root.
- [paper/](paper/) contains the Typst sources of both editions.
- Generative AI assisted with the search for the example, proof development, formalization, verification code, the literature survey, writing, translation and checks. AI-assisted checks do not constitute peer review.

## License

The paper in [paper/](paper/) is licensed under [CC BY 4.0](paper/LICENSE.md). The code, the Lean proofs and the guides are licensed under the [MIT License](LICENSE).
