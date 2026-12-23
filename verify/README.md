# Checks

[日本語](README.ja.md) · [Paper](../paper/paper-en.pdf) · [Repository](../README.md)

From this directory, with Python 3.10 or later and a C compiler:

~~~sh
sh reproduce.sh
~~~

It takes a few seconds and needs no other packages.

| Program | What it checks | Arithmetic |
| --- | --- | --- |
| [quantum.py](quantum.py) | Theorem 1(b) and (c), and the quantum part of Corollary 1. It reads [strategy.json](strategy.json), checks every measurement and every joint distribution of agents 1 and 2, and sums over the starting triples. | Rational numbers and $a+b\sqrt2$ |
| [classical.c](classical.c) | Theorem 1(a), over all $3^{14}$ pairs of moves of two agents with the best reply of the third. No symmetry is used. | Integers |
| [classical.py](classical.py) | Theorem 1(a) again, after reduction by the 168 symmetries, and the facts about permanents used in the proof. | Integers |
| [limit.py](limit.py) | Theorems 2 and 3. It reads the certificates from [SosData.lean](../lean/Rendezvous/SosData.lean) and [CaseData.lean](../lean/Rendezvous/CaseData.lean) and checks them with its own code: both sums of squares, and the bound or the critical configuration for each of the 2187 functions of agent 3. It confirms that the 84 critical functions for uniform starts are the images of the one in Table 1. It also checks the values 44/189 and 2/9 for the biased starts. | Rational numbers and $a+b\sqrt2$ |

The certificates were found by linear and semidefinite programming. How they were found does not matter for their correctness, because the checks are exact.

The programs do not check the arguments around the certificates (the reduction to projective measurements and to a deterministic agent 3, and the step from the critical edges to the operator K), Propositions 1 and 2, the classical part of Corollary 1 (which follows from Theorem 1(a) by a short argument), or the comparison with the literature. All of these except the comparison are proved in [Lean](../lean/README.md).
