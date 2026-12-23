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
| [upper_bound.py](upper_bound.py) | Table 3. Numerical upper bounds when agent 3 is classical. Evidence, not a proof. | Floating point |

`upper_bound.py` is not part of `reproduce.sh`. It needs numpy, scipy and cvxpy, takes about ten minutes and uses several gigabytes of memory. [upper_bound.log](upper_bound.log) is its output on the machine used for the paper. Last digits may differ elsewhere.

The programs do not check Propositions 1 and 2, the classical part of Corollary 1 (which follows from Theorem 1(a) by a short argument), or the comparison with the literature. Propositions 1 and 2 and both corollaries are proved in [Lean](../lean/README.md).
