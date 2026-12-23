"""Exact check of the quantum strategies (Theorem 1(b), (c) and Corollary 1).

Python 3 standard library only. No floating-point number enters any test.
  1. The integer strategy in strategy.json scores 317/45 > 7 on the map M7.
  2. The one-parameter family has the score stated in the paper, and its
     maximum is (38 + 8 sqrt 2)/7.
  3. The same strategy on both sides of the Heawood graph.
"""
import itertools
import json
import os
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
N = [frozenset(j for j in range(7) if (i + j) % 7 in (0, 1, 3)) for i in range(7)]


def check(name, ok):
    print(("ok    " if ok else "FAIL  ") + name)
    if not ok:
        raise SystemExit(1)


# ---------------------------------------------------------------- the maps
check("M7 is a symmetric relation", all((i in N[j]) == (j in N[i]) for i in range(7) for j in range(7)))
check("staying is allowed exactly at 0, 4, 5", [i for i in range(7) if i in N[i]] == [0, 4, 5])
check("neighbourhoods are the lines of a Fano plane",
      all(len(n) == 3 for n in N) and all(len(N[i] & N[j]) == 1 for i in range(7) for j in range(i)))
TRIPLES = list(itertools.permutations(range(7), 3))
win = [t for t in TRIPLES if N[t[0]] & N[t[1]] & N[t[2]]]
check("210 ordered starts, 42 of them winnable, each at one vertex",
      len(TRIPLES) == 210 and len(win) == 42 and all(len(N[x] & N[y] & N[z]) == 1 for x, y, z in win))


# ---------------------------------------------------- 1. integer strategy
def projector(vectors):
    P = [[F(0)] * 3 for _ in range(3)]
    for v in vectors:
        n = sum(t * t for t in v)
        for i in range(3):
            for j in range(3):
                P[i][j] += F(v[i] * v[j], n)
    return P


def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


ONE = [[F(int(i == j)) for j in range(3)] for i in range(3)]
ZERO = [[F(0)] * 3 for _ in range(3)]


def load(path):
    J = json.load(open(path))
    M = {}
    for x, table in J["players_1_and_2"].items():
        x = int(x)
        named = {int(a): projector(v) for a, v in table.items() if v != "rest"}
        rest = [int(a) for a, v in table.items() if v == "rest"]
        left = [[ONE[i][j] - sum(P[i][j] for P in named.values()) for j in range(3)] for i in range(3)]
        check(f"start {x}: at most one move takes the rest", len(rest) <= 1)
        if rest:
            named[rest[0]] = left
        else:
            check(f"start {x}: projectors sum to the identity", left == ZERO)
        M[x] = named
    return J["state"], M, J["player_3"], F(J["score"])


state, M, third, claimed = load(os.path.join(HERE, "strategy.json"))
for x in range(7):
    ps = M[x]
    ok = set(ps) <= N[x]
    for a in ps:
        for b in ps:
            ok &= mul(ps[a], ps[b]) == (ps[a] if a == b else ZERO)
        ok &= all(ps[a][i][j] == ps[a][j][i] for i in range(3) for j in range(3))
    check(f"start {x}: orthogonal projectors onto allowed moves {sorted(ps)}", ok)
check("player 3 only makes allowed moves", all(third[z] in N[z] for z in range(7)))

norm = sum(t * t for r in state for t in r)


def p12(a, b, x, y):
    if a not in M[x] or b not in M[y]:
        return F(0)
    A, B = M[x][a], M[y][b]
    return sum(state[i][j] * A[i][k] * B[j][l] * state[k][l]
               for i in range(3) for j in range(3) for k in range(3) for l in range(3)) / norm


good = True
for x in range(7):
    for y in range(7):
        q = [p12(a, b, x, y) for a in N[x] for b in N[y]]
        good &= min(q) >= 0 and sum(q) == 1
check("all 49 joint distributions are non-negative and sum to 1", good)

score = sum(p12(third[z], third[z], x, y) for x, y, z in TRIPLES)
print("      score of the integer strategy:", score, "=", float(score))
check("score equals 317/45", score == F(317, 45) == claimed)
check("score exceeds the classical optimum 7", score > 7)
by_z = {z: sum(p12(third[z], third[z], x, y) for x, y, w in TRIPLES if w == z) for z in range(7)}
print("      by start of player 3:", {z: str(v) for z, v in by_z.items()})


# The same measurements on the maximally mixed state I/9.
def trace(P):
    return sum(P[i][i] for i in range(3))


noise = sum(trace(M[x][third[z]]) * trace(M[y][third[z]]) / 9 for x, y, z in TRIPLES
            if third[z] in M[x] and third[z] in M[y])
check("maximally mixed state scores 46/9", noise == F(46, 9))
free = sum(p12(third[z], third[z], x, y) for x in range(7) for y in range(7) for z in range(7))
print("      for orientation, score of the same strategy if equal starts are allowed:", float(free), "(classical optimum 43)")


# ------------------------------------------- 2. the one-parameter family
def family(p, r, c, s):
    """Score with state p(e0e1+e1e0)+r e2e2 and vectors (c,0,+-s), over the 210 starts."""
    global state, M, norm
    keep = state, M, norm
    state = [[0, p, 0], [p, 0, 0], [0, 0, r]]
    norm = 2 * p * p + r * r
    M = dict(M)
    for x, a, v in ((1, 2, [c, 0, s]), (0, 1, [c, 0, -s])):
        P = projector([v])
        M[x] = {a: P, 0: [[ONE[i][j] - P[i][j] for j in range(3)] for i in range(3)]}
    out = sum(p12(third[z], third[z], x, y) for x, y, z in TRIPLES)
    state, M, norm = keep
    return out


# Clearing denominators, both sides are polynomials of degree 2 in p, 2 in r and
# 2 in t = s/c, so agreement on a 4 x 4 x 4 grid proves the identity.
ok = True
for p in range(1, 5):
    for r in range(4):
        for t in (F(0), F(1), F(1, 3), F(-2)):
            c2, cs = 1 / (1 + t * t), t / (1 + t * t)
            want = F(2 * p * p * (6 + c2) + r * r * (4 + 2 * c2) + 4 * p * r * cs) / (2 * p * p + r * r)
            ok &= family(p, r, F(1), t) == want
check("score formula of the family (polynomial identity on a 4x4x4 grid)", ok)


class Q2:
    """Numbers a + b sqrt 2 with rational a, b."""

    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    def __add__(self, o):
        o = o if isinstance(o, Q2) else Q2(o)
        return Q2(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __mul__(self, o):
        o = o if isinstance(o, Q2) else Q2(o)
        return Q2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def __sub__(self, o):
        return self + (-1) * (o if isinstance(o, Q2) else Q2(o))

    def __eq__(self, o):
        o = o if isinstance(o, Q2) else Q2(o)
        return self.a == o.a and self.b == o.b

    def positive(self):
        a, b = self.a, self.b
        if a >= 0 and b >= 0:
            return (a, b) != (0, 0)
        if a < 0 and b < 0:
            return False
        return (a * a > 2 * b * b) if a > 0 else (2 * b * b > a * a)


C = Q2(F(2, 7), F(3, 7))              # cos^2 of the optimal angle
lam = Q2(F(38, 7), F(8, 7))           # claimed maximum
tr = 3 * C + 10
det = (C + 6) * (2 * C + 4) - 2 * C * (Q2(1) - C)
check("(38+8 sqrt 2)/7 is a root of the characteristic polynomial", lam * lam - lam * tr + det == 0)
check("it is the larger root", (2 * lam - tr).positive())
check("the angle is admissible (0 < cos^2 < 1)", C.positive() and (Q2(1) - C).positive())
# (2 L - 10 - 3C)^2 >= 4 + 4C - 7C^2 for all C, with equality at the optimum:
# the difference is 16 (C - C*)^2.
u = 2 * lam - 10
check("no angle does better (squared difference is 16 (C - C*)^2)",
      Q2(9 + 7) == 16 and (-6) * u - 4 == (-32) * C and u * u - 4 == 16 * (C * C))
check("2 L - 10 - 3C is positive for 0 <= C <= 1, as the squared inequality needs", (u - 3).positive())
check("(38+8 sqrt 2)/7 > 317/45 > 7", (lam - F(317, 45)).positive())
mid = F(46, 9)                         # visibility threshold 119/(20+72 sqrt 2)
check("visibility threshold", (lam - mid) * F(119) == (7 - mid) * Q2(20, 72))
check("gain in the convention (Q-C)/(C-R)", (lam - 7) == (7 - F(42, 27)) * F(9, 343) * Q2(-11, 8))
print("      best score of the family: (38+8*sqrt(2))/7 =", (38 + 8 * 2 ** .5) / 7)
print("      winning probability (19+4*sqrt(2))/735 =", (19 + 4 * 2 ** .5) / 735, " classical 1/30 =", 1 / 30)

# ------------------------------------------------------- 3. Heawood graph
# Vertices ('b', i) and ('w', j); b_i ~ w_j iff j in N(i).
V = [(s, i) for s in "bw" for i in range(7)]
nb = {(s, i): {("w" if s == "b" else "b", j) for j in N[i]} for s, i in V}
check("Heawood graph: 14 vertices, 3-regular, no 4-cycle",
      all(len(nb[v]) == 3 and v not in nb[v] for v in V) and
      all(len(nb[u] & nb[v]) <= 1 for u in V for v in V if u != v))
tot = F(0)
for u, v, w in itertools.permutations(V, 3):
    if u[0] == v[0] == w[0]:
        a = third[w[1]]
        tot += p12(a, a, u[1], v[1])
    elif nb[u] & nb[v] & nb[w]:
        check("starts of different colours never meet", False)
check("Heawood graph: score 2 * 317/45 out of 2184", tot == 2 * F(317, 45) and 14 * 13 * 12 == 2184)
print("All checks passed.")
