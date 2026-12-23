"""Exact checks for Theorems 2 and 3 of the paper. Lean is not needed to run it.

The certificates are read from the Lean data files, because they are data and not proofs. The
program checks them with its own code, in rational arithmetic and in Q(sqrt 2):

1. the two sums of squares of the lemma,
2. the bound for each of the 3^7 deterministic moves of agent 3, for uniform and biased starts,
   and that the 84 critical moves for uniform starts are one orbit under the symmetries,
3. the winning probability 44/189 and the classical value 2/9 for the biased starts.
"""
import itertools
import os
import re
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, "..", "lean", "Rendezvous")
N = [[j for j in range(7) if (i + j) % 7 in (0, 1, 3)] for i in range(7)]
WEIGHT = [2, 2, 2, 0, 1, 2, 0]  # the biased starts, times 9
THIRD = [0, 0, 1, 5, 4, 2, 4]   # the moves of agent 3 in Table 1


def say(ok, text):
    assert ok, text
    print("ok   ", text)


# --- numbers a + b sqrt(2), stored as pairs ---------------------------------------------------
def mul(x, y):
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def positive(x):
    a, b = x
    if a >= 0 and b >= 0:
        return (a, b) != (0, 0)
    if a <= 0 and b <= 0:
        return False
    return (a * a > 2 * b * b) == (a > 0)


# --- 1. sums of squares -----------------------------------------------------------------------
# Operators 1..5 are E, F, G, X, Y, and 0 is the identity. A word of one agent is a tuple.
def reduce_word(word):
    out = []
    for g in word:
        if g == 0 or (out and out[-1] == g):
            continue
        if out and {out[-1], g} == {2, 3}:
            return None
        out.append(g)
    return tuple(out)


def monomial(left, right):
    left, right = reduce_word(left), reduce_word(right)
    if left is None or right is None:
        return None
    return min((left, right), (left[::-1], right[::-1]))  # an operator and its adjoint


def k_operator(t):
    """The operator K_t of the paper, expanded into monomials."""
    out = {}

    def product(x, y, c):  # x and y are linear combinations {operator: coefficient}
        for (g, a), (h, b) in itertools.product(x.items(), y.items()):
            for m in (monomial((g,), (h,)), monomial((h,), (g,))):  # both assignments
                out[m] = out.get(m, 0) + c * a * b

    product({1: 1}, {0: 1}, 1)                       # E + E'
    product({0: 1, 2: -1, 3: -1}, {1: 1}, 1)         # (1-F-G) E' + E (1-F'-G')
    for x, f in ((4, 2), (5, 3)):
        product({x: 1}, {f: 1}, t)                   # X F' + F X'
        product({0: 1, x: -1}, {0: 1, 1: -1}, t)     # (1-X)(1-E') + (1-E)(1-X')
    return out


def check_squares(name, t, bound):
    text = open(os.path.join(LEAN, "SosData.lean"), encoding="utf-8").read()
    pairs = r"\((-?\d+),\s*(-?\d+)\)"
    basis = [tuple(map(int, p)) for p in re.findall(pairs, text.split("def W ")[1].split("]")[0])]
    scale = int(re.search(rf"def {name}D : ℤ :=\s*(\d+)", text).group(1))
    body = text.split(f"def {name}S ")[1].split("/--")[0].split("end Rendezvous")[0]
    numbers = [tuple(map(int, p)) for p in re.findall(pairs, body)]
    size = len(basis) + 1
    assert len(basis) == 28 and len(numbers) == 21 * size
    total = {}
    for s in range(21):
        d, *v = numbers[s * size:(s + 1) * size]
        assert positive(d)
        for (i, x), (j, y) in itertools.product(enumerate(v), repeat=2):
            if x == (0, 0) or y == (0, 0):
                continue
            m = monomial((basis[i][0], basis[j][0]), (basis[i][1], basis[j][1]))
            if m is not None:
                c = mul(d, mul(x, y))
                old = total.get(m, (0, 0))
                total[m] = (old[0] + c[0], old[1] + c[1])
    target = {m: (-c, 0) for m, c in k_operator(t).items()}
    one = ((), ())
    target[one] = (target[one][0] + bound[0], bound[1])
    zero = (0, 0)
    say(all(tuple(Fr(x, scale) for x in total.get(m, zero)) == tuple(target.get(m, zero))
            for m in set(total) | set(target)),
        f"K_{t} plus 21 positive multiples of squares equals the bound {bound[0]} + {bound[1]} sqrt 2")


# --- 2. all moves of agent 3 ------------------------------------------------------------------
def tables(name):
    text = open(os.path.join(LEAN, "CaseData.lean"), encoding="utf-8").read()

    def numbers(kind):
        body = text.split(f"def {name}{kind} ")[1].split("]")[0]
        return [int(x, 16) for x in re.findall(r"0x([0-9a-f]+)", body)]

    packed, configs = numbers("Table"), numbers("Configs")
    return [packed[i // 81] >> (22 * (i % 81)) & (2 ** 22 - 1) for i in range(3 ** 7)], configs


def check_moves(name, weight, limit, t):
    """Every function of agent 3 has the bound `limit`, or its edges form a critical
    configuration with first weights 1 and other weights t, and at most two more edges."""
    table, configs = tables(name)
    simple = critical = 0
    left = set()
    for i in range(3 ** 7):
        g = [N[z][i // 3 ** z % 3] for z in range(7)]
        edges = []
        for z in range(7):
            x, y = (u for u in range(7) if u != z and g[z] in N[u])
            edges.append((x, y, g[z], weight[g[z]]))
        if table[i] < 8 ** 7:
            load = {}
            for z, (x, y, a, w) in enumerate(edges):
                share = Fr(table[i] // 8 ** z % 8, 6)
                assert 0 <= share <= 1
                load[x, a] = load.get((x, a), 0) + w * share
                load[y, a] = load.get((y, a), 0) + w * (1 - share)
            assert 2 * sum(max(load.get((x, a), 0) for a in range(7)) for x in range(7)) <= limit
            simple += 1
        else:
            d = [configs[table[i] - 8 ** 7] // 8 ** k % 8 for k in range(5)]
            h, k, l, m1, m2 = d
            common = lambda u, v: next(iter(set(N[u]) & set(N[v])))
            a, b1, b2, c = common(h, k), common(k, m1), common(k, m2), common(h, m1)
            assert len({a, b1, b2, c}) == 4 and common(h, m2) == c and a in N[l]
            pattern = {(frozenset((l, h)), a, 1), (frozenset((h, k)), a, 1),
                       (frozenset((k, m1)), b1, t), (frozenset((k, m2)), b2, t),
                       (frozenset((h, m1)), c, t), (frozenset((h, m2)), c, t)}
            rest = [e for e in edges if e[3] and (frozenset(e[:2]), e[2], e[3]) not in pattern]
            assert all(e[3] == t for e in rest) and len(rest) <= 2
            if len(rest) == 2:
                assert set(rest[0][:2]) & set(rest[1][:2]) and rest[0][2] != rest[1][2]
            critical += 1
            left.add(tuple(g))
    say(True, f"{name} starts: {simple} functions of agent 3 have score at most {limit}, "
              f"{critical} are critical")
    return left


def check_orbit(left):
    """The critical functions are the images of THIRD under the symmetries of the map."""
    lines = {frozenset(n) for n in N}
    line = [frozenset(n) for n in N]
    images, count = set(), 0
    for p in itertools.permutations(range(7)):       # p moves destinations
        if all(frozenset(p[a] for a in n) in lines for n in line):
            q = [line.index(frozenset(p[a] for a in n)) for n in line]  # and q moves starts
            g = [0] * 7
            for z in range(7):
                g[q[z]] = p[THIRD[z]]
            images.add(tuple(g))
            count += 1
    say(count == 168 and images == left,
        "the critical functions are the images of the one in Table 1 under the 168 symmetries")


# --- 3. the biased starts ---------------------------------------------------------------------
def check_biased():
    starts = {}
    for a in range(7):
        for x in itertools.permutations(N[a]):
            starts[x] = starts.get(x, 0) + Fr(WEIGHT[a], 54)
    say(sum(starts.values()) == 1 and all(len(set(x)) == 3 for x in starts),
        "the biased starts are a probability distribution on triples of different vertices")
    # The state and the projections are rational after the entries are scaled as follows. With
    # alpha^2 = 4/7 and beta^2 = 3/7 the state is (sqrt2, sqrt2, sqrt3)/sqrt7 on e01, e10, e22.
    # A product of two amplitudes and two matrix entries is q * sqrt(n), so we collect by n.
    amp = {(0, 1): 2, (1, 0): 2, (2, 2): 3}          # squares of the amplitudes, times 7

    def rank_one(v2, signs, den):                    # v v^T with v_i = signs_i sqrt(v2_i / den)
        return {(i, j): (Fr(signs[i] * signs[j], den), v2[i] * v2[j])
                for i in range(3) for j in range(3) if v2[i] and v2[j]}

    one = {(i, i): (Fr(1), 1) for i in range(3)}
    vp, vm = rank_one((6, 0, 1), (1, 0, 1), 7), rank_one((6, 0, 1), (1, 0, -1), 7)
    wp, wm = rank_one((0, 1, 1), (0, 1, 1), 2), rank_one((0, 1, 1), (0, 1, -1), 2)
    e0, e1 = rank_one((1, 0, 0), (1, 0, 0), 1), rank_one((0, 1, 0), (0, 1, 0), 1)
    # moves[x][a] is a list of (sign, matrix)
    moves = [{1: [(1, vm)], 0: [(1, one), (-1, vm)]}, {2: [(1, vp)], 0: [(1, one), (-1, vp)]},
             {5: [(1, one)]}, {4: [(1, e1)], 0: [(1, one), (-1, e1)]}, {4: [(1, one)]},
             {5: [(1, one)]}, {4: [(1, e0)], 2: [(1, wp)], 1: [(1, wm)]}]

    def root(n):
        """n = s^2 m with m square-free, returned as (s, m)."""
        s = 1
        for f in range(2, n + 1):
            while n % (f * f) == 0:
                n //= f * f
                s *= f
        return s, n

    def probability(x, y, a):
        out = {}
        for (s1, m1), (s2, m2) in itertools.product(moves[x].get(a, []), moves[y].get(a, [])):
            for (i, j), (k, l) in itertools.product(amp, repeat=2):
                if (i, k) in m1 and (j, l) in m2:
                    (q1, n1), (q2, n2) = m1[i, k], m2[j, l]
                    s, n = root(amp[i, j] * amp[k, l] * n1 * n2)
                    out[n] = out.get(n, 0) + s1 * s2 * q1 * q2 * s / 7
        assert all(v == 0 for n, v in out.items() if n != 1)
        return out.get(1, Fr(0))

    win = sum(q * probability(x, y, THIRD[z]) for (x, y, z), q in starts.items())
    say(win == Fr(44, 189), "the strategy of Theorem 3(b) wins with probability 44/189")

    f, g = [0, 0, 5, 0, 3, 5, 1], THIRD              # agents 1 and 2, and agent 3
    reached = sum(q for (x, y, z), q in starts.items() if f[x] == f[y] == g[z])
    say(reached == Fr(12, 54) and Fr(88, 7) < 13,
        "a classical strategy reaches 12/54 = 2/9, and 54 p is an integer of at most 88/7")


check_squares("uniform", 1, (Fr(24, 7), Fr(8, 7)))
check_squares("biased", 2, (Fr(60, 7), Fr(0)))
check_orbit(check_moves("uniform", [1] * 7, 7, 1))
check_moves("biased", WEIGHT, 12, 2)
check_biased()
print("All checks passed.")
