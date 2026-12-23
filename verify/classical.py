"""Classical optimum on M7 (Theorem 1(a)) and the facts about permanents used in its proof.

Python 3 standard library only, integers only.
"""
import itertools

N = [sorted(j for j in range(7) if (i + j) % 7 in (0, 1, 3)) for i in range(7)]
LINE = {frozenset(n): i for i, n in enumerate(N)}
THROUGH = [[x for x in range(7) if a in N[x]] for a in range(7)]
MAPS = list(itertools.product(*N))


def check(name, ok):
    print(("ok    " if ok else "FAIL  ") + name)
    if not ok:
        raise SystemExit(1)


def score(f, g, h):
    return sum(f[x] == g[y] == h[z] for x, y, z in itertools.permutations(range(7), 3))


def best_reply(f, g):
    """max over h of score(f, g, h); h is optimised start by start."""
    total = 0
    for z in range(7):
        total += max(sum(f[x] == a == g[y] for x in THROUGH[a] for y in THROUGH[a] if len({x, y, z}) == 3)
                     for a in N[z])
    return total


# Symmetries of the map: permutations of destinations that send lines to lines.
AUT = [p for p in itertools.permutations(range(7)) if all(frozenset(p[a] for a in n) in LINE for n in N)]
check("the Fano plane has 168 symmetries", len(AUT) == 168)
ACT = [(p, [LINE[frozenset(p[a] for a in n)] for n in N]) for p in AUT]
seen, reps = set(), []
for f in MAPS:
    if f not in seen:
        orbit = set()
        for p, q in ACT:
            t = [0] * 7
            for x in range(7):
                t[q[x]] = p[f[x]]
            orbit.add(tuple(t))
        seen |= orbit
        reps.append(f)
check("the 2187 deterministic maps form 18 orbits", len(reps) == 18 and len(seen) == 2187)

best = max(best_reply(f, g) for f in reps for g in MAPS)
check("classical optimum with pairwise distinct starts is 7 (of 210)", best == 7)
f, g, h = (1, 2, 5, 0, 4, 5, 4), (0, 0, 5, 4, 4, 5, 2), (0, 0, 1, 5, 4, 2, 4)
check("the deterministic strategy in the paper is legal and scores 7",
      all(m in MAPS for m in (f, g, h)) and score(f, g, h) == 7)

# Table of largest permanents used in the proof.
PERMS = list(itertools.permutations(range(3)))
table, facts = {}, True
for bits in range(512):
    M = [[bits >> (3 * i + j) & 1 for j in range(3)] for i in range(3)]
    s = sum(map(sum, M))
    per = sum(M[0][p[0]] * M[1][p[1]] * M[2][p[2]] for p in PERMS)
    cols = [M[0][j] + M[1][j] + M[2][j] for j in range(3)]
    table[s] = max(table.get(s, 0), per)
    facts &= not (0 in cols and per > 0)                 # (P1)
    facts &= not (1 in cols and per > 2)
    facts &= not (min(cols) < 3 and per > 4)
    facts &= not (s <= 4 and per > 1)                    # (P2)
    facts &= not (s <= 6 and per > 2)
    facts &= not (s == 7 and per > 3)
    facts &= not ((s, per) in ((3, 1), (5, 2)) and 3 in cols)  # (P3)
print("      largest permanent of a 3x3 0/1 matrix with s ones:", table)
check("facts (P1), (P2), (P3) hold for all 512 matrices", facts)

# The free rule, in which equal starts are allowed. By Hoelder's inequality
# identical strategies are optimal there, so it is enough to enumerate those.
anyb = max(sum(m.count(a) ** 3 for a in range(7)) for m in MAPS)
print("      if equal starts were allowed, the classical optimum on M7 would be", anyb, "of 343")
print("All checks passed.")
