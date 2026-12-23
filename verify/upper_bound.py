"""NUMERICAL upper bounds when player 3 uses no entanglement (Table 3 of the paper).

Floating-point semidefinite programming. The output is evidence, not a proof.
For every orbit of deterministic maps of player 3 the score becomes a two-player
Bell expression. We bound each one with the NPA hierarchy at level 1+AB.
Needs numpy, scipy and cvxpy (with Clarabel). Usage:
    python3 upper_bound.py          all 18 orbits, about ten minutes
    python3 upper_bound.py K M      only orbits i with i mod M = K
"""
import itertools
import sys

import cvxpy as cp
import numpy as np
import scipy.sparse as sp

N = [sorted(j for j in range(7) if (i + j) % 7 in (0, 1, 3)) for i in range(7)]
LINE = {frozenset(n): i for i, n in enumerate(N)}
THROUGH = [[x for x in range(7) if a in N[x]] for a in range(7)]
AUT = [p for p in itertools.permutations(range(7)) if all(frozenset(p[a] for a in n) in LINE for n in N)]
ACT = [(p, [LINE[frozenset(p[a] for a in n)] for n in N]) for p in AUT]


def move(g, C):
    D = [0] * 7
    for x in range(7):
        D[g[1][x]] = g[0][C[x]]
    return tuple(D)


def orbits():
    seen, out = set(), []
    for C in itertools.product(*N):
        if C not in seen:
            o = {move(g, C) for g in ACT}
            seen |= o
            out.append((C, len(o)))
    return out


def terms(C):
    """(a, x, y): players 1, 2 start at x, y and both must reach a = C[z]."""
    out = []
    for z in range(7):
        x, y = [w for w in THROUGH[C[z]] if w != z]
        out += [(C[z], x, y), (C[z], y, x)]
    return out


def classical(t):
    best = 0
    for f in itertools.product(*N):
        best = max(best, sum(max(sum(1 for a, x, w in t if w == y and f[x] == a == b) for b in N[y])
                             for y in range(7)))
    return best


def components(t):
    left, out = set(range(7)), []
    while left:
        comp = {left.pop()}
        while True:
            new = {w for _, x, y in t if x in comp or y in comp for w in (x, y)} - comp
            if not new:
                break
            comp |= new
        left -= comp
        tt = [q for q in t if q[1] in comp]
        if tt:
            out.append(tt)
    return out


def npa(t, sym):
    """Level 1+AB bound; moments averaged over the player swap, transposition and sym."""
    ops = sorted({(x, a) for a, x, _ in t})
    words = [(None, None)] + [(o, None) for o in ops] + [(None, o) for o in ops] + [(o, p) for o in ops for p in ops]
    n, W = len(words), {w: i for i, w in enumerate(words)}

    def g_op(g, o):
        return None if o is None else (g[1][o[0]], g[0][o[1]])

    def prod(o, p):
        s = tuple(w for w in (o, p) if w is not None)
        if len(s) == 2:
            if s[0] == s[1]:
                return (s[0],)
            if s[0][0] == s[1][0]:
                return None                         # orthogonal projectors
        return s

    def key(i, j):
        a, b = prod(words[i][0], words[j][0]), prod(words[i][1], words[j][1])
        if a is None or b is None:
            return None
        cand = []
        for g in sym:
            u, v = tuple(g_op(g, o) for o in a), tuple(g_op(g, o) for o in b)
            cand += [(u, v), (u[::-1], v[::-1]), (v, u), (v[::-1], u[::-1])]
        return min(cand)

    ids, idx = {}, np.full((n, n), -1)
    for i in range(n):
        for j in range(i, n):
            k = key(i, j)
            if k is not None:
                idx[i, j] = idx[j, i] = ids.setdefault(k, len(ids))
    # block-diagonalise with the commuting symmetric matrices swap and g + g^-1
    H = np.zeros((n, n))
    for w, i in W.items():
        H[W[(w[1], w[0])], i] += 10
    if len(sym) > 1:
        g = next(h for h in sym if any(h[0][i] != i for i in range(7)))
        for w, i in W.items():
            j = W[(g_op(g, w[0]), g_op(g, w[1]))]
            H[j, i] += 1
            H[i, j] += 1
    ev, V = np.linalg.eigh(H)
    cuts = [0] + [i for i in range(1, n) if ev[i] - ev[i - 1] > 1e-6] + [n]
    y = cp.Variable(len(ids))
    r, c = np.nonzero(idx >= 0)
    L = sp.csr_matrix((np.ones(len(r)), (r * n + c, idx[r, c])), shape=(n * n, len(ids))).tocsc()
    cons = [y[ids[((), ())]] == 1]
    for lo, hi in zip(cuts, cuts[1:]):
        B, m = V[:, lo:hi], hi - lo
        cols = [(B.T @ (L[:, k].toarray().reshape(n, n) @ B)).reshape(-1) for k in range(len(ids))]
        K = np.array(cols).T
        K[abs(K) < 1e-11] = 0
        cons.append(cp.reshape(sp.csr_matrix(K) @ y, (m, m), order="C") >> 0)
    obj = sum(y[idx[W[((x, a), None)], W[(None, (w, a))]]] for a, x, w in t)
    prob = cp.Problem(cp.Maximize(obj), cons)
    prob.solve(solver=cp.CLARABEL)
    return prob.value, prob.status


if __name__ == "__main__":
    k, m = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (0, 1)
    for i, (C, size) in enumerate(orbits()):
        if i % m != k:
            continue
        t, total, status = terms(C), 0, set()
        for tt in components(t):
            if len(tt) == 2:
                total += 2                          # one meeting place, reached with certainty
                continue
            stab = [g for g in ACT if move(g, C) == C]
            order7 = [g for g in stab if len(stab) == 7]
            v, s = npa(tt, order7 or [(list(range(7)), list(range(7)))])
            total += v
            status.add(s)
        print(f"{i:2d} map {C} orbit size {size:3d} classical {classical(t)} NPA(1+AB) {total:.6f} {'/'.join(sorted(status))}", flush=True)
