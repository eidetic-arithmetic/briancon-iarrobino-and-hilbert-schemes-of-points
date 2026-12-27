"""Run leancap-run python3 -B two_pivots.py. All vector entries are binary."""

from collections import Counter
from fractions import Fraction
from functools import reduce
from operator import xor
from random import Random

from hom_quotients import apply, sizes
from middle_module import rank, spaces

rng = Random(122779)
stats = Counter()


def span(rows):
    piv = {}
    for v in rows:
        v = mod(v, piv.values())
        if v:
            piv[v.bit_length()] = v
    return tuple(piv.values())


def mod(x, B):
    for y in B:
        if x & (1 << (y.bit_length() - 1)):
            x ^= y
    return x


def deps(cols):
    piv, kernel = {}, []
    for i, x in enumerate(cols):
        y = 1 << i
        while x and x.bit_length() in piv:
            b, c = piv[x.bit_length()]
            x ^= b
            y ^= c
        if x:
            piv[x.bit_length()] = (x, y)
        else:
            kernel.append(y)
    return tuple(kernel)


def transpose(F, v):
    return tuple(sum(((x >> i) & 1) << j for j, x in enumerate(F)) for i in range(v))


def mat(n, m):
    return tuple(rng.getrandbits(m) for _ in range(n))


def add(F, G):
    return tuple(map(xor, F, G))


def graph(F, S, Q, k):
    T = tuple(transpose(M, k) for M in Q)
    return tuple(
        reduce(xor, (apply(A, apply(F, B[j])) for A, B in zip(S, T))) for j in range(k)
    )


def pivot(F, v, D, E):
    """Repeatedly remove a rank-one pivot by contractions killing D and E."""
    R = F
    left = deps(transpose(D, v))
    right = deps(transpose(E, len(F)))
    steps = 0
    while True:
        for y in right:
            u = apply(R, y)
            x = next((x for x in left if (x & u).bit_count() % 2), None)
            if x is not None:
                R = add(R, tuple(u if (x & z).bit_count() % 2 else 0 for z in R))
                steps += 1
                break
        else:
            break
    G = add(F, R)
    assert rank(G) == steps == rank(F) - rank(R)
    assert rank(R + D) == rank(transpose(R, v) + E) == rank(R)
    return G, R, steps


def slope(A):
    p = len(A)
    profile = sizes(A)
    plain = min(Fraction(d, t) for t, d in profile)
    if any(d < p for t, d in profile if t == 1):
        return plain, False
    high = min([p - Fraction(1, 3)] + [Fraction(d - p, t - 1) for t, d in profile if t > 1])
    return max(0, high), high > 0


def inspect(A, U, I, m, alpha, exact):
    p, t, v = len(A), len(U), len(A[0])
    I = span(I)
    cols = tuple(mod(apply(M, u), I) for M in A for u in U)
    R = deps(cols)

    def components(r):
        return tuple((r >> (t * j)) & ((1 << t) - 1) for j in range(p))

    core = span(apply(U, z) for r in R for z in components(r))
    lam = 1 / (p - Fraction(alpha)) if alpha < p else 1
    best = None
    for B in spaces(t):
        D = tuple(apply(U, y) for y in B)
        d = p * len(D) - rank(mod(apply(M, y), I) for M in A for y in D)
        gap = len(D) - lam * d
        if best is None or gap < best[0]:
            best = gap, D, len(R) - d
    _, D, e = best
    assert rank(core + D) == len(core)
    assert len(core) - len(D) <= p * e
    if exact and R:
        # Independent matrix of equations in the vt entries of the bottom map.
        def column(y, i):
            return sum(
                reduce(xor, (M[y] for M, z in zip(A, components(r)) if (z >> i) & 1), 0)
                << (m * j)
                for j, r in enumerate(R)
            )

        cost = t * v - rank(column(y, i) for y in range(v) for i in range(t))
        assert cost <= v * (t - len(D) - lam * e)
        stats["homogeneous assignments"] += 1
        stats["nontrivial positive bound"] += cost > 0
    return core, D, e, lam


def test(F, S, Q, P, m, k):
    p, c, v = len(S), len(F), len(S[0])
    a, ax = slope(S)
    b, bx = slope(Q)
    S0 = inspect(S, span(F), P, m, a, ax)[0]
    Q0 = inspect(Q, span(transpose(F, v)), transpose(P, m), k, b, bx)[0]
    G, R, w = pivot(F, v, S0, Q0)
    j = rank(add(P, graph(R, S, Q, k)))
    assert rank(graph(G, S, Q, k)) == p * w
    assert rank(add(P, graph(F, S, Q, k))) == p * w + j
    stats["first pivot positive"] += w > 0
    U, B = span(R), span(transpose(R, v))
    X, D, e, lam = inspect(S, U, P, m, a, ax)
    Y, E, f, mu = inspect(Q, B, transpose(P, m), k, b, bx)
    assert rank(X + S0) == len(X) == len(S0)
    assert rank(Y + Q0) == len(Y) == len(Q0)
    t = len(U)
    assert pivot(R, v, X, Y)[2] == 0
    assert j >= b * (t - len(X)) + a * (t - len(Y))
    G, R0, w = pivot(R, v, D, E)
    h, h2 = t - len(D), t - len(E)
    j0 = rank(add(P, graph(R0, S, Q, k)))
    assert j >= p * w + j0 - e - f
    assert j >= p * w + b * (h - w) + a * (h2 - w) - e - f
    stats["second pivot positive"] += w > 0
    L = Fraction(c + v, p)
    if a * L > c and b * L > v and j:
        assert v * (h - lam * e) + c * (h2 - mu * f) < L * j
        stats["strict savings"] += 1
    stats["instances"] += 1


def main():
    for _ in range(1800):
        p = rng.randrange(3, 6)
        v, c = rng.randrange(2, 6), rng.randrange(2, 6)
        m, k = rng.randrange(2, p * v + 3), rng.randrange(2, p * c + 3)
        S = tuple(mat(v, m) for _ in range(p))
        Q = tuple(mat(c, k) for _ in range(p))
        F = mat(c, v)
        r = rng.randrange(min(k, m) + 1)
        M = mat(r, m)
        P = tuple(apply(M, z) for z in mat(k, r))
        if rng.randrange(4) == 0:
            P = add(P, graph(F, S, Q, k))
        test(F, S, Q, P, m, k)
    print(dict(stats))
    assert min(stats.values()) > 0


if __name__ == "__main__":
    main()
