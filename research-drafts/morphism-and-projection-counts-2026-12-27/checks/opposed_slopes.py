"""Replay both flags, the real weighted counts, and the dimension estimates.

Run leancap-run python3 -B opposed_slopes.py. Matrices are binary by columns.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod
from random import Random

from border_planes import gamma, matrices, relations
from hom_quotients import apply
from middle_module import rank, spaces
from two_pivots import add, deps, graph, transpose

rng = Random(8017091)
stats = Counter()


def mat(c, d):
    return tuple(rng.getrandbits(d) for _ in range(c))


def tuple_row(R, a):
    return tuple(tuple(apply(A, x) for x in a) for A in R)


def annihilator(U, n):
    return deps(transpose(U, n))


def flags():
    for _ in range(260):
        p = rng.randrange(3, 6)
        c, v, D, W = (rng.randrange(1, 6) for _ in range(4))
        g = rng.randrange(1, 5)
        R, S, Z = (tuple(mat(x, y) for _ in range(p)) for x, y in [(c, D), (v, W), (c, W)])
        a = mat(g, c)
        Ra = tuple_row(R, a)
        Q, k = relations(Ra)
        a_dual = transpose(a, c)
        R_dual = tuple(transpose(A, D) for A in R)
        whole = sum(Ra, ())
        U = annihilator(whole, D)
        u = len(U)
        assert not any(apply(a_dual, x) for x in gamma(R_dual, U))
        minimal = (0, 0)
        data = {}
        for J in spaces(g):
            w = len(J)
            A = tuple(apply(a, x) for x in annihilator(J, g))
            E = annihilator(gamma(R, A), D)
            r = len(E)
            assert rank(E + U) == r
            assert rank(J + tuple(apply(a_dual, y) for y in gamma(R_dual, E))) == w
            joint = rank(gamma(Q, J))
            assert joint == p * w - (r - u)
            minimal = min(minimal, (w - r + u, -w))
            data[J] = w - r + u, r
            stats["two annihilators"] += 1
        for J, (gap, r) in data.items():
            if (gap, -len(J)) != minimal:
                continue
            assert r - u >= len(J)
            for X, (other, _) in data.items():
                if len(X) > len(J) and rank(X + J) == len(X):
                    assert other > gap
                    stats["strict quotient"] += 1
        for _ in range(20):
            f, y = mat(g, v), mat(g, v)
            F = add(f, y)
            r = D - rank(gamma(R, tuple(apply(a, x) for x in deps(F))))
            Z0 = graph(a, Z, Q, k)
            h = max(rank(add(Z0, graph(M, S, Q, k))) for M in [f, y])
            direct = max(
                rank(
                    tuple(
                        (z << W) ^ u1 ^ u2
                        for z, u1, u2 in zip(
                            whole, sum(tuple_row(Z, a), ()), sum(tuple_row(S, M), ())
                        )
                    )
                )
                for M in [f, y]
            )
            assert direct == D - u + h
            assert rank(gamma(S, F)) <= 2 * h + (r - u)
            stats["differences"] += 1


@cache
def gaussian(n, j):
    if j < 0 or j > n:
        return 0
    return prod((1 << n) - (1 << i) for i in range(j)) // prod(
        (1 << j) - (1 << i) for i in range(j)
    )


def weighted():
    # Compute actual submodules by top plane, image, invariant bottom, graph.
    # Compare to full list enumeration independently of that parametrization.
    for _ in range(42):
        c, v, D, W = 2, 2, rng.randrange(1, 4), rng.randrange(1, 6)
        p, y, x = 3, D + W, c + v
        R = tuple(mat(c, D) for _ in range(p))
        S = tuple(mat(v, W) for _ in range(p))
        Z = tuple(mat(c, W) for _ in range(p))
        for split in (False, True):
            A = tuple(
                tuple((a << W) ^ (0 if split else z) for a, z in zip(M, P)) + L
                for M, L, P in zip(R, S, Z)
            )
            planes = Counter((len(U), rank(gamma(A, U))) for U in spaces(x))
            counts = Counter()
            for (t, r), n in planes.items():
                for j in range(r, y + 1):
                    counts[t + j, t + j - r] += (
                        n * gaussian(y - r, j - r) * (1 << (t * (y - j)))
                    )
            hist = [Counter(rank(gamma(A, F)) for F in matrices(g, x)) for g in range(4)]
            for b in range(4):
                for d in range(x + y + 1):
                    actual = sum(
                        n << (b * e) for (e, l), n in counts.items() if l <= b and e <= d
                    )
                    terms = [
                        sum(n for r, n in hist[g].items() if r <= d - g)
                        << ((b - g) * d + y * g)
                        for g in range(min(b, d) + 1)
                    ]
                    assert max(terms) <= actual <= 4 * sum(terms)
                    stats["weighted budgets"] += 1


def arithmetic():
    # Parameters of the example in Section 1, scale G=40.
    a = beta = Fraction(5, 2)
    G = v = 40
    D = 16
    H = 2 * (G + v) / a
    B = beta * G - D
    for g in range(28, 41):
        x = G - g
        for r in range(D + 1):
            for u in range(r + 1):
                for t in range(min(g, int((r + u + 2 * x) / a)) + 1):
                    value = (
                        t * (g + v - t)
                        + r * (D - r)
                        + u * (r - u)
                        - beta * ((g - t) * r + t * u)
                    )
                    z = Fraction(r + u, 2)
                    k = Fraction(r - u, 2)
                    assert value == (
                        t * (g + v - t)
                        - (B - beta * x) * z
                        - z * z
                        + (2 * beta * t - beta * g + D) * k
                        - 3 * k * k
                    )
                    assert value <= H * x - (B - H) * z + beta * x * z - z * z
                    assert value <= (H + beta**2 * 3 * G / 40) * x - (B - H) * z
                    stats["summation tests"] += 1
    for p in range(3, 8):
        for w in range(1, 9):
            for x, ell in product(range(w + 1), repeat=2):
                if ell > x:
                    continue
                for m in [Fraction(1, p - 1), Fraction(7, 5), Fraction(p - 1)]:
                    nu = Fraction(9, 10)
                    assert nu * x + m * ell <= (nu + m) * ((p - 1) * x + ell) / p
                    stats["mixed projection savings"] += 1


if __name__ == "__main__":
    flags()
    weighted()
    arithmetic()
    print(dict(stats))
    assert min(stats.values()) > 0
