"""Run leancap-run python3 -B fractional_maps.py in this directory."""

from collections import Counter
from fractions import Fraction
from math import gcd
from random import Random
from hom_quotients import hom, sizes

rng = Random(274920)


def mat(p, s, n):
    return tuple(tuple(rng.randrange(1 << n) for _ in range(s)) for _ in range(p))


def tests():
    stats = Counter()
    observed = Counter()
    for _ in range(1400):
        r, s = rng.randrange(1, 5), rng.randrange(1, 6)
        d, c = rng.randrange(1, 9), rng.randrange(1, 10)
        p = rng.randrange(2, 6)
        A, T = mat(p, r, d), mat(p, s, c)
        f, g = sizes(A), sizes(T)
        h = hom(A, d, T, c)
        for a, b in [
            (2, 5),
            (3, 5),
            (7, 10),
            (5, 6),
            (10, 11),
            (5, 2),
            (4, 3),
            (5, 4),
            (6, 5),
            (7, 6),
            (11, 10),
            (5, 3),
            (7, 4),
            (8, 5),
            (7, 3),
        ]:
            v = b * d - a * r - min([0] + [b * y - a * x for x, y in f])
            if all(y * b > a * x for x, y in g):
                # The strongest numerical obstruction at each z is at the largest
                # e with z > (a/b)e. For z>=b its ratio is at most one.
                L = max(
                    [Fraction(1)]
                    + [Fraction(b, z * (z * b - a * ((z * b - 1) // a))) for z in range(1, b)]
                )
                assert b * h <= L * v * c
                observed["global"] += 1
                observed["global with multiplier"] += L > 1
                observed["unit fails"] += b * h > v * c
                for M in range(1, s + 2):
                    if all(y * b - a * x >= b for x, y in g if x <= M):
                        assert b * M * h <= c * (v * M + b * r)
                        observed["short gaps"] += 1
            for j in range(1, b + 1):
                if any(y * b <= a * x for x, y in g if x <= j * r):
                    break
                if any(
                    z * (z * b - a * x) < b * gcd(z, x)
                    for x, y in g
                    if x <= j * r
                    for z in range(y, min(b, c + 1))
                ):
                    break
                assert j * h <= ((j * v + b - 1) // b) * c
                stats[a, b] += 1
    for n in range(1, 14):
        P = (tuple(1 << i for i in range(n)), tuple(1 << (i + 1) for i in range(n)))
        assert hom(P, n + 1, P, n + 1) == 1
        for j in range(1, n + 1):
            Q = (tuple(1 << i for i in range(j)), tuple(1 << (i + 1) for i in range(j)))
            assert hom(Q, j + 1, P, n + 1) == n - j + 1
        slope = 1 + (Fraction(1, n + 1) + Fraction(1, n)) / 2
        assert 0 < (n + 1 - slope * n) * (n + 1) < 1
    print("Local and amplified", sum(stats.values()), "over", len(stats), "slopes")
    print("Other tests", dict(observed))
    assert observed["unit fails"] and len(stats) == 15


def partial_matchings():
    checks = 0
    for e in range(1, 7):
        for d in range(e, 3 * e + 1):
            p = (d + e - 1) // e + 1
            arrows = [[0] * e for _ in range(p)]
            step = 0
            for i in range(e):
                for j in range(d):
                    if min((i + 1) * d, (j + 1) * e) > max(i * d, j * e):
                        assert arrows[step % p][i] == 0
                        arrows[step % p][i] = 1 << j
                        step += 1
            for u, v in sizes(arrows):
                assert e * v >= d * u
                checks += 1
    print("Matching construction, nonzero subspaces", checks)


if __name__ == "__main__":
    tests()
    partial_matchings()
