"""Replay the hyperplane rule over F_2, then check all arithmetic endpoints.

Run leancap-run python3 -B hyperplane_moments.py. No floating point arithmetic.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random

from middle_module import rank, spaces, values, reduce_by
from two_pivots import deps

stats = Counter()
rng = Random(897121)


def ratio(p, n, K):
    """Take the row R* to be the quotient by K, given here by its basis."""
    K = tuple(sum(v << (n * i) for i, v in enumerate(row)) for row in K)
    bits = (1 << n) - 1

    def coord(v, i):
        return (v >> (i * n)) & bits

    assert rank(K) == len(K)
    lookup = {frozenset(values(E)): E for E in spaces(n)}
    data, edges = {}, defaultdict(set)
    for E in spaces(n):
        j = len(E)
        part = tuple(
            v for v in values(K) if all(not reduce_by(coord(v, i), E) for i in range(p))
        )
        rho = rank(part)
        if 2 * rho > j:
            return False
        data[E] = (rho, p * j - rho, part)
    # Enumerate actual elementary deletions and extensions independently.
    for E in spaces(n):
        j = len(E)
        if not j:
            continue
        rho, a, part = data[E]
        third = tuple(coord(v, p - 1) for v in part)
        count = 0
        for v in range(1, 1 << j):
            B0 = tuple(values(E)[y] for y in deps((v >> i & 1) for i in range(j)))
            if rank(B0 + third) > j - 1:
                continue
            count += 1
            B = lookup[frozenset(values(B0))]
            h, k, _ = data[B]
            assert a - k == p - rho + h and 1 <= a - k <= p
            if a - k == 1:
                L = next(x for x in E if reduce_by(x, B))
                edges[B].add(reduce_by(L, B))
                assert all(
                    any(not reduce_by(coord(z, i), B) for z in part) for i in range(p - 1)
                )
            stats["equations dropped", a - k] += 1
        assert count >= 1 << (j - rho - 1)

    for B, rows in edges.items():
        h, _, _ = data[B]
        y = rank(rows)
        qrows = [sum(reduce_by(coord(t, i), B) << (n * i) for i in range(p)) for t in K]
        tests = [v << (n * i) for v in rows for i in range(p - 1)]
        assert rank(tests) == (p - 1) * y
        assert rank(tests + qrows) == rank(qrows)
        assert 2 * (h + (p - 1) * y) <= len(B) + y
        stats["reverse families"] += 1

    for g in (n, n + 1, 2 * n, 3 * n + 1):
        M = [
            sum(F(1, 1 << (g * data[E][1])) for E in data if len(E) == j)
            for j in range(n + 1)
        ]
        for j in range(1, n + 1):
            # For p>=3 the proof gives an absolute binary prefactor of 4.
            assert M[j] ** 2 * 2 ** (2 * g + j) <= 16 * M[j - 1] ** 2
        stats["ratios"] += n
    return True


def endpoints():
    def W(z, u=F(3, 5)):
        if z <= F(11, 12):
            return max(z - F(1, 8), 0) ** 2 / 4
        return (z - F(11, 12)) * u + F(19, 48) ** 2

    def D2(z, b, u, p=3):
        e = z / p
        return e * ((p - F(1, 2)) * u - F(2, 5) + b + e - (u + F(9, 8)) / p) - u * b / 2

    cuts = (F(8, 25), F(9, 10), F(11, 12), F(6, 5))
    for i, tol in enumerate((F(1, 1000), F(9, 100), F(1, 25))):
        for z, u in product(cuts[i : i + 2], (F(3, 5), F(1))):
            assert u * (F(49, 72) * z - F(1, 5)) - (F(1, 400) if i else 0) > W(z, u) + tol

    for z in (F(1, 8), F(8, 25)):
        assert F(27, 800) * z > W(z)
        assert F(3, 5) * (F(23, 25) * z - F(1, 11)) > W(z)
    for b, z0 in ((F(0), F(6, 25)), (F(9, 40), F(8, 25))):
        for z in (F(1, 8), z0):
            e = z / 3
            assert e * (F(1, 40) + b / 6 + e / 4) > W(z)
    for z, b in product((F(6, 25), F(8, 25)), (F(0), F(9, 40))):
        for u in (F(3, 5) + b, F(1)):
            assert D2(z, b, u) > W(z) + F(9, 1000)

    for p in range(3, 14):
        for _ in range(160):
            draw = lambda: F(rng.randint(0, 120), 120)
            lam = draw() / (p - F(1, 2))
            u = F(3, 5) + F(2, 5) * draw()
            b = min(u - F(3, 5), lam) * draw()
            e = (lam - b) * draw()
            t = u * draw()
            h = t * draw() / 2
            tau = (u + F(9, 8)) / p
            z = p * e
            L1 = e * (u - b / 2 + e / 4 - tau)
            L2 = e * ((p - F(1, 2)) * u - lam + b + e - tau) - u * b / 2
            assert L2 == u * z - e * tau - u * lam / 2 + (u / 2 - e) * (lam - e - b)
            assert max(L1, L2) >= W(z, u)
            assert W(z, u) >= (z - F(1, 8)) * t - t * t + h * (tau - F(3, 2) + 2 * t - h)
            assert (p - F(1, 2)) * lam + p - F(3, 2) >= tau + p * lam
            stats["arithmetic"] += 1


if __name__ == "__main__":
    # The first system exercises a one-equation decrease.
    assert ratio(3, 4, ((1, 2, 0), (4, 1, 8)))
    for n, p in product((3, 4, 5, 6), (3, 4, 5)):
        for _ in range(3):
            K = tuple(tuple(rng.getrandbits(n) for _ in range(p)) for _ in range(n // 2))
            stats["passed expansion"] += ratio(p, n, K)
    assert stats["reverse families"] and stats["equations dropped", 1]
    endpoints()
    print(dict(stats))
