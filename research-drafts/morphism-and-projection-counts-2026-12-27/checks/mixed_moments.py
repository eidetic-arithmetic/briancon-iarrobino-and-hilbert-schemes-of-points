"""Check rank moments, the reverse map, and the two endpoints.

Run leancap-run python3 -B mixed_moments.py. Binary matrices use columns.
"""

from collections import Counter
from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import prod
from operator import xor
from random import Random

from border_planes import gamma, relations
from hom_quotients import apply
from middle_module import rank, spaces
from two_pivots import transpose

rng = Random(310420)
stats = Counter()


def power(i):
    return F(2) ** i


def onto(a, j):
    return prod(2**a - 2**i for i in range(j))


def gaussian(n, k):
    return 0 if not 0 <= k <= n else onto(n, k) // onto(k, k)


def lists(n, g):
    return product(range(1 << n), repeat=g)


def raw(R, S, Z, c, v, w, g):
    freq = Counter()
    for a in lists(c, g):
        high = [i << w for i in gamma(R, a)]
        z = gamma(Z, a)
        for f in lists(v, g):
            low = gamma(S, f)
            freq[rank(h ^ l ^ x for h, l, x in zip(high, low, z, strict=True))] += 1
    assert sum(freq.values()) == 2 ** (g * (c + v))
    return [sum(m * power(-n * r) for r, m in freq.items()) for n in range(5)]


def check(p, c, v, d, w, g):
    R, S, Z = (
        tuple(tuple(rng.getrandbits(y) for _ in range(x)) for _ in range(p))
        for x, y in [(c, d), (v, w), (c, w)]
    )
    Q, z = relations(S)
    if z > 6 or g * (v + c) > 14:
        return
    T = tuple(transpose(M, z) for M in Q)
    Rd = tuple(transpose(A, d) for A in R)
    # Reverse equations as columns. Check also from changes of splitting.
    psi = [
        reduce(
            xor,
            (sum(M[i] << (v * k) for k in range(c) if A[j] >> k & 1) for M, A in zip(T, Rd)),
        )
        for i in range(z)
        for j in range(d)
    ]
    eta = z * d - rank(psi)

    def pack(blocks):
        return sum(x << (d * j) for j, x in enumerate(sum(blocks, ())))

    changes = [
        pack(tuple(tuple(M[i] if h == j else 0 for h in range(v)) for M in R))
        for i in range(c)
        for j in range(v)
    ]
    changes += [
        pack(tuple(tuple(((u >> j) & 1) << i for u in M) for M in S))
        for i in range(d)
        for j in range(w)
    ]
    assert eta == p * v * d - rank(changes)
    stats["positive error dimension" if eta else "exact product"] += 1
    split = raw(R, S, tuple((0,) * c for _ in R), c, v, w, g)
    shifted = raw(R, S, Z, c, v, w, g)
    alpha = min((F(rank(gamma(Rd, E)), len(E)) for E in spaces(d) if E), default=p)
    sigma = min((F(rank(gamma(T, H)), len(H)) for H in spaces(z) if H), default=p)
    if alpha + sigma > p:
        assert eta == 0
        stats["strict gap"] += 1

    def U(j, t):
        return sum(power(-(g - t) * rank(gamma(Rd, E))) for E in spaces(d) if len(E) == j)

    labels = Counter((len(B), rank(gamma(T, B))) for B in spaces(z))

    def V(l, t):
        return sum(
            num * onto(l, k) * gaussian(v - b, t - b)
            for (k, b), num in labels.items()
            if k <= l
        )

    for n in range(len(split)):
        est = sum(
            power(c * g - n * d - n * p * t) * onto(g, t) * onto(n, j) * U(j, t) * V(n - j, t)
            for j in range(min(n, d) + 1)
            for t in range(min(g, v) + 1)
        )
        assert shifted[n] <= split[n]
        assert est <= split[n] <= est * power(eta)
        stats["moment"] += 1
        stats["strict affine saving"] += shifted[n] < split[n]
        stats["correction needed"] += est < split[n]


def costs():
    # The quadratic test on the entire interval uses monotonicity in y=1-r.
    # Its maximum for a fixed y also includes endpoints.
    y = F(191, 500)

    def left(u):
        return F(1, 2) - 4 * y / 3 + (y / 2 - F(1, 10)) * u - 5 * y * u * u / 8

    u0 = (y / 2 - F(1, 10)) * 4 / (5 * y)
    assert 0 < u0 < 1 and max(map(left, (0, u0, 1))) < 0
    assert F(-4, 3) + F(1, 2) < 0
    assert F(5, 2) * y - F(2, 5) > 2 * y / 3 and 2 * y - F(1, 2) > 2 * y / 3
    assert 3 - 2 * (1 - y) - F(14, 15) > 0
    assert 3 * (1 - y) - (1 - y) ** 2 + F(14, 15) * y < F(5, 2)

    # Check identities on independent dimensions, including m < 1,
    # without assuming any of the resulting tests succeed.
    for _ in range(1500):
        p = rng.randint(2, 7)
        beta, sigma = (F(rng.randint(2, 5 * p), 5) for _ in range(2))
        m, lam, zeta = (F(rng.randint(1, 50), 20) for _ in range(3))
        t, r, x0 = (F(rng.randint(0, 20), 20) for _ in range(3))
        x = (1 - t) * x0
        r *= min(m, 1)
        tau = (1 + m - 2 * r) / p
        j = min(lam, tau) * F(rng.randint(0, 20), 20)
        k = (tau - j) * F(rng.randint(0, 20), 20)
        A, B = beta * (1 - r) - lam, sigma * (m - r) - zeta
        Xi = p * r - r * r + tau * (1 + lam)

        def rawcost(t, x):
            return (
                t * (1 - x + m - t)
                + tau * (p * r + x - p * t)
                + j * (lam + tau - j - beta * (1 - x - t))
                + k * (zeta + tau - j - k - sigma * (m - t))
                - r * (1 + m - r)
                - x * (Xi - p * r)
            )

        top = (
            (tau - A) * j
            + (tau - B) * k
            + (beta * j + sigma * k) ** 2 / 4
            - j * j
            - k * k
            - j * k
        )
        assert rawcost(t, 0) == top - (t - r - (beta * j + sigma * k) / 2) ** 2
        assert rawcost(t, x) == (1 - x0) * rawcost(t, 0) + x0 * (
            (1 - t) * rawcost(0, 1) + t * rawcost(1, 0)
        )
        assert rawcost(0, 1) == -(tau - j) * (lam - j) + k * (tau + zeta - sigma * m - j - k)
        if j + k:
            z, u = j + k, j / (j + k)
            L = tau - A * u - B * (1 - u)
            H = (
                tau * ((beta * u + sigma * (1 - u)) ** 2 / 4 + u * (1 - u))
                - A * u
                - B * (1 - u)
            )
            assert top / z == (1 - z / tau) * L + (z / tau) * H
        stats["weighted labels"] += 1


if __name__ == "__main__":
    for _ in range(130):
        check(
            rng.randint(2, 4),
            rng.randint(1, 4),
            rng.randint(1, 3),
            rng.randint(1, 3),
            rng.randint(1, 6),
            rng.randint(0, 3),
        )
    costs()
    assert all(
        stats[name]
        for name in (
            "exact product",
            "correction needed",
            "strict affine saving",
            "strict gap",
        )
    )
    print(dict(sorted(stats.items())))
