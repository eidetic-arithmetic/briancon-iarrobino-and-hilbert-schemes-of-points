"""Small independent binary check of arithmetic factors, local and window estimates."""

from fractions import Fraction
from itertools import product
from math import gcd
from functools import lru_cache


def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def maps(n, m):
    return list(product(range(1 << m), repeat=n))


def apply(A, u):
    z = 0
    for i, x in enumerate(A):
        if u >> i & 1:
            z ^= x
    return z


def tuples(n, m):
    for A in product(maps(n, m), repeat=2):
        dims = [0]
        if n:
            dims.append(min(rank([apply(a, x) for a in A]) for x in range(1, 1 << n)))
        joint = rank([x for a in A for x in a])
        if n == 2:
            dims.append(joint)
        yield n, m, A, tuple(dims), joint == m


def hom(A, T):
    e, d, P, *_ = A
    v, w, Q, *_ = T
    rows = []
    for p, q in zip(P, Q):
        for i in range(e):
            for j in range(w):
                row = sum(1 << (i * v + h) for h, u in enumerate(q) if u >> j & 1)
                row += sum(1 << (e * v + k * w + j) for k in range(d) if p[i] >> k & 1)
                rows.append(row)
    return e * v + d * w - rank(rows)


@lru_cache(None)
def maxcost(A, T):
    return max(hom(a, t) for a in G[A] for t in G[T])


def checks(A, T):
    e, d, P, gen = A
    v, w, Q, _ = T
    H = maxcost(A, T)
    count = 0
    for b in range(1, 10):
        for a in range(1, 3 * b):
            if gcd(a, b) > 1:
                continue
            # All scaled defects use denominator b.
            Z = b * d - a * e - min(b * x - a * i for i, x in enumerate(P))
            gaps = [b * x - a * i for i, x in enumerate(Q)]
            strict = lambda lim: all(gaps[i] > 0 for i in range(1, min(v, lim) + 1))
            extra = lambda lim: all(
                z * (b * z - a * i) >= b * gcd(z, i)
                for i in range(1, min(v, lim) + 1)
                for z in range(Q[i], min(w + 1, b))
            )
            factors = [
                Fraction(b, z * (b * z - a * i))
                for z in range(1, b)
                for i in range(1, (z * b - 1) // a + 1)
            ]
            ratio = max([Fraction(1)] + factors)
            if strict(v):
                assert b * H <= ratio * Z * w, (A, T, a, b, H)
            den = b // gcd(Z, b)
            for j in range(1, den + 1):
                if strict(j * e) and extra(j * e):
                    assert j * H <= ((j * Z + b - 1) // b) * w, (A, T, a, b, j, H)
            if gen and ratio == 1 and b * e > 0:
                for ell in range(v + 1):
                    if any(gaps[i] <= 0 for i in range(ell + 1, min(v, b * e) + 1)):
                        continue
                    best = min(gaps[: ell + 1])
                    # Largest dimension among all minimizers, recorded via minimum image dimensions.
                    jj = max(i for i in range(ell + 1) if gaps[i] == best)
                    if jj < b * e:
                        assert b * (H - e * jj) <= (Z + a * ((jj + b - 1) // b)) * w, (
                            A,
                            T,
                            a,
                            b,
                            jj,
                            H,
                        )
            count += 1
    return count


G = {}
for e in range(3):
    for d in range(3):
        for t in tuples(e, d):
            G.setdefault(t[:2] + t[3:], []).append(t)
print("groups", len(G), "tuples", sum(map(len, G.values())))
print("bound groups checked", sum(checks(A, T) for A in G for T in G))
