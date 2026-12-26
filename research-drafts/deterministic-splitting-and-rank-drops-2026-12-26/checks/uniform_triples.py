"""Exact finite checks for uniform-triples.tex.

Run leancap-run python3 -B research/local-algebras/checks/uniform_triples.py.
Check incidences on specific triples, a conditioned distribution, and
integer size inequalities. These are identities, not tests of convergence.
"""
from collections import Counter
from itertools import product
from math import prod
from random import Random

from fixed_span import gaussian, planes
from random_planes import perp, stable, systems
from rank_updates import joint, rank, transpose


def reflect(q, p, n, A):
    """Reflect an onto row. Return the projections from its kernel."""
    row = tuple(sum(t, ()) for t in zip(*A))
    K = perp(q, p*n, row)
    assert len(K) == p*n-len(row)
    col = transpose(K)
    return tuple(col[i:i+n] for i in range(0, p*n, n))


def labels(q, n, y, A):
    return Counter((L, y-rank(q, joint(q, A, J)))
                   for L in range(n+1) for J in planes(q, n, L))


def full_row_kernels():
    checks = 0
    for q, p, n, y in ((2, 3, 2, 2), (2, 4, 1, 3), (3, 3, 1, 2)):
        kernels = Counter()
        for A in systems(q, p, n, y):
            row = tuple(sum(t, ()) for t in zip(*A))
            if rank(q, row) == y:
                kernels[perp(q, p*n, row)] += 1
        assert len(kernels) == gaussian(q, p*n, y)
        assert set(kernels.values()) == {prod(q**y-q**i for i in range(y))}
        checks += sum(kernels.values())
    print(f"{checks:,} surjective rows grouped by reflected source")


def marked():
    # A reflected incidence is an e-plane of relations over an L-plane.
    checked = strict = slopes = 0
    rng = Random(78821)
    for q, p, n, y in ((2, 3, 5, 13), (3, 3, 4, 10), (2, 4, 4, 14),
                        (2, 3, 4, 9), (3, 5, 3, 11), (2, 4, 4, 12)):
        prime = p*n-y
        for sample in range(9):
            if not sample:
                A = stable(q, p, n, y)
            else:
                while True:
                    A = tuple(tuple(tuple(rng.randrange(q) for _ in range(n))
                                    for _ in range(y)) for _ in range(p))
                    if rank(q, tuple(sum(t, ()) for t in zip(*A))) == y:
                        break
            K = reflect(q, p, n, A)
            Z, W = labels(q, n, y, A), labels(q, prime, n, K)
            expands = all(n*(y-m) >= y*l for l, m in Z)
            assert expands == all(prime*(n-m) >= n*l for l, m in W)
            slopes += 1
            for L, M in product(range(n+1), range(y+1)):
                e = p*L-y+M
                if e < 0:
                    continue
                incident = sum(v*gaussian(q, m, n-L) for (t, m), v in W.items() if t == e)
                surplus = sum(Z[L, M+i]*gaussian(q, e+i, e) for i in range(1, y-M+1))
                assert incident == Z[L, M]+surplus
                if p*e <= L and e <= prime:
                    assert incident >= gaussian(q, prime, e)*gaussian(q, n-p*e, L-p*e)
                checked += 1
                strict += surplus > 0
    assert strict
    print(f"{checked:,} reflected counts, {strict:,} strict surplus corrections, {slopes} slope tests")


def quotient_checks():
    checks = 0
    for q, n, y in ((2, 5, 1), (2, 3, 1), (3, 3, 1), (2, 2, 2)):
        count = Counter()
        # For y=1 a kernel with zero bottom is precisely a plane in the
        # joint column kernel. Count it from the column rank.
        for A in systems(q, 3, n, y):
            if y == 1:
                width = n-rank(q, sum(A, ()))
                for t in range(n+1):
                    count[t, 0] += gaussian(q, n, t)
                    count[t, 1] += gaussian(q, width, n-t)
            else:
                Z = labels(q, n, y, A)
                for t, u in product(range(n+1), range(y+1)):
                    count[t, u] += sum(v*gaussian(q, m, u)
                                       for (l, m), v in Z.items() if l == n-t)
        for t, u in count:
            assert count[t, u] == (gaussian(q, n, t)*gaussian(q, y, u)
                                   * q**(3*(n*y-(n-t)*u)))
            checks += 1
    print(f"{checks:,} quotient sizes checked over full arrow spaces")


def sizes():
    checked = discarded = near = 0
    for p in (3, 4, 5, 23):
        # Start in the compact interval and reverse many steps. The margin
        # at a ray can be far below one dimension. Use integers throughout.
        for a, b in ((1, 1), (3, 2), (3, 5), (4, 3), (4, 7)):
            n, y = a, b
            V = p*n*y-n*n-y*y
            assert V > 0
            for _ in range(30):
                n, y = y, p*y-n
                assert p*n*y-n*n-y*y == V
                near += int(n > V**2)
        for n in range(2, 25):
            for y in range((p*n)-(n//2), p*n):
                prime = p*n-y
                V = p*n*y-n*n-y*y
                if V <= 0:
                    continue
                assert V == p*prime*n-prime*prime-n*n and 2*prime <= n
                for L in range(1, n):
                    for M in range(max(0, y-p*L), y+1):
                        e = p*L-y+M
                        E = L*(n-L)-M*e
                        if E <= 0:
                            continue
                        assert M*n < y*(n-L) and e < prime
                        assert e*(prime-e)-(n-L)*(p*e-L) == E
                        assert y-2*M-p*(2*L-n) == p*n-y-2*e
                        checked += 1
                        for i in range(1, min(15, y-M)+1):
                            assert L*(n-L)-(M+i)*(e+i)+e*i == E-M*i-i*i
                            discarded += 1
    print(f"{checked:,} positive exponents, {discarded:,} surplus prices, {near:,} near-ray steps")


if __name__ == "__main__":
    full_row_kernels()
    marked()
    quotient_checks()
    sizes()
