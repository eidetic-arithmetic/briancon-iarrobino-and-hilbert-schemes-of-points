"""Check the actual, augmented, and restricted image dimensions over F_2.

Run leancap-run python3 -B border_planes.py in this directory.
"""

from collections import Counter
from math import prod
from random import Random

from hom_quotients import apply
from middle_module import rank, spaces
from two_pivots import deps, graph, transpose

rng = Random(275122)


def mat(c, d):
    return tuple(rng.getrandbits(d) for _ in range(c))


def gamma(A, U):
    return tuple(apply(M, z) for M in A for z in U)


def relations(R):
    c = len(R[0])
    K = deps(x for M in R for x in M)
    Q = tuple(
        transpose(tuple((z >> (i * c)) & ((1 << c) - 1) for z in K), c) for i in range(len(R))
    )
    return Q, len(K)


def counts(p, c, v, d, m, repeats):
    R = tuple(mat(c, d) for _ in range(p))
    S = tuple(mat(v, m) for _ in range(p))
    Z = tuple(mat(c, m) for _ in range(p))
    d0 = rank(x for M in R for x in M)
    Q, k = relations(R)
    T = tuple(transpose(M, k) for M in Q)
    stats = Counter()
    for _ in range(repeats):
        z, l = rng.randrange(c + 1), rng.randrange(v + 1)
        Y = rng.choice([U for U in spaces(c) if len(U) == z])
        P = deps(transpose(Y, c))
        y = transpose(Y, c)
        # Kernel list is allowed to have dependencies.
        x = (
            mat(l, v)
            if rng.randrange(2)
            else rng.choice([B for B in spaces(v) if len(B) == l])
        )
        f = mat(c, v)
        A = tuple(
            tuple((r << m) ^ a ^ apply(M, b) for r, a, b in zip(R0, Z0, f))
            for R0, Z0, M in zip(R, Z, S)
        )
        top = gamma(A, P)
        low = gamma(S, x)
        direct = rank(top + low)
        G = graph(tuple(1 << j for j in range(c)), A, Q, k)
        assert all(a < (1 << m) for a in G)
        stack = tuple(
            sum(apply(y, M[j]) << (m + z * i) for i, M in enumerate(T)) for j in range(k)
        )
        augmented = rank(tuple(a ^ b for a, b in zip(G, stack)) + low)
        assert direct == d0 + augmented - p * z
        E = gamma(Q, Y)
        assert rank(E) == p * z - d0 + rank(gamma(R, P))
        ker = deps(stack)
        restricted = rank(low + tuple(apply(G, w) for w in ker)) - rank(low)
        assert direct == rank(gamma(R, P)) + rank(low) + restricted
        stats["tests"] += 1
        stats["s<d"] += direct < d0
        stats["s<d+p(t-c)"] += direct < d0 + p * (rank(x) - z)
        stats["dependent kernel list"] += rank(x) != l
        # With p times the substitution, both cost cancellations are integral.
        t = c - z + l
        g = t
        off = direct - d0
        cost = (p * z + off) * (p * (c + v + l) - off)
        assert cost - p**2 * (z**2 + l**2 + z * v + (c - z) * l) == (
            p**2 * t * (c - t) + off * (p * (t + v) - off)
        )
        assert cost + p**2 * ((c - z) * g - z**2 - z * v) == (
            p**2 * c * g + off * (p * (g + v) - off)
        )
    return stats


def multiplicities():
    # Compare all presentations at a tiny dimension with direct plane enumeration.
    seen = Counter()
    c, v = 3, 2
    for z in range(c + 1):
        for l in range(v + 1):
            gl = lambda d: prod(2**d - 2**j for j in range(d))
            expected = gl(l) * gl(z) * 2 ** (z * v + (c - z) * l)
            tally = Counter()
            for y in matrices(c, z):
                if rank(y) != z:
                    continue
                P = deps(y)
                for x in matrices(l, v):
                    if rank(x) != l:
                        continue
                    for f in matrices(c, v):
                        U = tuple((a << v) ^ apply(f, a) for a in P) + x
                        key = tuple(sorted(apply(U, i) for i in range(1 << len(U))))
                        tally[key] += 1
            assert set(tally.values()) == {expected}
            seen.update(tally.keys())
    assert set(seen.values()) == {1} and len(seen) == len(spaces(c + v))
    return len(seen)


def matrices(n, m):
    for x in range(1 << (m * n)):
        yield tuple((x >> (m * i)) & ((1 << m) - 1) for i in range(n))


if __name__ == "__main__":
    checks = Counter()
    for _ in range(120):
        checks.update(
            counts(
                rng.randrange(3, 6),
                rng.randrange(2, 6),
                rng.randrange(2, 6),
                rng.randrange(2, 9),
                rng.randrange(1, 9),
                24,
            )
        )
    print(dict(checks), "distinct planes", multiplicities())
    assert min(checks.values()) > 0
