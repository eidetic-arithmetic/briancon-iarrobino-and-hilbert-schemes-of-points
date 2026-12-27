"""Exhaustive checks of both recursions in small binary border systems.

Run leancap-run python3 -B border_counts.py in this directory.
Matrices are tuples of columns, vectors are integers.
"""

from collections import Counter
from functools import cache
from itertools import product
from random import Random

from border_planes import matrices
from hom_quotients import apply
from middle_module import rank, spaces, values
from two_pivots import add, deps, transpose

rng = Random(20261227)
stats = Counter()


def dot(x, y):
    return (x & y).bit_count() & 1


@cache
def perp(S, d):
    return deps(transpose(S, d))


@cache
def vectors(B):
    return frozenset(values(B))


def sub(U, V):
    return vectors(U) <= vectors(V)


def tuple_product(A, B):
    return tuple(sum(dot(u, v) << j for j, u in enumerate(A)) for v in B)


def replay(i, n):
    p = m = k = 3
    v = c = 2
    allx, ally = spaces(i), spaces(n)
    # A and B are the main block factors. L and D are independent
    # border coefficients of the high tensor and the low parameter.
    A = [tuple(rng.randrange(1 << p) for _ in range(m)) for _ in range(v)]
    B = [tuple(rng.randrange(1 << p) for _ in range(k)) for _ in range(c)]
    border = lambda: (
        tuple(rng.randrange(1 << i) << m for _ in range(k))
        + tuple(rng.randrange(1 << (m + i)) for _ in range(n))
    )
    D = border()
    L = [border() for _ in range(v * c)]

    @cache
    def payload(u, w, f):
        a = tuple(apply([x[j] for x in A], u) for j in range(m))
        b = tuple(apply([x[j] for x in B], w) for j in range(k))
        H = tuple_product(a, b)
        M = H + (0,) * n
        if f:
            M = add(M, D)
        for y in range(c):
            for x in range(v):
                if u >> x & 1 and w >> y & 1:
                    M = add(M, L[x + v * y])
        R = tuple(t & ((1 << m) - 1) for t in M[k:])
        S = tuple(t >> m for t in M[:k])
        xi = tuple(apply(S, t) for t in deps(H))
        theta = tuple(apply(transpose(R, m), t) for t in deps(transpose(H, m)))
        assert rank(M) >= rank(H) + rank(xi) + rank(theta)
        return a, b, M, xi, theta, rank(H)

    # Tables keyed by exact kernels of the upper and lifted factors, then
    # by exactness of the side spans. Each mark is represented by a basis.
    @cache
    def table(Xi, Th):
        out, frequencies = Counter(), Counter()
        P, Q = perp(Xi, i), perp(Th, n)
        x, y = len(P), len(Q)
        for u, w, f in product(range(1 << v), range(1 << c), range(2)):
            a, b, M, xi, th, h = payload(u, w, f)
            proj = tuple(
                (z & ((1 << m) - 1)) + sum(dot(z >> m, t) << (m + j) for j, t in enumerate(P))
                for z in M[:k] + tuple(apply(M[k:], t) for t in Q)
            )
            if sub(xi, Xi) and sub(th, Th) and rank(xi) == len(Xi) and rank(th) == len(Th):
                assert rank(M) == rank(proj) + len(Xi) + len(Th)
                stats["rank decompositions"] += 1
            for X in matrices(x, p):
                for Y in matrices(y, p):
                    error = add(proj, tuple_product(a + X, b + Y))
                    frequencies[error] += 1
                    if any(error):
                        continue
                    ka, kb = perp(a, p), perp(b, p)
                    kx, ky = perp(a + X, p), perp(b + Y, p)
                    out[ka, kb, kx, ky, xi, th] += 1
                    if len(ka) == len(kx) and len(kb) == len(ky):
                        assert sub(xi, Xi) and sub(th, Th)
                        if rank(xi) == len(Xi) and rank(th) == len(Th):
                            assert rank(M) == h + len(Xi) + len(Th)
                            stats["exact terminal ranks"] += 1
        assert max(frequencies.values()) == sum(out.values())
        stats["bilinear systems"] += 1
        return out

    @cache
    def visit(Xi, Th, P, Q):
        tally = sum(
            z
            for (_, _, kx, ky, _, _), z in table(Xi, Th).items()
            if sub(P, kx) and sub(Q, ky)
        )
        path = Counter()
        terminal = 0
        for (ka, kb, kx, ky, xi, th), z in table(Xi, Th).items():
            if not (sub(P, kx) and sub(Q, ky)):
                continue
            if len(ka) > len(P):
                u = min(vectors(ka) - vectors(P))
                path["left kernel", Xi, Th, P + (u,), Q, i] += z
            elif len(kb) > len(Q):
                u = min(vectors(kb) - vectors(Q))
                path["right kernel", Xi, Th, P, Q + (u,), n] += z
            elif rank(th) < len(Th):
                T = next(
                    t for t in ally if len(t) == len(Th) - 1 and sub(th, t) and sub(t, Th)
                )
                path["right side", Xi, T, P, Q, i] += z
            elif rank(xi) < len(Xi):
                U = next(
                    t for t in allx if len(t) == len(Xi) - 1 and sub(xi, t) and sub(t, Xi)
                )
                path["left side", U, Th, P, Q, n] += z
            else:
                terminal += z
        assert terminal + sum(path.values()) == tally
        for (tag, U, T, R, S, cost), z in path.items():
            assert z <= (1 << cost) * visit(U, T, R, S)
            stats[tag] += 1
        return tally

    for X, Y in product(allx, ally):
        visit(X, Y, (), ())


def presentations():
    for v, c, w in product(range(1, 4), repeat=3):
        data = Counter(tuple_product(U, V) for U in matrices(v, w) for V in matrices(c, w))
        for M, count in data.items():
            rho = w - rank(M)
            assert count <= 16 * (w + 1) ** 2 * 2 ** (w * w + max(v, c) * rho)
            stats["presentations"] += 1


if __name__ == "__main__":
    presentations()
    for i, n in [(1, 1), (1, 2), (2, 1), (2, 2)]:
        replay(i, n)
    print(dict(stats))
    assert all(
        stats[tag] for tag in ["left kernel", "right kernel", "left side", "right side"]
    )
