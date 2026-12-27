"""Independent checks for scalar-hull.tex and endpoint-lists.tex.

leancap-run python3 -B research/local-algebras/checks/scalar_hull.py
"""

from collections import Counter
from functools import lru_cache
import itertools as it
from random import Random

rng = Random(17)


def span(xs):
    s = {0}
    for x in xs:
        s |= {y ^ x for y in s}
    return s


def dimspace(xs):
    return len(span(xs)).bit_length() - 1


def lincomb(vs, a):
    y = 0
    for i, v in enumerate(vs):
        if a >> i & 1:
            y ^= v
    return y


def mul(a, b):
    v = 0
    while b:
        if b & 1:
            v ^= a
        a <<= 1
        if a & 8:
            a ^= 11
        b >>= 1
    return v


def mulvec(a, x):
    return mul(a, x & 7) | (mul(a, x >> 3) << 3)


def ev(f, x):
    return mul(f[0], x & 7) ^ mul(f[1], x >> 3)


def hull(xs):
    return frozenset(span(mulvec(a, x) for x in xs for a in (1, 2, 4)))


def subspaces(universe):
    prev = {frozenset({0})}
    while True:
        nxt = prev | {frozenset(span([*s, x])) for s in prev for x in universe}
        if len(nxt) == len(prev):
            return prev
        prev = nxt


def verify():
    cases = 0
    for k in range(1, 4):
        B = span([1 << i for i in range(k)])
        ambient = [v | (w << 3) for v in B for w in B]
        possible = subspaces(range(8))
        for trial in range(65):
            withmark = trial % 2
            U = [8] if withmark else []
            basis = [1 << (3 + i) for i in range(k)] if withmark else []
            for x in rng.sample(ambient, rng.randrange(len(ambient) + 1)):
                if x not in span(basis):
                    basis.append(x)
            X = span(basis)
            z = [0 if i < k and withmark else rng.randrange(8) for i in range(len(basis))]
            Z = {lincomb(basis, i): lincomb(z, i) for i in range(len(X))}
            cent = {
                f: {x: ev(f, x) for x in X}
                for f in it.product(range(8), repeat=2)
                if not withmark or f[1]
            }
            for r in range(1 + min(len(basis), 3)):
                groups = {}
                for f, vals in cent.items():
                    ker = [x for x in X if vals[x] == Z[x]]
                    if len(ker) != 2 ** (len(basis) - r):
                        continue
                    H = hull(ker)
                    groups[H] = groups.get(H, 0) + 1
                for H, count in groups.items():
                    t = (len(H).bit_length() - 1) // 3
                    A = X & H
                    u = (len(A).bit_length() - 1) - (len(basis) - r)
                    assert count <= 4 * 2 ** (3 * (2 - t) + u * t)
                    L = max(
                        (
                            s
                            for s in possible
                            if dimspace(mul(b, y) for b in B for y in s) <= u
                        ),
                        key=len,
                    )
                    LP = span(mul(b, y) for b in B for y in L)
                    while len(LP) < 1 << u:
                        LP = span([*LP, next(y for y in range(8) if y not in LP)])
                    centered = 0
                    for f, vals in cent.items():
                        k0 = {x for x in X if vals[x] in LP}
                        if k0 != A:
                            continue
                        assert hull(k0) == H and dimspace(vals.values()) <= r
                        centered += 1
                    assert 4 * (1 << (3 - u)) * centered >= 2 ** (3 * (2 - t)) * len(L) ** t
                    cases += 1
    print(cases, "F_8 kernel-hull groups checked")
    for _ in range(5000):
        p = rng.randrange(1, 8)
        c, v, b, w = [rng.randrange(1, 100) for _ in range(4)]
        a = c + w
        g = c + b + rng.randrange(100)
        n = rng.randrange(1, p * c + 1)
        h = rng.randrange(min(n, p * v) + 1)
        left = p * p * c * v - (n - h) * (p * (g + v + a - 2 * c) + (n - h))
        right = h * (p * (g + v - b) - h)
        assert left * h + right * (n - h) == p * p * h * c * v + (n - h) * h * (
            p * c - n - p * (w + b)
        )
    print("5000 exact endpoint identities checked")


def multiply4(a, b):
    x = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
    return x ^ 7 if x & 4 else x


def basis(vectors):
    pivots = {}
    for v in vectors:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return tuple(pivots.values())


@lru_cache(None)
def planes(n):
    # Enumerate every binary reduced basis with prescribed pivot positions.
    ans = []
    for d in range(n + 1):
        for piv in it.combinations(range(n), d):
            free = [
                (i, j) for i, x in enumerate(piv) for j in range(x + 1, n) if j not in piv
            ]
            for digits in it.product((0, 1), repeat=len(free)):
                rows = [1 << x for x in piv]
                for (i, j), a in zip(free, digits):
                    rows[i] ^= a << j
                ans.append(tuple(rows))
    return ans


def dot(x, y):
    return (x & y).bit_count() % 2


def annihilator(B, n):
    return basis(x for x in range(1 << n) if not any(dot(x, y) for y in B))


def adjoint(columns, v):
    return sum(dot(x, v) << i for i, x in enumerate(columns))


def verify_planes():
    # F4^l and a binary two-dimensional top, output of S of dimension three.
    # First enumerate planes of the whole top, forming joint images
    # in the quotient by the scalar relation. Independently sum over
    # annihilators W, all D, and extended transposed graph parameters.
    rng4 = Random(6291)
    checked = 0
    for B in (((1,), (2,), (3,)), ((1, 0), (0, 1), (2, 3)), ((1, 0), (0, 1), (1, 2))):
        l = len(B[0])
        p = len(B)
        m = 2 * l
        R = range(1 << m)
        a = 2
        b = 3

        def contract(row, x):
            value = 0
            for i, c in enumerate(row):
                value ^= multiply4(c, (x >> (2 * i)) & 3)
            return value

        # Convert a binary evaluation vector to the same functional
        # represented under the componentwise F4 trace pairing.
        convert = {
            sum(
                (multiply4((v >> (2 * (i // 2))) & 3, 1 << (i % 2)) >> 1) << i
                for i in range(m)
            ): v
            for v in R
        }
        assert len(convert) == len(R)
        rel = [
            sum(
                multiply4(c, t) << (i * m + 2 * j)
                for i, row in enumerate(B)
                for j, c in enumerate(row)
            )
            for t in (1, 2)
        ]
        for trial in range(4):
            S = [[rng4.randrange(1 << b) for _ in range(a)] for _ in B]
            Z = [[rng4.randrange(1 << b) if trial else 0 for _ in range(m)] for _ in B]

            def images(x):
                for i in range(p):
                    tag = lincomb(Z[i], x) ^ lincomb(S[i], x >> m)
                    yield ((x & ((1 << m) - 1)) << (i * m)) | (tag << (p * m))

            tbl = [tuple(images(x)) for x in range(1 << (m + a))]
            direct = Counter()
            for U in planes(m + a):
                out = rel + [v for x in U for v in tbl[x]]
                direct[len(U), len(basis(out)) - 2] += 1

            recovered = Counter()
            for D in planes(a):
                S_D = basis(lincomb(h, x) for x in D for h in S)
                Q = annihilator(S_D, b)
                V = annihilator(D, a)
                for cols in it.product(R, repeat=len(V)):
                    graph = {lincomb(V, w): lincomb(cols, w) for w in range(1 << len(V))}
                    extra = []
                    for y in Q:
                        v = 0
                        for i, row in enumerate(B):
                            v ^= contract(
                                row, graph[adjoint(S[i], y)] ^ convert[adjoint(Z[i], y)]
                            )
                        extra.append(v)
                    for W in planes(m):
                        terms = [contract(row, x) for x in W for row in B]
                        rank = len(S_D) + p * (m - len(W)) - 2 + len(basis(terms + extra))
                        # The common denominator below is 2^(a*m).
                        recovered[m - len(W) + len(D), rank] += 1 << (a * m - len(V) * len(W))
            assert recovered == Counter({k: v << (a * m) for k, v in direct.items()})
            checked += sum(direct.values())
    print(checked, "top planes checked over the binary field with F4 coefficients")


if __name__ == "__main__":
    verify()
    verify_planes()
