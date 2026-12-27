"""Binary checks of the codimension charging argument in joint-quiver.tex."""

from random import Random
from functools import cache, reduce
from operator import xor
from collections import Counter
from middle_module import rank, basis

rng = Random(8520625)


def ker(C):
    piv = {}
    for j, x in enumerate(C):
        v = 1 << j
        while x:
            i = x.bit_length() - 1
            if i not in piv:
                piv[i] = x, v
                break
            y, z = piv[i]
            x ^= y
            v ^= z
        if x == 0:
            yield v


def tv(C, d):
    return tuple(sum(((x >> i) & 1) << j for j, x in enumerate(C)) for i in range(d))


def ev(C, x):
    v = 0
    while x:
        b = x & -x
        v ^= C[b.bit_length() - 1]
        x ^= b
    return v


def sumspace(C):
    V = [0]
    for c in C:
        V.extend(v ^ c for v in V.copy())
    return V


def test(d, poly, N, num):
    field = 1 << d

    @cache
    def mul(x, y):
        r = 0
        while x:
            if x & 1:
                r ^= y
            x >>= 1
            y <<= 1
            if y & field:
                y ^= poly
        return r

    def power(x, n):
        p = 1
        while n:
            if n & 1:
                p = mul(x, p)
            x = mul(x, x)
            n >>= 1
        return p

    # Every reducible polynomial of degree d has a factor of degree <= d/2.
    # Such a factor makes multiplication by t^(2^i)-t singular for its i.
    assert power(2, field) == 2
    for i in range(1, d//2 + 1):
        diff = power(2, 1 << i) ^ 2
        assert rank(mul(x, diff) for x in basis(d)) == d

    def scale(v, x):
        return sum(mul((v >> (d * i)) & (field - 1), x) << (d * i) for i in range(N))

    def phi(y, v):
        return reduce(
            xor,
            (
                mul((y >> (d * i)) & (field - 1), (v >> (d * i)) & (field - 1))
                for i in range(N)
            ),
            0,
        )

    def close(H):
        return tuple(scale(v, x) for v in H for x in basis(d))

    def parameters(H, G):
        GN = [x << (i * d) for i in range(N) for x in G]
        E = tuple(sum(phi(y, v) << (i * d) for i, v in enumerate(H)) for y in GN)
        return tuple(ev(GN, w) for w in ker(E))

    counts = Counter()
    for j in range(num):
        if d == 22:
            # A genuine failure of uniform evaluation off a marked span.
            # Multiplication by the prefix (1,t,...,t^9) kills all admissible extensions.
            def trace(x):
                r = 0
                for i in range(d):
                    r ^= x
                    x = mul(x, x)
                assert r in (0, 1)
                return r

            G = tuple(
                ker(
                    tuple(
                        sum(trace(mul(x, 1 << j)) << i for i, j in enumerate((0, 10, 20)))
                        for x in basis(d)
                    )
                )
            )
            assert len(G) == d - 3
            H = [(2 << (i * d)) ^ (1 << ((i + 1) * d)) for i in range(N - 1)]
            # X=B^10 for B=span(1,t,t^2). Its quotient is the span of the first 12 powers.
            V = [1 << (i * d) for i in range(N)] + [2 << ((N - 1) * d), 4 << ((N - 1) * d)]
            M = 9
        else:
            G = tuple(ker(tuple(rng.randrange(1 << (1 + j % 2)) for _ in range(d))))
            H = []
            for _ in range(rng.randrange(N)):
                u = rng.randrange(1 << (N * d))
                if rank(close(H) + (u,)) > len(H) * d:
                    H.append(u)
            M = rng.randrange(d)
            V = []
            for _ in range(rng.randrange(1, d - M + 1)):
                u = rng.randrange(1 << (N * d))
                if rank(close(H) + tuple(V) + (u,)) > len(H) * d + len(V):
                    V.append(u)
        B = parameters(H, G)
        K = d * (N - len(H)) - len(B)
        assert 0 <= K <= (d - len(G)) * N
        counts["instances"] += 1
        if d == 22:
            assert not B and len(V) == 12
        groups = {}
        for v in sumspace(V)[1:]:
            c = d - rank(tuple(phi(y, v) for y in B))
            groups.setdefault(c, []).append(v)
        charge = sum(len(Vs) << c for c, Vs in groups.items())
        if charge > (1 << (d - M + 3)):
            counts["fail_union"] += 1
            assert any(
                c > 0 and (len(Vs) << (2 * c)) >= (1 << (d - M)) for c, Vs in groups.items()
            )
        for c, Vs in groups.items():
            if c == 0:
                continue
            Hp = H.copy()
            for v in Vs:
                if rank(close(Hp) + (v,)) > d * len(Hp):
                    Hp.append(v)
                if len(Hp) == N:
                    break
            s = len(Hp) - len(H)
            Bp = parameters(Hp, G)
            Kp = d * (N - len(Hp)) - len(Bp)
            assert K - Kp >= s * c
            counts["drops"] += 1
            if (len(Vs) << (2 * c)) >= (1 << (d - M)):
                gain = len(V) - rank(close(Hp) + tuple(V)) + len(Hp) * d
                assert gain >= d - M - 2 * c and s * (d - M - gain) <= 2 * (K - Kp)
                counts["charges"] += 1
        if d == 22:
            assert groups.keys() == {22} and counts["charges"] == 1
    print("d", d, "N", N, dict(counts), flush=True)


test(3, 11, 5, 300)
test(4, 19, 5, 300)
test(5, 37, 4, 300)
test(7, 131, 4, 300)
test(8, 283, 4, 300)
test(22, (1 << 22) + 3, 10, 1)
