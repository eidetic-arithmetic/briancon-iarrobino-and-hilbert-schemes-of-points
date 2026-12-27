"""Binary rank verification of successive centralizer dimensions in many-pairs.tex."""

from random import Random
from functools import cache
from middle_module import spaces


def test(t, polynomial, d, basis):
    a = t + 1
    q = 1 << t
    dim = a * (1 + t + d)

    @cache
    def mul(x, y):
        z = 0
        while x:
            if x & 1:
                z ^= y
            x >>= 1
            y <<= 1
            if y >= q:
                y ^= polynomial
        return z

    @cache
    def tr(x):
        y = 0
        for i in range(t):
            y ^= x
            x = mul(x, x)
        assert y in (0, 1)
        return y

    L = [0]
    for y in basis:
        L.extend([x ^ y for x in L])
    # Coordinates on W/Lperp via trace pairing against chosen basis.
    reps = [
        next(
            x
            for x in range(q)
            if [tr(mul(x, y)) for y in basis] == [int(i == j) for i in range(d)]
        )
        for j in range(d)
    ]
    coords = {v: j for j, v in enumerate(L)}

    def act(A, vec):
        out = []
        for row in A:
            x = 0
            for b, y in zip(row, vec):
                x ^= mul(b, y)
            out.append(x)
        return out

    def T(vec):
        w = 0
        for i in range(t):
            w ^= mul(1 << i, vec[i + 1])
        return [w] + [0] * (a - 1)

    def matrix(A):
        Z = [0] * a
        cols = []
        for block, size in enumerate((d, t, 1)):
            for j in range(a):
                for bit in range(size):
                    x = Z.copy()
                    x[j] = reps[bit] if block == 0 else 1 << bit
                    ax = act(A, x)
                    atx = act(A, T(x))
                    if block == 0:
                        y, z, w = [tr(v) for v in ax], Z, Z
                    if block == 1:
                        y, z, w = [0, tr(atx[0])] + [0] * (a - 2), ax, Z
                    if block == 2:
                        y, z, w = Z, [0, 0, atx[0]] + [0] * (a - 3), [coords[v] for v in ax]
                    cols.append(
                        sum(v << i for i, v in enumerate(y))
                        + sum(v << (a + t * i) for i, v in enumerate(z))
                        + sum(v << (a * (1 + t) + d * i) for i, v in enumerate(w))
                    )
        return cols

    # Solve U G=G V for random G. The d+1 explicit solutions supply the opposite bound.
    span = {}
    rng = Random(98765)
    target = 2 * dim**2 - d - 1
    for step in range(12):
        A = [[rng.choice(L) for j in range(a)] for i in range(a)]
        C = matrix(A)
        rows = [sum((v >> i & 1) << j for j, v in enumerate(C)) for i in range(dim)]
        for i, R in enumerate(rows):
            for j, v in enumerate(C):
                eq = (v << (i * dim)) ^ (R << (dim * (dim + j)))
                while eq:
                    p = eq.bit_length()
                    if p not in span:
                        span[p] = eq
                        break
                    eq ^= span[p]
        if len(span) >= target:
            break
    assert target == len(span), (t, d, basis, target, len(span))
    return step + 1


for t, poly in [(2, 7), (3, 11), (5, 37)]:
    for d in range(2, t + 1):
        cases = [B for B in spaces(t) if len(B) == d]
        if t == 5:
            cases = cases[:2]
        steps = [test(t, poly, d, B) for B in cases]
        print(t, d, len(cases), max(steps), flush=True)
