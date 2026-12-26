"""Checks of rank-updates.tex. Run with leancap-run python3 -B.

Matrices are rows. Supports and orthogonal spaces are computed from vectors
over prime fields. No use of the finder or floating arithmetic.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random

from span_loss import planes, row_space


def vectors(q, n):
    return product(range(q), repeat=n)


def dot(x, y):
    return sum(i*j for i, j in zip(x, y, strict=True))


def transpose(a):
    return tuple(zip(*a, strict=True))


def mv(q, a, x):
    return tuple(dot(row, x) % q for row in a)


def mul(q, a, b):
    return tuple(mv(q, transpose(b), row) for row in a)


def add(q, *matrices):
    return tuple(tuple(sum(v) % q for v in zip(*rows, strict=True))
                 for rows in zip(*matrices, strict=True))


def elementary(m, n):
    for a, b in product(range(m), range(n)):
        yield tuple(tuple(int((i, j) == (a, b)) for j in range(n)) for i in range(m))


def unit(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def rank(q, a):
    return len(row_space(a, q, len(a[0]))) if a else 0


@lru_cache(maxsize=2048)
def perp(q, n, a):
    return row_space((v for v in vectors(q, n) if not any(mv(q, a, v))), q, n)


def joint(q, ts, b):
    return tuple(mv(q, t, v) for t in ts for v in b)


def profile(q, ts):
    width = len(ts[0][0])
    return [min(rank(q, joint(q, ts, b)) for b in planes(q, width, s))
            for s in range(width+1)]


@lru_cache(maxsize=2048)
def cost(q, ts, b, P):
    coeff = perp(q, len(ts), P)
    data = []
    for v in b:
        cols = tuple(mv(q, t, v) for t in ts)
        data.extend(mv(q, transpose(cols), c) for c in coeff)
    return rank(q, data)


def observed(q, ts, b, x):
    return row_space((tuple(dot(x, mv(q, t, v)) % q for t in ts) for v in b), q, len(ts))


def phi(q, ts, dual, f):
    return add(q, *(mul(q, transpose(s), mul(q, f, t)) for s, t in zip(dual, ts, strict=True)))


def updates(q, ts, dual, samples):
    """Enumerate every rank-one change on each supplied parameter."""
    p, a, c = len(ts), len(ts[0]), len(dual[0])
    n, m = len(ts[0][0]), len(dual[0][0])
    prof = profile(q, ts), profile(q, dual)
    statistics = Counter()
    for f in samples:
        old = phi(q, ts, dual, f)
        b, d = perp(q, n, old), perp(q, m, transpose(old))
        j = n - len(b)
        assert j == m-len(d) == rank(q, old)
        for x, y in product(vectors(q, a), vectors(q, c)):
            g = add(q, f, tuple(tuple(i*u for u in x) for i in y))
            new = phi(q, ts, dual, g)
            b1, d1 = perp(q, n, new), perp(q, m, transpose(new))
            delta = rank(q, new)-j
            P, Q = observed(q, ts, b, x), observed(q, dual, d, y)
            P1, Q1 = observed(q, ts, b1, x), observed(q, dual, d1, y)
            assert len(P)-len(P1) == len(Q)-len(Q1) == delta
            assert len(P1)+len(Q1) <= p-delta
            assert all(dot(u, v) % q == 0 for u in P for v in Q1)
            assert all(dot(u, v) % q == 0 for u in P1 for v in Q)
            s = min(len(b1), len(d1))
            e = cost(q, ts, b1, P1) + cost(q, dual, d1, Q1)
            deficit = p*s - prof[0][s] - prof[1][s]
            assert e >= max(delta, len(P)+len(Q)-p)*s - deficit
            statistics[delta] += 1
    return statistics


def check_updates():
    rng = Random(20261226)
    counts = Counter()
    for q in (2, 3):
        for p, n, m in product(range(1, 6), (2, 3), (2, 3)):
            def matrix(n):
                return tuple(tuple(rng.randrange(q) for _ in range(n)) for _ in range(2))
            ts = tuple(matrix(n) for _ in range(p))
            dual = tuple(matrix(m) for _ in range(p))
            params = [((0, 0), (0, 0)), *(matrix(2) for _ in range(7))]
            counts.update(updates(q, ts, dual, params))
    assert all(counts[d] for d in (-2, -1, 0, 1, 2))
    print("Updates by rank change", dict(sorted(counts.items())))


def check_orthogonal():
    ts = (unit(2), ((1, 0), (0, 0)), ((0, 0), (1, 0)))
    dual = (((1, 0), (0, 0), (0, 0), (0, 0)),
            ((1, 0), (0, 1), (0, 0), (0, 0)),
            ((0, 0), (0, 0), (1, 0), (0, 1)))
    f = ((0, 0), (0, 0), (0, 1), (0, 0))
    change = ((0, 1), (0, 0), (0, 0), (0, 1))
    for q in (2, 3, 5):
        assert profile(q, ts) == [0, 1, 2]
        assert profile(q, dual) == [0, 2, 4]
        assert all(phi(q, ts, dual, a)[1][1] == 0 for a in elementary(4, 2))
        assert phi(q, ts, dual, f) == ((1, 0), (0, 0))
        assert rank(q, change) == 1
        assert phi(q, ts, dual, add(q, f, change)) == ((1, 1), (1, 0))
    print("Orthogonal off-diagonal changes at q = 2, 3, 5")


def check_critical():
    # A is multiplication by a root of t^3-t-1, irreducible at 2 and 3.
    for q, m in product((2, 3), (1, 2, 3)):
        assert all((t**3-t-1) % q for t in range(q))
        n = 3*m
        a = tuple(tuple(int(i == j+1 and i % 3 != 0
                            or j % 3 == 2 and j-i in (1, 2))
                        for j in range(n)) for i in range(n))
        ident = unit(n)
        a2 = mul(q, a, a)
        zero = ((0,)*n,)*n
        ts = (ident+zero, zero+ident, a+a2)
        neg = lambda mat: tuple(tuple(-x % q for x in v) for v in mat)
        dual = tuple(map(transpose, (neg(a), neg(a2), ident)))
        outputs = [sum(phi(q, ts, dual, f), ()) for f in elementary(n, 2*n)]
        assert n*n-rank(q, outputs) == 3*m*m
        for tpl in (ts, dual):
            for w in vectors(q, 3):
                if any(w):
                    assert rank(q, [mv(q, transpose(cols), w)
                                    for cols in zip(*tpl, strict=True)]) == n
        if m == 1:
            left, right = profile(q, ts), profile(q, dual)
            for s in (1, 2):
                assert left[s] > 2*s and right[s] > s
            assert left[3]+right[3] == 9
        print(f"Critical family at q = {q} with {m} copies has codimension {3*m*m}.")


def check_penalty():
    # Work in doubled units, including half-integer D and the breakpoint.
    checked = 0
    for p in range(1, 9):
        C = 3*p*p + 12
        C1 = 2*p*(2*p+4)+(2*p+1)*C+p+1
        for d2 in [0, 1, 2, 7, 24, 151, 1000, 10001]:
            for u in set([p, d2*2+2*p, *range(max(p, d2-p), d2+2*p+1)]):
                limit = (p+2)*d2+2*C1-u
                k = max(1, limit//2+1)
                assert 2*k+u > (p+2)*d2+2*C1
                def penalty(v):
                    return (2*k-4*C)*v-d2*min(v, d2+p)
                for delta in range(-p, p+1):
                    if delta > 0:
                        v = u-delta
                        bound = 2*delta*(k+v)-d2-v
                    else:
                        bound = 2*k+u-d2-2*p
                    assert 2*C+penalty(u)-penalty(u-delta) < bound
                    checked += 1
    print(f"Checked {checked:,} doubled penalty differences.")


if __name__ == "__main__":
    check_orthogonal()
    check_critical()
    check_penalty()
    check_updates()
