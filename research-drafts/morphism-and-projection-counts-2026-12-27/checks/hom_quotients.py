"""Finite checks of Hom bounds, dual supports and shell/ball inversion.
Run leancap-run python3 -B hom_quotients.py in this directory.
"""

from collections import Counter
from functools import cache
from itertools import product
from random import Random

from middle_module import rank, spaces, values

rng = Random(920901)


def apply(M, x):
    z = 0
    while x:
        bit = x & -x
        z ^= M[bit.bit_length() - 1]
        x ^= bit
    return z


def sizes(A):
    return [(len(U), rank(apply(M, x) for x in U for M in A)) for U in spaces(len(A[0])) if U]


def strict(profile, a, r):
    return all(2 * c > a * u for u, c in profile if u <= r)


def hom(A, c, T, n):
    """Columns encode arrow values. Write all equations on both maps."""
    r, t = len(A[0]), len(T[0])
    equations = []
    for M, L in zip(A, T):
        for i, x in enumerate(M):
            for j in range(n):
                lhs = sum(((y >> j) & 1) << k for k, y in enumerate(L))
                equations.append((lhs << (i * t)) ^ (x << (r * t + j * c)))
    return r * t + c * n - rank(equations)


def trials_hom():
    tests = Counter()
    hit = Counter()
    slopes = (2, 3, 4, 5)

    def check(A, c, T, n, target=None):
        profile = sizes(A)
        target = sizes(T) if target is None else target
        r = len(A[0])
        actual = hom(A, c, T, n)
        for a in slopes:
            if not strict(target, a, (1 + a % 2) * r):
                continue
            mu = min([0] + [2 * y - a * x for x, y in profile])
            bound = (2 * c - a * r - mu) * n
            assert 2 * actual <= bound
            tests[a] += 1
            if 2 * actual == bound and actual:
                hit[a] += 1

    for p in (2, 3):
        T = tuple(tuple(1 << (2 * j + i) for i in range(2)) for j in range(p))
        tt = sizes(T)
        for data in product(range(4), repeat=2 * p):
            check(tuple(zip(*[iter(data)] * 2)), 2, T, 2 * p, tt)
        A = tuple((1 << i,) for i in range(p))
        check(A, p, T, 2 * p, tt)
        got = hom(A, p, T, 2 * p)
        assert got == 2
        if p == 2:
            # Strict slope 19/10 fails the extrapolation of the theorem.
            assert strict(tt, 3, 2)
            assert all(10 * z > 19 * u for u, z in tt)
            assert got * 10 > (10 * p - 19) * 2 * p
    for _ in range(1600):
        r, t = rng.randrange(1, 5), rng.randrange(1, 6)
        c, n = rng.randrange(1, 10), rng.randrange(3, 13)
        p = rng.randrange(2, 6)
        A, T = random_arrows(r, c, p), random_arrows(t, n, p)
        check(A, c, T, n)
    assert tests.keys() == set(slopes) and hit[3] > 0
    print("Hom checks by twice the slope", dict(tests), "positive equality", dict(hit))


def random_arrows(r, c, p):
    return tuple(tuple(rng.randrange(1 << c) for i in range(r)) for j in range(p))


def matrix(x, m, n):
    return tuple((x >> (j * m)) & ((1 << m) - 1) for j in range(n))


def dual_check():
    checked, nonzero = 0, 0
    for _ in range(600):
        p = rng.randrange(3, 6)
        w, t = rng.randrange(1, 4), rng.randrange(1, 4)
        c, v = rng.randrange(2, 7), rng.randrange(2, 7)
        A, B = random_arrows(t, c, p), random_arrows(w, v, p)
        # Some intentionally dependent tuples produce singular dual equations.
        if rng.randrange(3) == 0:
            B = tuple(reversed(A))
            v, w = c, t
        columns = []
        for i in range(t):
            for j in range(w):
                col = 0
                for L, M in zip(A, B):
                    for b in range(v):
                        if (M[j] >> b) & 1:
                            col ^= L[i] << (c * b)
                columns.append(col)
        dual = Counter()
        for x in range(1 << (t * w)):
            if not apply(columns, x):
                dual[rank(matrix(x, w, t))] += 1
        assert sum(dual.values()) == 1 << (w * t - rank(columns))
        pa, pb = sizes(A), sizes(B)
        H = max(c, v)
        for r in range(1, min(t, w) + 1):
            for a, b in product((2, 3, 4), repeat=2):
                if not strict(pa, a, (1 + a % 2) * r):
                    continue
                if not strict(pb, b, (1 + b % 2) * r):
                    continue
                if a + b >= 2 * p:
                    assert not dual[r]
                elif (p - 1) * r <= H:
                    four = 2 * (2 * p - a - b) * r * H + (p * p - 4) * r * r
                    assert dual[r] ** 4 <= (64 * (p * r + 1) ** 2) ** 4 << four
                else:
                    continue
                checked += 1
                nonzero += bool(dual[r])
    assert nonzero
    print("Dual tests", checked, "with nonzero rank layer", nonzero)


@cache
def gb(n, k):
    if k < 0 or k > n:
        return 0
    if k == 0:
        return 1
    return gb(n - 1, k - 1) + (gb(n - 1, k) << k)


def invert(moments, k, ball=False):
    if ball and k == 0:
        return moments[0]
    total = 0
    for j in range(k, len(moments)):
        t = j - k
        a = gb(j - ball, k - ball) << (t * (t - 1) // 2 + t * ball)
        total += (-1) ** t * a * moments[j]
    return total


def every_space():
    m, n = 3, 2
    full = set(range(1 << (m * n)))
    null = [n - rank(matrix(x, m, n)) for x in sorted(full)]
    cases = favorable = 0
    for E in spaces(m * n):
        D = [y for y in full if all((y & x).bit_count() % 2 == 0 for x in E)]
        assert len(D) << len(E) == len(full)
        raw = Counter(n - null[y] for y in D)
        todo = full.copy()
        while todo:
            z = min(todo)
            coset = [x ^ z for x in values(E)]
            todo.difference_update(coset)
            freq = Counter(null[x] for x in coset)
            M = []
            for j in range(n + 1):
                direct = sum(gb(null[x], j) for x in coset)
                spectral = sum(
                    (-1) ** ((y & z).bit_count()) * gb(null[y], j - n + null[y]) for y in D
                )
                assert direct << (m * j) == spectral << len(E)
                M.append(direct)
            for k in range(n + 1):
                assert invert(M, k) == freq[k]
                ball = sum(freq[t] for t in range(k, n + 1))
                assert invert(M, k, True) == ball
                if z == 0 and k:
                    assert freq[k] >= M[k] - gb(k + 1, 1) * (M + [0])[k + 1]
                    if (raw[k] << (m - k)) + raw[k + 1] == 0:
                        assert 4 * freq[k] > M[k]
                        favorable += 1
            cases += 1
    print("All binary 3 by 2 affine spaces", cases, "two-moment cases", favorable)


if __name__ == "__main__":
    trials_hom()
    dual_check()
    every_space()
