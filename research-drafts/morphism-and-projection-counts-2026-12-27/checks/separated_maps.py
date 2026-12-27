"""Binary replays for separated-maps.tex.
Run leancap-run python3 -B separated_maps.py here.
"""

from collections import Counter
from itertools import product
from random import Random

from middle_module import rank, spaces, values
from joint_quiver import canon, ev, ker, tr

rng = Random(893924)


def basis(n):
    return tuple(1 << i for i in range(n))


def compose(A, B):
    return tuple(ev(A, x) for x in B)


def bidiagonal(n, m, r, links):
    """Q is in normal form. Compare the product with full elimination."""
    Q = basis(r) + (0,) * (n - r)
    s = len(links)
    full = [
        (Q[i] << (m * j)) ^ ((links[j][i] << (m * (j + 1))) if j < s else 0)
        for j in range(s + 1)
        for i in range(n)
    ]
    X = basis(n)[r:]
    for i, L in enumerate(links):
        X = compose(L, X)
        if i + 1 < s:
            X = tuple(x & ((1 << r) - 1) for x in X)
    gain = rank(x >> r for x in X)
    assert rank(full) >= (s + 1) * r + gain
    mask = ((1 << r) - 1) * sum(1 << (m * j) for j in range(s)) | ((1 << m) - 1) << (m * s)
    kept = [x & mask for i, x in enumerate(full) if i < n or i % n < r]
    assert rank(kept) == (s + 1) * r + gain
    return gain


def test_word():
    # Alternating three by three space with the first two output coordinates
    # swapped. Every single matrix has rank at most two.
    A = ((1, 2, 0), (4, 0, 2), (0, 4, 1))
    assert max(rank(tuple(ev(row, x) for row in zip(*A))) for x in range(8)) == 2
    assert all(bidiagonal(3, 3, 2, [L]) == 0 for L in A)
    assert bidiagonal(3, 3, 2, A[1:]) == 1
    hist = Counter()
    for _ in range(2000):
        n, m = rng.randrange(1, 9), rng.randrange(1, 9)
        r = rng.randrange(min(m, n) + 1)
        links = [
            tuple(rng.randrange(1 << m) for _ in range(n)) for _ in range(rng.randrange(1, 7))
        ]
        hist[bidiagonal(n, m, r, links)] += 1
    print("Product gains", dict(hist))


def checks_witness():
    # Local slopes >=2 and >1 through dimension two. The last column
    # is kept separate in the record, even for nonzero witnesses.
    def expands(L, a):
        return all(
            rank(ev(M, x) for M in L for x in B) >= a * len(B) + (a == 1)
            for B in spaces(len(L[0]))
            if 0 < len(B) <= 2
        )

    def choose(n, m, a):
        while True:
            L = tuple(tuple(rng.randrange(1 << m) for _ in range(n)) for _ in range(3))
            if expands(L, a):
                return L

    tests = nonzero = 0
    for _ in range(500):
        S = choose(4, 5, 2)
        A = choose(5, 4, 1)
        cols = []
        for i in range(5):
            for j in range(4):
                z = 0
                for M, B in zip(S, A):
                    for k in range(4):
                        if B[i] >> k & 1:
                            z ^= M[j] << (5 * k)
                cols.append(z)
        null = tuple(ker(cols))
        assert rank(cols) + len(null) == 20
        for v in values(null):
            u = tuple(v >> (4 * i) & 15 for i in range(5))
            assert not v or rank(u) > 2
            assert not v or rank(u[:-1]) > 1
            for k in range(4):
                t = 0
                for M, B in zip(S, A):
                    t ^= ev(M, ev(u, tr(B, 4)[k]))
                assert t == 0
            tests += 1
            nonzero += bool(v)
    assert nonzero > 0
    print("Augmented test solutions", tests, "nonzero", nonzero)


def test_stable(n, polynomial):
    A = basis(n)[1:] + (polynomial ^ (1 << n),)
    S = (
        basis(2 * n),
        basis(3 * n)[n:],
        A + (0,) * n,
    )
    K = tuple(ker(sum(S, ())))
    assert len(K) == 3 * n

    def phi(F):
        out = []
        for y in K:
            v = 0
            for i, M in enumerate(S):
                v ^= ev(M, ev(F, y >> (2 * n * i) & ((1 << (2 * n)) - 1)))
            out.append(v)
        return tuple(out)

    if n <= 3:
        Tstar = tuple(
            tr(tuple(y >> (2 * n * i) & ((1 << (2 * n)) - 1) for y in K), 2 * n)
            for i in range(3)
        )
        for L in [S, Tstar]:
            for U in spaces(2 * n):
                d = rank(ev(M, x) for x in U for M in L)
                assert 2 * d >= 3 * len(U)
                assert (2 * d == 3 * len(U)) == (len(U) in {0, 2 * n})
    matrix = [
        sum(
            y << (3 * n * j)
            for j, y in enumerate(phi((0,) * i + (x,) + (0,) * (2 * n - 1 - i)))
        )
        for i in range(2 * n)
        for x in basis(2 * n)
    ]
    assert 4 * n**2 - rank(matrix) == n
    data = []
    for F in product(range(1 << n), repeat=n):
        comm = tuple(ev(A, x) ^ ev(F, y) for x, y in zip(F, A))
        if n <= 3 or rng.randrange(64) == 0:
            assert rank(phi(F + tuple(x << n for x in F))) == rank(comm)
        data.append((canon(F), comm))
    for d in range(1, n):
        L = n // d
        B = basis(n)[0 : L * d : L]
        sub = set(values(B))
        counts = Counter(D for D, comm in data if set(comm) <= sub)
        assert sum(counts.values()) == 1 << (n * d)
        supports = Counter()
        for D in spaces(n):
            r = len(D)
            if r == n or rank(D + B + compose(A, D)) != rank(D + B):
                continue
            supports[r] += 1
            t = d + r - rank(B + D)
            assert L * t <= r
            assert counts[canon(D)] <= 1 << (r + n * t)
        assert all(a <= 4 << (d * r) for r, a in supports.items())
        print("n, d, maps, permitted supports", n, d, sum(counts.values()), dict(supports))


if __name__ == "__main__":
    test_word()
    checks_witness()
    for deg, f in [(2, 7), (3, 11), (4, 19)]:
        test_stable(deg, f)
