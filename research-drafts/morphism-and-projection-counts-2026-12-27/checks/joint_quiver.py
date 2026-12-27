"""Binary finite checks of the rank cancellation and marked hull inequalities.
Runs from this directory under leancap-run python3 -B joint_quiver.py.
"""

from middle_module import rank, spaces, basis
from functools import cache, reduce
from operator import xor
from random import Random
from collections import Counter

rng = Random(783249)


def ev(C, x):
    v = 0
    while x:
        b = x & -x
        v ^= C[b.bit_length() - 1]
        x ^= b
    return v


def tr(C, d):
    return tuple(sum(((x >> i) & 1) << j for j, x in enumerate(C)) for i in range(d))


def canon(vs):
    piv = {}
    for v in vs:
        for i in sorted(piv, reverse=True):
            if (v >> i) & 1:
                v ^= piv[i]
        if v:
            j = v.bit_length() - 1
            for i, x in piv.items():
                if (x >> j) & 1:
                    piv[i] ^= v
            piv[j] = v
    return tuple(piv[i] for i in sorted(piv))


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


def independent(n):
    return (
        rng.choice(spaces(n))
        if n <= 5
        else canon(rng.randrange(1 << n) for _ in range(rng.randrange(n + 1)))
    )


def add(V, W):
    return tuple(x ^ y for x, y in zip(V, W))


def rnd(n, m):
    return tuple(rng.randrange(1 << m) for i in range(n))


def test_rank(cases):
    """Test raw quiver rank against shifted map after cancellation."""
    for case in range(cases):
        p = rng.randrange(2, 6)
        n, m, b, c = (rng.randrange(1, 9) for i in range(4))
        R = [rnd(n, m) for i in range(p)]
        S = [rnd(b, c) for i in range(p)]
        Z = [rnd(n, c) for i in range(p)]
        K = tuple(ker(sum(R, ())))
        D = independent(b)
        W = independent(n)
        Wt = tr(W, n)
        C = tuple(ker(Wt))
        f = rnd(n, b)
        assert len(C) == n - len(W)
        SD = tuple(ev(A, x) for A in S for x in D)
        joint = list(SD)
        for i in range(p):
            for x in C:
                joint.append((ev(R[i], x) << c) ^ ev(S[i], ev(f, x)) ^ ev(Z[i], x))
        outer = rank(joint)
        ann = tuple(ker(tr(SD, c)))
        images = []
        for v in K:
            z = 0
            w = 0
            for i in range(p):
                x = v >> (i * n) & ((1 << n) - 1)
                z ^= ev(S[i], ev(f, x)) ^ ev(Z[i], x)
                w |= ev(Wt, x) << (i * len(W))
            images.append((w << len(ann)) ^ ev(tr(ann, c), z))
        assert outer == rank(SD) + p * len(C) - len(K) + rank(images)
    print("Rank cancellation", cases, flush=True)


def test_hull(d, l, z, n, hid, p, cyclic, case_count):
    field = 1 << d
    modulus = {2: 7, 3: 11, 4: 19, 5: 37}[d]
    N = n + l * z

    @cache
    def mul(x, y):
        out = 0
        while x:
            if x & 1:
                out ^= y
            x >>= 1
            y <<= 1
            if y >= field:
                y ^= modulus
        return out

    def scale(x, y):
        return sum(mul(x, (y >> (d * i)) & (field - 1)) << (d * i) for i in range(N))

    @cache
    def close(vs):
        return canon(scale(u, v) for u in basis(d) for v in vs)

    @cache
    def dimH(H):
        return len(H) // d

    @cache
    def U(H):
        return canon(
            v
            for v in basis_span
            if all(
                rank(H + (sum(((v >> a) & 1) << (d * (n + a * l + i)) for a in range(z)),))
                == len(H)
                for i in range(l)
            )
        )

    basis_span = tuple(range(1 << z))
    stats = Counter()
    for case in range(case_count):
        # First l identity rows, one row with entry theta, optional duplicates.
        scal = [tuple(int(i == j) for j in range(l)) for i in range(l)]
        scal.append((2,) + tuple(rng.randrange(4) for j in range(l - 1)))
        while len(scal) < p:
            scal.append(rng.choice(scal))
        scalar = [tuple(mul(s, x) for x in basis(d)) for row in scal for s in row]
        if cyclic:
            final = rng.randrange(field)
            actual = [
                M[:-1] + (M[-1] ^ (final ^ (modulus ^ field)),) if s & 2 else M
                for M, s in zip(scalar, sum(scal, ()))
            ]
        else:
            err = rng.randrange(1, field)
            actual = [tuple(x ^ rng.choice((0, err)) for x in M) for M in scalar]
        diffs = [add(M, L) for M, L in zip(actual, scalar)]
        Delta = canon(sum(diffs, ()))
        e = len(Delta)
        h = rank(sum((tr(M, d) for M in diffs), ()))
        assert e <= 1
        # Arbitrarily coupled ordinary columns, including errors invisible in the scalar model.
        C = []
        aliases = [v for v in range(1 << (p * l)) if not ev(sum(scal, ()), v)]
        if cyclic:
            assert all(
                not any(
                    reduce(xor, [actual[i][j] for i in range(p * l) if (v >> i) & 1], 0)
                    for j in range(d)
                )
                for v in aliases
            )
        for a in range(n):
            C.append(tuple(int(a == i) for i in range(n)) + (0,) * hid)
        for a in range(1 + rng.randrange(3)):
            C.append(
                tuple(rng.randrange(1 << (p * l)) for i in range(n))
                + tuple(rng.choice(aliases) for i in range(hid))
            )
        for a in range(hid):
            C.append(
                (0,) * n + tuple(rng.choice(aliases) if i == a else 0 for i in range(hid))
            )

        # Input columns as functions of visible and hidden parameters.
        def mixed(u):
            return tuple(
                reduce(xor, (actual[i][j] for i in range(p * l) if (u >> i) & 1), 0)
                for j in range(d)
            )

        maps = [
            sum((mixed(u) for u in row[:n]), ())
            + (0,) * (d * l * z)
            + sum((mixed(u) for u in row[n:]), ())
            for row in C
        ]
        rho = [
            sum(ev(sum(scal, ()), u) << (d * i) for i, u in enumerate(row[:n])) for row in C
        ]
        P = tuple(rho)
        for a in range(z):
            for i in range(p):
                maps.append(
                    (0,) * (d * (n + l * a))
                    + sum(actual[l * i : l * i + l], ())
                    + (0,) * (d * (l * (z - a - 1) + hid))
                )
                rho.append(sum(s << (d * (n + l * a + j)) for j, s in enumerate(scal[i])))
        rho = tuple(rho)
        X = canon(rho)
        dimX = len(X)
        FX = close(X)
        Kr = tuple(ker(rho))
        Z = rnd(len(C), d) + (0,) * (p * z)
        # In the cyclic version model an honest shift on X rather than on hidden coordinates.
        if cyclic:
            shift = rnd(d * n, d)
            Z = tuple(ev(shift, x) for x in P) + (0,) * (p * z)
        bound = 1 if cyclic else e + 1

        @cache
        def inside(H):
            return canon(
                ev(X, v) for v in range(1 << len(X)) if rank(H + (ev(X, v),)) == len(H)
            )

        @cache
        def M0(R):
            A = [M[d * N :] for M in maps[: len(C)]]
            B = list(ker(P))
            rows = []
            for x in B:
                mat = tuple(ev(tuple(M[j] for M in A), x) for j in range(hid * d))
                for w in ker(tr(R, d)):
                    rows.append(ev(tr(mat, d), w))
            return 1 << (hid * d - rank(rows))

        @cache
        def Lplus(M):
            if cyclic:
                w = modulus ^ field ^ final
                w = w or 1
                return tuple(mul(w, x) for x in basis(M))
            for L in spaces(d):
                if len(L) != M or rank(L + Delta) != M:
                    continue
                inner = [x for x in range(field) if rank(L + (x, mul(x, 2))) == M]
                if rank(inner) >= M - bound:
                    return L
            assert False

        @cache
        def enlarge(W, r0, j0):
            t0 = dimH(close(W))
            H = close(W)
            while True:
                A = inside(H)
                u = len(A) - len(W)
                M = u + r0
                assert 0 <= u <= j0
                b = len(U(H))
                assert b <= l * (M + (0 if cyclic else e))
                if H == FX or l * M - b >= l * bound:
                    break
                v = next(x for x in X if rank(H + (x,)) > len(H))
                H1 = close(H + (v,))
                assert len(U(H1)) - b < l * (len(inside(H1)) - len(A))
                H = H1
            assert dimH(H) - t0 <= l * (bound + (0 if cyclic else e))
            return t0, H, M

        def phi(y, v):
            return reduce(
                xor,
                (
                    mul((y >> (i * d)) & (field - 1), (v >> (i * d)) & (field - 1))
                    for i in range(N)
                ),
                0,
            )

        totals = Counter()
        aff = Counter()
        ctr = Counter()
        for y in range(1 << (d * (N + hid))):
            if (
                rank(tuple((y >> (d * (n + a * l))) & ((1 << (d * l)) - 1) for a in range(z)))
                != z
            ):
                continue
            stats["parameters"] += 1
            raw = tuple(ev(M, y) for M in maps)
            base = rank(raw)
            shifted = add(raw, Z)
            if base < d:
                for j in range(base, d):
                    totals[j] += 1
                for M in range(bound, d):
                    L = Lplus(M)
                    V = tuple(phi(y, x) for x in X)
                    A = tuple(
                        ev(X, v)
                        for v in ker(
                            tuple(
                                sum(
                                    (((w & x).bit_count()) & 1) << i
                                    for i, w in enumerate(ker(tr(L, d)))
                                )
                                for x in V
                            )
                        )
                    )
                    H = close(canon(A))
                    for j in range(base, d):
                        ctr[j, M, H] += 1
            jmin = rank(shifted)
            if jmin >= d:
                continue
            R = canon(ev(shifted, x) for x in Kr)
            if cyclic:
                assert R == ()
            W0 = canon(ev(rho, x) for x in ker(shifted))
            for j in range(jmin, d):
                stats["shifted"] += 1
                j0 = min(j - len(R), dimX)
                r = dimX - j0
                W = W0[:r]
                assert len(W) == r
                t0, H, M = enlarge(W, len(R), j0)
                aff[j, R, t0, H, M] += 1
        for (j, R, t0, H, M), count in aff.items():
            t = dimH(H)
            upper = 4 * M0(R) * (1 << (d * (N - t0) + (M + (1 if cyclic else e)) * t0))
            assert count <= upper
            stats["labels"] += 1
            stats["enlarged"] += int(t0 < t)
            stats["nonzero R"] += bool(R)
            if H != FX:
                stats["proper H"] += 1
                lower = M0(R) * (1 << (d * (N - t) + (M - bound) * t))
                assert (ctr[j, M, H] << (d - M + 2)) >= lower, (j, M, H, ctr[j, M, H], lower)
            else:
                stats["full H"] += 1
                penalty = (l * l * (1 if cyclic else 2 * e + 1)) * t + h * N + e * 2 * n + 2
                lower = M0(R) * (1 << (d * (N - t) + M * t))
                assert (totals[j] << penalty) >= lower
        if aff:
            stats["instances"] += 1
    print(
        "Hull", d, l, z, n, hid, p, "cyclic" if cyclic else "errors", dict(stats), flush=True
    )


if __name__ == "__main__":
    test_rank(6000)
    for flag in (True, False):
        for config in [
            (2, 1, 1, 2, 1, 3, 10),
            (3, 1, 1, 2, 1, 3, 5),
            (3, 1, 2, 1, 0, 3, 8),
            (3, 2, 1, 1, 1, 4, 6),
            (4, 1, 1, 1, 1, 3, 6),
            (4, 2, 1, 1, 0, 4, 6),
            (5, 1, 1, 1, 0, 3, 6),
        ]:
            test_hull(*config[:-1], flag, config[-1])
