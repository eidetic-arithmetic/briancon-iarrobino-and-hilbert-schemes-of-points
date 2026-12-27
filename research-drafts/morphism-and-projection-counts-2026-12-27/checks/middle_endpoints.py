"""Finite checks for middle-module.tex.  All modules/submodules/top quotients over F2.
Subspaces are bit sets of the index set of vectors. No numerical rank proxies.
"""

import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations, pairwise

stats = Counter()


def part(n, mx=None):
    if not n:
        yield ()
        return
    for j in range(1, min(n, mx or n) + 1):
        for tail in part(n - j, j):
            yield (j,) + tail


def dim(U):
    assert U.bit_count() and U.bit_count() & (U.bit_count() - 1) == 0
    return U.bit_count().bit_length() - 1


def vectors(U):
    while U:
        z = U & -U
        yield z.bit_length() - 1
        U ^= z


def span(b):
    U = 1
    for x in b:
        assert not ((U >> x) & 1)
        U |= sum(1 << (x ^ y) for y in vectors(U))
    return U


@lru_cache(None)
def subspaces(n):
    out = []
    for j in range(n + 1):
        for piv in combinations(range(n), j):
            edges = [
                (k, r) for k, i in enumerate(piv) for r in range(i + 1, n) if r not in piv
            ]
            for bits in range(1 << len(edges)):
                b = [1 << i for i in piv]
                for l, (k, r) in enumerate(edges):
                    if (bits >> l) & 1:
                        b[k] |= 1 << r
                out.append(span(b))
    return tuple(out)


def process(lam):
    d = sum(lam)
    g = len(lam)
    col = []
    s = 0
    for x in lam:
        col.append((s, s + x - 1, x))
        s += x
    # t kills first vector of each Jordan chain
    keep = (1 << d) - 1 - sum(1 << x for x, y, z in col)
    t = [(u & keep) >> 1 for u in range(1 << d)]
    A = (1 << (1 << d)) - 1

    def img(U):
        O = 0
        for x in vectors(U):
            O |= 1 << t[x]
        return O

    tA = img(A)
    subs = [U for U in subspaces(d) if not img(U) & ~U]
    tops = [U for U in subs if not tA & ~U]

    def typ(U):
        ds = []
        for j in range(d + 1):
            ds.append(dim(U))
            U = img(U)
        return tuple(a - b for a, b in pairwise(ds))

    ty = {U: typ(U) for U in subs}
    a = ty[A]
    S = [span([1 << x for x, y, z in col if z >= j]) for j in range(1, d + 1)]
    T = [span([1 << y for x, y, z in col if z < j]) for j in range(1, d + 1)]

    def cods(W):
        return tuple(d - dim(W) - dim(B) + dim(B & W) for B in T)

    bc = {W: cods(W) for W in tops}
    # tags of K where longest h-sum embeds in A/K
    good = {}
    for K in subs:
        Q = A
        ds = []
        for j in range(d + 1):
            ds.append(dim(Q) - dim(Q & K))
            Q = img(Q)
        qcols = tuple(x - y for x, y in pairwise(ds))
        good[K] = max(
            h for h in range(g + 1) if all(y >= min(x, h) for x, y in zip(a, qcols))
        )
    byty = {}
    for K in subs:
        byty.setdefault(ty[K], []).append(K)
    for K in subs:
        h = good[K]
        # Check the actual longest summand by exhibiting a complementary invariant summand.
        req = tuple(min(h, x) for x in a)
        assert any(
            L & K == 1 and any(L & J == 1 for J in byty[tuple(x - y for x, y in zip(a, req))])
            for L in byty[req]
        )
        stats["direct sum checks"] += 1
    for B in subs:
        m = dim(B)
        n = d - m
        p = tuple(dim(U) - dim(U & B) for U in S)
        # top X = A/(B+tA)
        WX = next(W for W in tops if not B & ~W and dim(W) == dim(B) + dim(tA) - dim(B & tA))
        for W in tops:
            if lam == (1,) * d and d > 4 and W != WX and W != tA:
                continue
            b = bc[W]
            stats["A,B,W"] += 1
            for k, group in byty.items():
                # Check projected top codimension at the smallest feasible threshold.
                ks = [K for K in group if K & B == 1]
                if ks:
                    minh = min(d - dim(W) - dim(K) + dim(W & K) for K in ks)
                    expected = max((0,) + tuple(x - y for x, y in zip(b, k)))
                    assert all(x <= y for x, y in zip(k, p)) and minh == expected, (
                        lam,
                        B,
                        W,
                        k,
                    )
                    if expected <= min([g] + [x - y for x, y in zip(a, k) if y]):
                        for h in range(
                            expected, min([g] + [x - y for x, y in zip(a, k) if y]) + 1
                        ):
                            assert any(
                                good[K] >= h and d - dim(W) - dim(K) + dim(W & K) <= h
                                for K in ks
                            ), (lam, B, W, k, h)
                else:
                    assert any(x > y for x, y in zip(k, p))
                stats["submodule profiles"] += 1
            if W != WX or n > m:
                continue
            dy = tuple(x - y for x, y in zip(a, b))
            mu = m - sum(dy)
            ga = tuple(x - y for x, y in zip(b, p))
            assert mu >= 0 and all(x <= mu for x in ga)
            for h in range(n + 1):
                kk = [
                    k
                    for k in byty
                    if sum(k) <= n - h and all(x - h <= z <= y for x, y, z in zip(b, p, k))
                ]
                if not kk:
                    continue
                DE = tuple(max(0, x - h) for x in a)
                e = max(0, 2 * h - sum(min(h, x) for x in a))

                def F(k, h=h):
                    return sum(z * (x - h - z) for x, z in zip(a, k))

                high = max(map(F, kk))
                assert any(
                    F(k) == high
                    and all(z <= x for x, z in zip(DE, k))
                    and sum(DE) - sum(k) <= m - h + e
                    for k in kk
                )
                raw = tuple(min(y, max(0, x - h, (z + 1) // 2)) for x, y, z in zip(b, p, DE))
                for x, y, z, w, l in zip(dy, p, ga, DE, raw):
                    eta = h - z
                    s = x - w + l
                    assert 2 * s >= min(2 * x, 2 * eta, max(0, eta + x - y))
                stats["optimizer profiles"] += 1


for d in range(1, (int(sys.argv[1]) if len(sys.argv) > 1 else 5) + 1):
    for lam in part(d):
        process(lam)
    print(d, stats, flush=True)
