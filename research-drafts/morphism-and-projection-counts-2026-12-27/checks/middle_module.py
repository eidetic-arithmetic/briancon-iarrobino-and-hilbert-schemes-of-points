"""Independent end-point and ordered-product checks using binary row spaces."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import prod
from random import Random


def parts(n, b=100):
    if n == 0:
        yield ()
    for j in range(1, min(n, b) + 1):
        for tail in parts(n - j, j):
            yield (j,) + tail


@cache
def spaces(n):
    out = []
    for d in range(n + 1):
        for piv in combinations(range(n), d):
            entries = [
                (i, j) for i, p in enumerate(piv) for j in range(p + 1, n) if j not in piv
            ]
            for seed in range(1 << len(entries)):
                rows = [1 << p for p in piv]
                for r, (i, j) in enumerate(entries):
                    if seed >> r & 1:
                        rows[i] |= 1 << j
                out.append(tuple(rows))
    return tuple(out)


def rank(rows):
    span = {}
    for x in rows:
        while x:
            p = x.bit_length()
            if p not in span:
                span[p] = x
                break
            x ^= span[p]
    return len(span)


def reduce_by(x, R):
    for y in R:
        if x & (y & -y):
            x ^= y
    return x


def jordan(part):
    a = []
    for j in part:
        r = len(a)
        a.extend([0] + [1 << (r + i) for i in range(j - 1)])
    return tuple(a)


@cache
def values(A):
    vs = [0]
    for x in A:
        vs += [v ^ x for v in vs]
    return vs


@cache
def stable(A):
    v = values(A)
    return [K for K in spaces(len(A)) if not any(reduce_by(v[x], K) for x in K)]


def basis(n):
    return tuple(1 << i for i in range(n))


def typ(A, K, Y=()):
    v = values(A)
    r = len(K) - len(Y)
    out = []
    for j in range(len(A)):
        K = tuple(v[x] for x in K)
        s = rank(Y + K) - len(Y)
        out.append(r - s)
        r = s
    return tuple(out)


def endpoint(limit):
    rng = Random(765)
    cases = typed = 0
    for N in range(1, limit + 1):
        for partition in parts(N):
            lengths = tuple(l for l in partition for _ in range(l))
            starts = [sum(partition[:i]) for i in range(len(partition))]
            A = jordan(partition)
            ss = stable(A)
            allK = [(K, typ(A, K), typ(A, basis(N), K)) for K in ss]
            tests = ss if N <= 5 else rng.sample(ss, min(len(ss), 32))
            a = typ(A, basis(N))
            alltypes = {r for _, r, _ in allK}
            for Y in tests:
                p = tuple(
                    rank(Y + tuple(1 << off for off in starts if lengths[off] >= j)) - len(Y)
                    for j in range(1, N + 1)
                )
                for W in (Y, (), rng.choice(spaces(N))):
                    b = tuple(
                        N - rank(W + A + tuple(1 << i for i in range(N) if lengths[i] < j))
                        for j in range(1, N + 1)
                    )
                    observed = {}
                    for K, kt, qt in allK:
                        if rank(K + Y) < len(K) + len(Y):
                            continue
                        observed.setdefault(kt, []).append((N - rank(W + A + K), qt))
                    for h in range(N + 1):
                        mh = sum(min(h, x) for x in a)
                        for kt in alltypes:
                            ok = all(max(bj - h, 0) <= x <= pj for x, bj, pj in zip(kt, b, p))
                            extra = all(x <= max(aj - h, 0) for x, aj in zip(kt, a))
                            good = any(
                                d <= h and (not extra or sum(min(h, z) for z in qt) >= mh)
                                for d, qt in observed.get(kt, ())
                            )
                            assert ok == good, (N, partition, Y, W, h, kt, ok, good, extra)
                            typed += 1
                        cases += 1
    print("Endpoint tests", limit, cases, typed, flush=True)


def inj(n, d):
    return prod(2**n - 2**i for i in range(d)) if 0 <= d <= n else 0


def gauss(n, d):
    return inj(n, d) // inj(d, d) if 0 <= d <= n else 0


def comm(n, m, P, Q):
    B = []
    for j in range(n):
        for i in range(m):
            x = Q[i] << (m * j)
            for z in range(n):
                if P[z] >> j & 1:
                    x ^= 1 << (m * z + i)
            x = reduce_by(x, B)
            if x:
                B.append(x)
    return tuple(B)


def ordered(n, m):
    cases = 0
    for pn, pm in product(parts(n), parts(m)):
        P = jordan(pn)
        Q = jordan(pm)
        B = comm(n, m, P, Q)
        hist = {}
        for num in range(1 << (m * n)):
            M = tuple((num >> (m * j)) & ((1 << m) - 1) for j in range(n))
            hist.setdefault(reduce_by(num, B), Counter())[rank(M)] += 1
        for key, counts in hist.items():
            M = tuple((key >> (m * j)) & ((1 << m) - 1) for j in range(n))
            A = Q + tuple(M[j] + (P[j] << m) for j in range(n))
            Y = basis(m)
            op = values(A)
            a = typ(A, basis(n + m))
            ss = stable(A)
            top = [(L, tuple(op[x] for x in L)) for L in ss if rank(L + Y) == m + n]
            for h in range(n + 1):
                direct = onto = total = full = 0
                good = False
                e = max(0, 2 * h - sum(min(h, x) for x in a))
                for r, ct in counts.items():
                    for j in range(r, h + 1):
                        term = (
                            ct
                            * gauss(n - r, j - r)
                            * inj(h, j)
                            * 2 ** (m * (h - j) + m * n - len(B))
                        )
                        direct += term
                        if h == j:
                            onto += term
                for K in ss:
                    if rank(K + Y) < len(K) + m:
                        continue
                    dim = n - len(K)
                    b = m + n - rank(K + Y + A)
                    if b > h:
                        continue
                    expected = inj(h, b) * 2 ** (h * (dim - b) + m * h)
                    full += inj(h, b) * 2 ** (b * (dim - b) + m * h) * inj(dim - b, h - b)
                    local = 0
                    for L, TL in top:
                        if rank(L + K) > len(L):
                            continue
                        g = len(L) - rank(K + TL)
                        if g > h:
                            continue
                        local += inj(h, g) * 2 ** (h * (len(L) - len(K) - g))
                        if dim >= h and len(L) - n >= h - e:
                            good = True
                    assert local == expected, (n, m, pn, pm, key, h, K, local, expected)
                    total += local
                assert (total, full) == (direct, onto), (
                    n,
                    m,
                    pn,
                    pm,
                    key,
                    h,
                    total,
                    direct,
                    full,
                    onto,
                )
                assert onto == 0 or good, (n, m, pn, pm, key, h)
                cases += 1
    print("Product identities", n, m, cases, flush=True)


if __name__ == "__main__":
    endpoint(6)
    for n, m in ((1, 1), (1, 2), (2, 2), (2, 3), (1, 4), (2, 4), (3, 3)):
        ordered(n, m)
