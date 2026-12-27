"""Exact checks for free-corner.tex, Lemmas 2.1 and 3.1.

Run leancap-run python3 -B research/local-algebras/checks/free_corner.py.
The profile check allows C to be chosen adversarially, separately at
each rank of A on ker B. Small binary spaces check the retraction and
the description of its trace dual without Gaussian elimination.
"""
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod
from random import Random


@cache
def gaussian(q, n, d):
    if not 0 <= d <= n:
        return 0
    return prod(q**n-q**i for i in range(d)) // prod(q**d-q**i for i in range(d))


@cache
def exact(q, c, d, j):
    if not 0 <= j <= min(c, d):
        return Fraction(0)
    return Fraction(gaussian(q, c, j) * prod(q**d-q**i for i in range(j)), q**(c*d))


@cache
def cutoff(q, c, d, j):
    if j >= min(c, d):
        return Fraction(1)
    return sum((exact(q, c, d, i) for i in range(j+1)), Fraction(0))


def weight(q, m, n, h, v, u, b, e, r, s):
    if r > h-v+s or e > v-s:
        return Fraction(0)
    return Fraction(gaussian(q, v-e, s)*q**(s*(m-v-b)), q**(s*(m-u-s+n-h)))


def check_profile(q, m, n, h, v, u, b, second):
    k, ell = n-h, m-h
    a = u-b
    worst = [Fraction(0)]*(min(v, ell)+1)
    mass = Fraction(0)
    cases = 0
    for e in range(min(v, a)+1):
        z = a-e
        pr = exact(q, v, a, e)
        laws = []
        for r in range(b, min(m-v, b+n-u)+1):
            p = cutoff(q, v-e, n-r-a, h-r-e)
            weights = [weight(q, m, n, h, v, u, b, e, r, s) for s in range(len(worst))]
            assert p <= 4*sum(weights)
            if z <= k:
                assert all(w <= 16*p for w in weights)
            laws.append((weights, p))
            cases += 1
        mass += pr*min(p for _, p in laws)
        for s in range(len(worst)):
            worst[s] += pr*max(w[s]-272*p for w, p in laws)
    if second:
        assert mass >= Fraction(1, 16*q**(k*ell))
    assert max(worst) <= 0
    return cases


def profiles(q, limit):
    first = extra = detail = 0
    for m, n in product(range(1, limit+1), range(limit+1)):
        for v, u in product(range(1, m+1), range(n+1)):
            for h in range(min(m, n)+1):
                k, ell = n-h, m-h
                second = ell <= v and k+v-u >= ell
                if not (k >= u or second):
                    continue
                for b in range(min(u, m-v)+1):
                    detail += check_profile(q, m, n, h, v, u, b, second)
                    first += k >= u
                    extra += k < u
    print("q, size, wide, extra, detailed", q, limit, first, extra, detail, flush=True)
    return first, extra, detail


# Binary maps encoded as tuples of columns, each a bit vector.
def apply(f, x):
    y = 0
    for i, v in enumerate(f):
        if x >> i & 1:
            y ^= v
    return y


def compose(f, g):
    return tuple(apply(f, x) for x in g)


def add(f, g):
    return tuple(x ^ y for x, y in zip(f, g, strict=True))


def trace(f, g):
    return sum((apply(f, x) >> i) & 1 for i, x in enumerate(g)) % 2


def space(generators, n):
    out = {(0,)*n}
    for f in generators:
        if f not in out:
            out |= {add(f, g) for g in out}
    return out


def square_zero(n, r):
    # Image is the first r coordinates. Use the following r as preimages.
    return (0,)*r + tuple(1 << i for i in range(r)) + (0,)*(n-2*r)


def sample(m, n, u, v, rng):
    P, Q = square_zero(n, u), square_zero(m, v)
    maps = list(product(range(1 << m), repeat=n))
    E = space([add(compose(Q, f), compose(f, P)) for f in maps]
              + rng.sample(maps, 2), n)
    dual = [g for g in product(range(1 << n), repeat=m)
            if all(trace(g, f) == 0 for f in E)]
    assert all(compose(P, g) == compose(g, Q) for g in dual)
    assert len(dual)*len(E) == 1 << (m*n)
    checks = 0
    for s in range(v+1):
        for D in product(range(1 << s), repeat=v):
            # A right inverse of DQ in Y1. Skip D of deficient rank.
            lifts = [[y for y in range(1 << (m-v))
                      if apply(D, apply(Q, y << v)) == 1 << i] for i in range(s)]
            if not all(lifts):
                continue
            J = tuple(rng.choice(a) for a in lifts)
            for L in product(range(1 << s), repeat=m-v):
                H = D+L
                proj = lambda f: tuple(x >> v for x in f)
                section = {proj(f) for f in E if not any(compose(H, f)[:u])}
                JH = compose(J, H)
                assert section == {add(proj(f), compose(JH, compose(f, P))) for f in E}
                lifts = set()
                for g in product(range(1 << n), repeat=m-v):
                    if any(trace(g, f) for f in section):
                        continue
                    top = compose(P, compose(g, J))
                    G = add((0,)*v + g, compose(top, H))
                    assert G in dual
                    assert g == add(G[v:], compose(G[:v], compose(Q, tuple(
                        x << v for x in compose(J, L)))))
                    lifts.add(G)
                expected = {G for G in dual if all(apply(D, y) or not apply(G, y)
                                                    for y in range(1 << v))}
                assert expected == lifts
                assert len(lifts)*len(section) == 1 << (n*(m-v))
                checks += 1
    return checks


if __name__ == "__main__":
    for field in (2, 3, 4, 5, 9):
        assert profiles(field, 7) == (6154, 1270, 37340)
    rng = Random(603692)
    systems = [(2, 3, 0, 1), (3, 3, 1, 1), (4, 2, 1, 2), (4, 3, 1, 2)]
    print("binary sections", sum(sample(*sizes, rng) for sizes in systems))
