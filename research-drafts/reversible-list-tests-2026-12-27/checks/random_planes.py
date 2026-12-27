"""Replay random-planes.tex using integer counts and actual finite fields.

Run leancap-run python3 -B research/local-algebras/checks/random_planes.py.
No reliance on the proof finder, a computer algebra system or a random seed.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd, prod

from fixed_span import gaussian, planes
from rank_updates import elementary, joint, mul, rank, transpose, unit, vectors
from span_loss import row_space


def mats(q, m, n):
    for data in vectors(q, m*n):
        yield tuple(data[i:i+n] for i in range(0, m*n, n))


def systems(q, p, t, u):
    for row in mats(q, u, p*t):
        yield tuple(tuple(x[i:i+t] for x in row) for i in range(0, p*t, t))


def image_moments():
    tests = 0
    for q, p, t, u in ((2, 3, 2, 2), (2, 4, 2, 2), (3, 3, 1, 3), (2, 3, 3, 1)):
        all_planes = [list(planes(q, t, l)) for l in range(t+1)]
        counts = Counter()
        for arrows in systems(q, p, t, u):
            for l, grp in enumerate(all_planes):
                for J in grp:
                    counts[l, rank(q, joint(q, arrows, J))] += 1
                    tests += 1
        for l, s in product(range(t+1), range(u+1)):
            want = (gaussian(q, t, l)*gaussian(q, u, s)*q**(p*u*(t-l))
                    * prod(q**(p*l)-q**i for i in range(s)))
            assert counts[l, s] == want
    print(f"{tests:,} arrow and plane pairs for the exact mean")


def blocks(A, B, Z=None):
    """Upper-right rectangle Z is the map from the second top to the first bottom."""
    y, x = len(A[0]), len(B[0][0])
    Y, X = len(B[0]), len(A[0][0])
    if Z is None:
        Z = [((0,)*x,)*y]*len(A)
    return tuple(tuple(t+s for t, s in zip(a, z))+tuple((0,)*X+s for s in b)
                 for a, b, z in zip(A, B, Z))


def flatten(arr):
    return sum((sum(m, ()) for m in arr), ())


@lru_cache(None)
def stable(q, p, t, u):
    """Matrices witnessing the slope construction, including nonsplit extensions."""
    assert 0 < u <= p*t and (u*u-p*u*t+t*t < 0 or u*u-p*u*t+t*t == 1)
    g = gcd(t, u)
    if g > 1:
        A = stable(q, p, t//g, u//g)
        B = A
        for _ in range(g-1):
            B = blocks(A, B)
        return B
    if t > u:
        return tuple(map(transpose, stable(q, p, u, t)))
    if t == 1:
        return tuple(tuple((int(j == i),) for j in range(u)) for i in range(p))
    if u > (p-1)*t:
        old = stable(q, p, p*t-u, t)
        basis = transpose(sum(old, ()))
        row = perp(q, p*t, basis)
        assert len(row) == u
        return tuple(tuple(v[i:i+t] for v in row) for i in range(0, p*t, t))

    t1 = pow(u, -1, t)
    u1 = (t1*u-1)//t
    t2, u2 = t-t1, u-u1
    assert t1*u2-t2*u1 == 1
    assert p*t1*u2 > t1*t2+u1*u2
    A, B = stable(q, p, t2, u2), stable(q, p, t1, u1)
    change = [flatten(mul(q, a, c) for a in A) for c in elementary(t2, t1)]
    change += [flatten(mul(q, c, b) for b in B) for c in elementary(u2, u1)]
    dim = rank(q, change)
    v = next(v for v in unit(p*t1*u2) if rank(q, change+[v]) > dim)
    cols = [v[i:i+t1] for i in range(0, len(v), t1)]
    return blocks(A, B, [cols[i:i+u2] for i in range(0, len(cols), u2)])


def test_stable():
    seen = cnt = 0
    for q, p in product((2, 3), (3, 4, 5)):
        for t in range(1, 6):
            for u in range(1, p*t+1):
                if u*u-p*u*t+t*t > 1:
                    continue
                arrows = stable(q, p, t, u)
                assert len(arrows) == p
                assert all(len(m) == u and len(m[0]) == t for m in arrows)
                seen += 1
                for x in range(1, t+1):
                    for U in planes(q, t, x):
                        assert t*rank(q, joint(q, arrows, U)) >= u*x
                        cnt += 1
    print(f"{seen:,} constructed arrow systems and {cnt:,} slope tests")

def perp(q, n, basis):
    reduced = row_space(basis, q, n)
    pivots = {next(i for i, x in enumerate(row) if x): row for row in reduced}
    return tuple(tuple(-pivots[i][j] % q if i in pivots else int(i == j)
                       for i in range(n)) for j in range(n) if j not in pivots)


def common_columns():
    """For fixed independent common columns compare with completions modulo them."""
    cnt = 0
    for q in (2, 3):
        for u, c, a in ((2, 1, 1), (2, 1, 2), (3, 2, 1), (3, 1, 2)):
            counts = []
            for C in mats(q, c, u):
                if rank(q, C) != c:
                    continue
                full = sum(rank(q, C+A) == u for A in mats(q, a, u))
                cnt += q**(a*u)
                assert full == q**(c*a)*prod(q**a - q**i for i in range(u-c))
                counts.append(full)
            assert len(set(counts)) == 1
    print(f"{cnt:,} common-block completions")


def exponents():
    cnt = bad = 0
    for p in (3, 4, 5):
        for n in range(2, 15):
            for y in range(1, p*n):
                if y*y-p*n*y+n*n >= 0:
                    continue
                for l in range(1, n):
                    for s in range(1, min(y, p*l+1)):
                        m = y-s
                        E = l*(n-l)-m*(p*l-s)
                        if E <= 0:
                            continue
                        assert s*n > y*l and (n-l)*y > m*n
                        bad += int(s*y < l*(p*y-n))
                        for t, r, N, Y in ((l, m, n, y), (m, l, y, n)):
                            b = F(Y-r, t)
                            for x in range(1, t+1):
                                z = Y-2*b*t+b*x
                                direct = -x*(N-2*t+x)-z*(Y-2*r+z)+p*x*z
                                assert direct == -F(x*E, t)-(b*(p-b)-1)*x*(t-x)
                                cnt += 1
    assert bad
    print(f"{cnt:,} overlap exponents and {bad:,} failures of the stronger slope claim")


if __name__ == "__main__":
    image_moments()
    common_columns()
    test_stable()
    exponents()
