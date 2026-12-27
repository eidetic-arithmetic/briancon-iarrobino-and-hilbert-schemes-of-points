"""Replay sparse-triples.tex from the Math root.

leancap-run python3 -B research/local-algebras/checks/sparse_triples.py

The certificate uses closed polygons over the rationals. The final binary
check separately tests the defect identities and line enlargement.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product

from rank_updates import dot, joint, mv, perp, rank, transpose, vectors
from span_loss import planes, row_space

A = Q(19, 15)
LO = Q(3, 8)
C = Q(2, 3)
ONE = Q(1)


def vertices(lo, hi, constraints):
    """Intersect lo <= t <= hi with half-planes i*t+j*y <= b."""
    rows = [(1, 0, hi), (-1, 0, -lo), *constraints]
    points = set()
    for (i, j, b), (u, v, h) in combinations(rows, 2):
        det = i*v-u*j
        if det:
            t, y = Q(b*v-h*j, det), Q(i*h-u*b, det)
            if all(m*t+n*y <= r for m, n, r in rows):
                points.add((t, y))
    assert points
    return sorted(points)


def budget(t, e):
    return (8-3*t)/9 - Q(11, 26)*e


def uppers(case, t, y, weight, e):
    at = A-t*e
    if case == 'full':
        yield at/3
    elif case.startswith('pair'):
        c = y
        p = min(t, max(c/2, 2*c-t))
        assert p == {'pair1': t, 'pair2': 2*c-t, 'pair3': c/2}[case]
        yield weight*(1-c)*at + (1-weight)*(p*at+(t-p)*(2*c-t)*e)
    else:
        rho, s = y, t-y
        all_maps = (1-rho)*at/2
        if case == 'small':
            yield all_maps
        else:
            assert 2*s >= 1+rho
            for d in (s, ONE):
                first = d*(2*A/3-s*e)/2 + (1-d)*(1-e)
                yield (all_maps+2*first)/3
            for ell, xi in product((2*A/3, ONE), (s-rho, 1-rho)):
                second = rho*(A-ell-rho*e) + xi*(ell-s*e)/2 + (1-rho-xi)*(1-e)
                yield (all_maps+2*second)/3


def check(case, lo, hi, constraints, weight, expected):
    points = vertices(lo, hi, constraints)

    def values(*locations):
        n = len(locations)
        t, y = (Q(sum(col), n) for col in zip(*locations))
        e_star = Q(26, 135)*(1+3*t)
        assert budget(t, e_star) == 1-e_star
        return [n**3*(budget(t, e)-bound)
                for e in (0, e_star)
                for bound in uppers(case, t, y, weight, e)]

    def polar(i, j, k):
        terms = zip(values(i, j, k), values(i, j), values(i, k), values(j, k),
                    values(i), values(j), values(k), strict=True)
        return min((x-y-z-w+r+s+t)/6 for x, y, z, w, r, s, t in terms)

    margin = min(polar(*ijk) for ijk in combinations_with_replacement(points, 3))
    assert margin == expected > 0
    print(f"{case:5} [{lo}, {hi}]  {len(points)} vertices  gap >= {margin}")


def certificate():
    # Lower endpoint via monotonicity in t, upper endpoint via 1-e.
    assert Q(19, 45)+Q(1, 1170) == Q(11, 26)
    for e, margin in enumerate((Q(13, 45), Q(241, 37440))):
        assert budget(LO, e)-LO*(A-LO*e) == margin > 0
    check('full', LO, A, [(0, 1, 0), (0, -1, 0)], None, Q(442, 10125))

    # t/2 <= c <= 2/3, partitioned where p changes formula.
    domain = [(1, -2, 0), (0, 1, C)]
    first = domain + [(1, -1, 0)]
    middle = domain + [(-1, 1, 0), (2, -3, 0)]
    last = domain + [(-2, 3, 0)]
    check('pair1', LO, A, first, Q(3, 5), Q(121, 32400))
    check('pair2', LO, C, middle, Q(3, 5), Q(13, 18225))
    check('pair2', C, A, middle, C, Q(167, 32805))
    check('pair3', LO, Q(5, 6), last, 0, Q(1141, 43740))
    check('pair3', Q(5, 6), ONE, last, C, Q(11, 3888))
    check('pair3', ONE, A, last, Q(7, 10), Q(3509, 729000))

    # 0 <= rho <= 1/3, 0 <= t-rho <= 1, cut at 2(t-rho) = 1+rho.
    domain = [(0, -1, 0), (0, 1, Q(1, 3)), (-1, 1, 0), (1, -1, 1)]
    check('small', LO, A, domain+[(2, -3, 1)], None, Q(1, 180))
    check('large', LO, A, domain+[(-2, 3, -1)], None, Q(2, 405))


def spaces(n):
    for j in range(n+1):
        for basis in planes(2, n, j):
            yield tuple(map(tuple, basis))


def components(rows, width):
    return tuple(tuple(row[i*width:(i+1)*width] for row in rows) for i in range(3))


def combination(images, w):
    return tuple(tuple(dot(col, w) % 2 for col in zip(*group)) for group in zip(*images))


def binary():
    """Take R as input and make the arrows via X^3/R."""
    counts = Counter()
    for x, n in [(2, 1), (2, 2), (3, 1)]:
        for basis in planes(2, 3*x, n):
            R = tuple(map(tuple, basis))
            B = components(perp(2, 3*x, R), x)
            dual = components(R, x)
            top = max(63*len(P)-26*rank(2, joint(2, B, P)) for P in spaces(x))
            relations = 0
            for w in vectors(2, 3):
                if not any(w):
                    continue
                i, j = perp(2, 3, (w,))
                pair = [combination(B, v) for v in (i, j)]
                defect = 2*x-rank(2, transpose(pair[0])+transpose(pair[1]))
                assert defect == n-rank(2, combination(dual, w))
                counts['pairs'] += 1
            for D in spaces(n):
                T = len(D)
                support = joint(2, tuple(map(transpose, dual)), D)
                relations = max(relations, 26*T-15*rank(2, support))
                J = perp(2, 3*T, transpose(support))
                XL = perp(2, x, support)
                assert len(XL) == x-3*T+len(J)
                assert all(not any(mv(2, D, v)) for v in joint(2, dual, XL))
                # A missing direction of support in J gives a functional on D.
                ann = perp(2, T, sum(components(J, T), ()))
                counts['closed' if not ann else 'defective'] += 1
                if ann:
                    # Lift it to R* and test the three new independent outputs.
                    w = next(v for v in vectors(2, n) if mv(2, D, v) == ann[0])
                    H = row_space((*perp(2, n, D), w), 2, n)
                    smaller = perp(2, n, H)
                    XH = perp(2, x, joint(2, tuple(map(transpose, dual)), smaller))
                    assert len(XH) == len(XL)+3
                    assert rank(2, [tuple(dot(sm, mv(2, arrow, u)) % 2 for arrow in dual)
                                    for u in XH for sm in D]) == 3
                    counts['enlargements'] += 1
            assert top == relations
            counts['kernels'] += 1
    assert counts['defective'] == counts['enlargements'] > 0
    print("binary checks", dict(counts))


if __name__ == '__main__':
    certificate()
    binary()
