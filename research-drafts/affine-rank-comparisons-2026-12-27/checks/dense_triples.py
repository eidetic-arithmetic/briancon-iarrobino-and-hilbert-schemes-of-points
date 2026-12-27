"""Finite checks for dense-triples.tex.

leancap-run python3 -B research/local-algebras/checks/dense_triples.py
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from random import Random

from fixed_span import gaussian, planes
from random_planes import blocks, systems
from rank_updates import add, dot, joint, mv, perp, rank, transpose, vectors
from span_loss import row_space


def marks():
    tests = strict = 0
    q = 2
    for a, b in [(1, 2), (2, 1)]:
        # Two one-dimensional tops and both active diagonal rows.
        active = [A for A in systems(q, 3, 1, a)
                  if rank(q, joint(q, A, [(1,)])) == a]
        partners = [B for B in systems(q, 3, 1, b)
                    if rank(q, joint(q, B, [(1,)])) == b]
        choices = list(systems(q, 3, 1, a))
        profiles = {}
        for X in product(range(a+b+1), repeat=3):
            # The three lines are the only nontrivial proper top planes.
            profiles[X] = [sum(gaussian(q, n-r, n-h) for r in X)
                           for h in range(min(a+b, 3)+1) for n in (a+b, 3)]
        for A, B in product(active, partners):
            base = profiles[b, a, b]
            for Z in choices:
                C = blocks(A, B, Z)
                ranks = tuple(rank(q, joint(q, C, [v])) for v in ((0, 1), (1, 0), (1, 1)))
                for left, right in zip(profiles[ranks], base):
                    tests += 1
                    assert left <= right
                    strict += left < right
    # Check both possible cheaper sides with bigger bottoms as well.
    for m, n in product(range(1, 9), repeat=2):
        for h in range(min(3*n, m)+1):
            for r in range(h+1):
                opts = [gaussian(2, d-r, d-h) for d in (3*n, m)]
                assert min(opts) <= 4*2**((min(3*n, m)-h)*(h-r))
    print(f"{tests} pair marks under splitting, {strict} strict increases")


def updates():
    """All rank-one changes for a fixed set of binary triples. Evaluate
    both reverse restrictions and compare their actual joint cardinality.
    """
    q = 2
    rng = Random(39613)
    checks = reverse = 0
    signs = Counter()
    for x, y, g in [(2, 3, 2), (3, 2, 2), (2, 2, 3), (1, 2, 2)]:
        for _ in range(10):
            A = tuple(tuple(tuple(rng.randrange(2) for _ in range(x))
                            for _ in range(y)) for _ in range(3))
            inputs = list(vectors(2, x))
            lambdas = list(vectors(2, g))

            @cache
            def data(f):
                G = joint(q, A, f)
                L = row_space(G, q, y)
                K = perp(q, 3*g, transpose(G))
                assert len(K)+len(L) == 3*g
                return len(L), L, K

            @cache
            def projected(K, lam):
                return row_space((tuple(dot(k[i*g:(i+1)*g], lam) % q
                                        for i in range(3)) for k in K), q, 3)

            @cache
            def support(K, B):
                W = perp(q, 3, B)
                return rank(q, [tuple(dot(k[i::g], w) % q for i in range(g))
                                for w in W for k in K])

            @cache
            def loss(L, B):
                return rank(q, [tuple(sum(c*dot(row, eta) for c, row in
                                           zip(w, joint(q, A, [v]))) % q
                                      for v in tuple(tuple(int(i == j) for i in range(x))
                                                     for j in range(x)))
                                for w in B for eta in perp(q, y, L)])

            arrive = Counter()
            for f in product(inputs, repeat=g):
                r, L, K = data(f)
                for u, lam in product(inputs, lambdas):
                    change = tuple(tuple(c*b for b in u) for c in lam)
                    f1 = add(q, f, change)
                    rr, LL, KK = data(f1)
                    J, JJ = projected(K, lam), projected(KK, lam)
                    assert rr-r == len(J)-len(JJ)
                    assert all(rank(q, LL+(mv(q, transpose(joint(q, A, [u])), w),)) == rr
                               for w in J)
                    assert abs(loss(L, J)-loss(LL, J)) <= 9
                    assert abs(support(K, JJ)-support(KK, JJ)) <= 9
                    assert support(K, ()) >= g-rank(q, f)
                    if J and rank(q, f+(u,)) > rank(q, f):
                        assert rank(q, f1) >= rank(q, f)
                    arrive[f1, J, JJ] += 1
                    signs[(rr > r)-(rr < r)] += 1
                    checks += 1
            for (f1, J, JJ), count in arrive.items():
                _, LL, KK = data(f1)
                assert count <= q**(x+g-loss(LL, J)-support(KK, JJ))
                reverse += 1
    assert len(signs) == 3
    print(f"{checks} changes of both signs and zero, {reverse} reverse fibers")


def prefix():
    total = 0
    for b in (1, 2, 3):
        for parts in product(range(4), repeat=b):
            m = sum(parts)
            if not 0 < m < 3*b:
                continue
            c = Q(2, 5)
            floor = sum((0, 1-c, 1-c/2, 1)[i] for i in parts)
            if m == 3 and b == 2:
                floor = max(floor, 2-c)
            if m == 3 and b == 3:
                floor = max(floor, 3*(1-c))
            if m == 6:
                floor = max(floor, 3-2*c)
            assert floor >= Q(345, 1000)*m+Q(4, 100)
            total += 1
    # Sample the matrix-product dimensions directly with a one-dimensional
    # joint relation in a three-dimensional output.
    rng = Random(91756)
    checked = 0
    r = 3
    for b in (1, 2, 3):
        for _ in range(350):
            condition = tuple(rng.randrange(2) for _ in range(3*r))
            Z = perp(2, 3*r, (condition,))
            basis = [tuple(z[i*r:(i+1)*r] for i in range(3)) for z in Z]
            U = row_space([tuple(rng.randrange(2) for _ in range(3*b))
                           for _ in range(rng.randrange(1, 3*b))], 2, 3*b)
            C = [tuple(u[i*3:(i+1)*3] for i in range(b)) for u in U]
            if rank(2, [v for c in C for v in transpose(c)]) < b:
                continue
            prods = [sum((mv(2, transpose(z), row) for row in c), ())
                     for c in C for z in basis]
            assert rank(2, prods)*1000 >= r*(345*len(C)+40)
            checked += 1
    print(f"{total} exact dimension profiles, {checked} actual matrix-product spaces")


def reflections():
    rng = Random(20604)
    counters = Counter()
    # RREF quotient coordinates are evaluations on a basis of the annihilator.
    for x, y in ((7, 3), (8, 3), (10, 4)):
        for _ in range(25):
            Z = row_space([tuple(rng.randrange(2) for _ in range(3*y))
                           for _ in range(x)], 2, 3*y)
            if len(Z) != x:
                continue
            Y1 = perp(2, 3*y, Z)
            y1 = len(Y1)
            row1 = [tuple(v[i*y:(i+1)*y] for v in Y1) for i in range(3)]
            Z1 = row_space([sum((tuple(v[j] for v in A) for A in row1), ())
                            for j in range(y)], 2, 3*y1)
            z = y-len(Z1)
            Y2 = perp(2, 3*y1, Z1)
            y2 = len(Y2)
            assert y2 == 3*y1-y+z
            row2 = [tuple(v[i*y1:(i+1)*y1] for v in Y2) for i in range(3)]
            for r in range(y+1):
                for L in planes(2, y, r):
                    B = [tuple(w) for w in L]
                    LB = [(0,)*(i*y)+v+(0,)*((2-i)*y)
                          for i in range(3) for v in B]
                    d = x+3*r-rank(2, list(Z)+LB)
                    L1 = row_space(joint(2, row1, L), 2, y1)
                    r1 = len(L1)
                    assert r1 == 3*r-d
                    missing = perp(2, y1, L1)
                    P = perp(2, y, tuple(mv(2, transpose(a), u)
                                         for a in row1 for u in missing))
                    assert rank(2, list(P)+B) == len(P)
                    assert rank(2, joint(2, row2, L1)) == 3*r1-len(P)+z
                    counters[z > 0] += 1
    assert len(counters) == 2
    print(f"{sum(counters.values())} double reflections, {counters[True]} with a common kernel")


def opposite():
    """Orthogonal planes and the two *different* list multiplicities."""
    from math import prod

    rng = Random(34735)
    checked = relations = nontrivial = 0
    for q, x, y, g in ((2, 3, 7, 4), (2, 2, 3, 4), (3, 2, 5, 3)):
        for _ in range(8):
            A = tuple(tuple(tuple(rng.randrange(q) for _ in range(x))
                            for _ in range(y)) for _ in range(3))
            row = tuple(sum(rows, ()) for rows in zip(*A, strict=True))
            if rank(q, row) < y:
                continue
            n = 3*x-y
            R = perp(q, 3*x, row)
            flat = tuple(tuple(v[i*x:(i+1)*x] for v in R) for i in range(3))
            assert len(R) == n
            inputs = list(vectors(q, x))
            orig = Counter((rank(q, f), rank(q, joint(q, A, f)))
                           for f in product(inputs, repeat=g))
            for t in range(x+1):
                m = x-t
                dual = Counter(rank(q, joint(q, flat, f))
                               for f in product(inputs, repeat=m)
                               if rank(q, f) == m)
                for P in planes(q, x, t):
                    P = tuple(map(tuple, P))
                    Q0 = perp(q, x, P)
                    r = rank(q, joint(q, A, P))
                    rr = rank(q, joint(q, flat, Q0))
                    assert rr == n-3*t+r
                    D = perp(q, n, joint(q, flat, Q0))
                    U = row_space((v[i*x:(i+1)*x] for w in D
                                   for v in (mv(q, transpose(R), w),)
                                   for i in range(3)), q, x)
                    assert len(D) == 3*t-r
                    assert rank(q, tuple(U)+tuple(P)) == t
                    assert rank(q, joint(q, flat, perp(q, x, U))) == rr
                    relations += 1
                    nontrivial += bool(D) and 0 < t < x
                for h in range(y+1):
                    left = sum(orig[t, r] for r in range(h+1))
                    right = sum(dual[r] for r in range(n-3*t+h+1))
                    assert left*prod(q**m-q**i for i in range(m)) == (
                        right*prod(q**g-q**i for i in range(t)))
                    checked += 1
    assert nontrivial
    print(f"{relations} orthogonal plane pairs, {checked} exact list comparisons")


def margins():
    # Rational enclosures. Normalize y to one.
    lo, hi = Q(381966, 10**6), Q(381967, 10**6)
    assert 3*lo-lo**2 < 1 < 3*hi-hi**2
    beta, theta, E = 3-lo, hi, Q(1, 100000)
    assert theta+2*E < Q(4, 10)*Q(99, 100)
    assert 4*beta <= 11 and 6+beta <= 9
    assert theta+beta <= 4
    assert 9+beta <= 12 and 5*beta**2 <= 35
    assert 13*theta**2+156*E+35*(theta+3*E)+11 <= 27
    assert Q(1, 3)+5*beta+5*E+3 <= 17
    assert (Q(1, 9)-theta**4)*Q(99, 10000) > 47*E
    assert 3*(3-hi-2) > 1 and 3*beta+Q(1, 3) < 9
    assert ((3-hi)/3-Q(2, 9)-theta**4)/100 > Q(6, 1000) > 56*E
    assert (Q(35, 1000)-Q(1, 100))*10**12 > 10**4
    print("Checked rational bounds on the reflection errors and count gap")


if __name__ == "__main__":
    marks()
    updates()
    prefix()
    reflections()
    opposite()
    margins()
