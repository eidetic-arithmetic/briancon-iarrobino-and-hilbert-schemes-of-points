"""Exact finite checks of positive-tests.tex.

Run leancap-run python3 -B research/local-algebras/checks/positive_tests.py.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod

from fixed_span import gaussian
from rank_updates import dot, rank, vectors


def rect(q, a, b, d):
    if d < 0 or d > min(a, b):
        return 0
    return gaussian(q, a, d)*prod(q**b-q**i for i in range(d))


def chords():
    """Fourier moments by direct multiplication, over F_2."""
    m, n = 2, 3
    V = list(vectors(2, m*n))
    ranks = {M: rank(2, (M[:n], M[n:])) for M in V}
    laws = []
    for j in range(4):
        sample = list(vectors(2, j))
        freq = Counter(tuple(dot(x, y) % 2 for x in L for y in R)
                       for L in product(sample, repeat=m)
                       for R in product(sample, repeat=n))
        assert freq.total() == 2**((m+n)*j)
        law = [Q(freq[M], freq.total()) for M in V]
        for i in range(m+1):
            assert len({v for M, v in zip(V, law) if ranks[M] == i}) == 1
        for T in V:
            ft = sum((-1)**dot(M, T)*v for M, v in zip(V, law))
            assert ft == Q(1, 2**(j*ranks[T]))
        laws.append(law)
    # Nonradial weight 1 + 1_{<T,M>=0} for every nonzero T.
    for T in V[1:]:
        prices = [1+int(dot(T, M) % 2 == 0) for M in V]
        u = [sum(a*b for a, b in zip(prices, law)) for law in laws]
        for i in (1, 2):
            assert u[i]**2 <= u[i-1]*u[i+1]
        for h in (1, 2):
            for ell in range(m-h+1):
                test = [Q(gaussian(2, m-ranks[M], ell), gaussian(2, m-h, ell))
                        for M in V]
                assert sum(test)*2**(n*ell) == len(V)*test[0]
                assert all(v >= 1 for M, v in zip(V, test) if ranks[M] <= h)
    beta = Q(1, 2**12)
    assert 256*((1-beta)**-2-1) < Q(1, 2)
    print("256 Fourier coefficients from raw matrix products, 63 anisotropic prices")


def split():
    """Enumerate all pairs of binary triples k -> k and lists of length 2.

    Compare the entire law to the two private ranks followed by the
    unrestricted common matrix on the quotient.
    """
    g = 2
    lists = list(vectors(2, g))
    arrows = list(vectors(2, 3))
    checked = 0
    for a, b in product(lists, repeat=2):
        z = g-rank(2, (a, b))
        n = g-rank(2, (a,))-z
        m = g-rank(2, (b,))-z
        common = 3*(g-z-m-n)
        actual = Counter()
        for r, s in product(arrows, repeat=2):
            v = tuple(i*j for i in r for j in a)
            w = tuple(i*j for i in s for j in b)
            actual[rank(2, (v, w))] += 1
        expected = Counter()
        for d, e in product(range(2), repeat=2):
            t = 2-d-e
            private = Q(rect(2, 1, 3*m, d)*rect(2, 1, 3*n, e), 2**(3*m+3*n))
            for l in range(t+1):
                expected[d+e+l] += private*Q(rect(2, t, common, l), 2**(t*common))
        assert expected.total() == 1
        assert all(actual[i] == 64*expected[i] for i in range(3))
        checked += 1
    print(f"{checked} list pairs over all 64 binary pairs of scalar triples")


def margins():
    A, C = Q(4753, 22), Q(1261, 11)
    Y, Z = 147, 78
    g, s = 100, 150
    x, y = A+C, Y+Z
    k, p = 3*g-s, y-s
    assert A/Y == C/Z == Q(97, 66)
    assert 1+(Y/A)**2-3*Y/A < 0
    assert x-g-3*p == Q(125, 22)
    assert 99*(C-1) == k*p and A > C > g
    for X, B in ((C, Y), (A, Z)):
        # The middle minimum has quadratic coefficient -5/4.
        left, right = Q(B-p, 3), Q(B+p, 3)

        def middle(w):
            return w*(X-g+w) - (3*w-B+p)**2/4

        def last(w):
            return w*(X-g+w)-p*(3*w-B)

        assert middle(left) == left*(X-g+left) >= 0
        assert middle(right) == last(right) >= 0
        if X == C:
            assert right <= 99 and X-g+198-3*p < 0 and last(99) == 0
        else:
            assert last((3*p+g-X)/2) == Q(5579991, 1936) > 0
    F = x*g-k*p
    assert F-A*g == Q(2350, 11)
    m, n, h, D = Z, 3*g-Y, s-Y, C*g
    assert D < n*(m-h)
    loss = A*g+h*D/n-F
    assert loss == Q(6250, 561)
    print(f"Stable pair, whole split exponent minus Ag = {F-A*g}, "
          f"excess cost = {loss} times u squared before error")


if __name__ == "__main__":
    chords()
    split()
    margins()
