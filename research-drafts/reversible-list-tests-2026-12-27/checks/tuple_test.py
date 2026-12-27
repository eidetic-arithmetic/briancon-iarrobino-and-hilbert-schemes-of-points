"""Exact finite checks for tuple-test.tex.

leancap-run python3 -B research/local-algebras/checks/tuple_test.py

The statements with growing losses are not inferred from these checks.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

from fixed_span import gaussian
from graph_blocks import binary_subspaces
from small_surplus import N, ZERO, actions, dim, lists, modules, table


def onto(g, t):
    return prod(2**g-2**i for i in range(t))


def test_padding(action, g):
    """Two independent computations, grouping by projected submodule
    on one side and by projected tuple and an ordinary rank on the other.
    Compare the *whole* padded length distributions at each generator cap.
    """
    p = len(action)
    ell = g+p*(g+N)
    S, T, F = Counter(), Counter(), Counter()
    sub = modules(action)
    for U, t in sub.items():
        # The intersection with the new summand is an i-plane.
        # The graph into its quotient factors through the head of U.
        for i in range(g-t+1):
            choices = gaussian(2, ell, i) * 2**(t*(ell-i))
            e = dim(U)+i
            S[e] += choices
            T[e] += choices * onto(g, t+i) * 2**(g*(dim(U)-t))
    B = Counter()
    for U, count in lists(action, g).items():
        t = sub[U]
        F[dim(U)-t] += count
        # Values on a complement of the head kernel are free.
        for j in range(g-t+1):
            B[dim(U)+j] += count * 2**(ell*t) * gaussian(2, ell, j) * onto(g-t, j)
    assert B == T
    assert sum(B.values()) == 2**(g*(ell+N))
    cumulative = 0
    for s in range(N+1):
        d = g+s
        cumulative += F[s]
        price = sum(c * 2**(g*e) for e, c in S.items() if e <= d)
        target = cumulative * 2**(g*ell)
        assert target <= price <= 20*target
        assert 4*S[d] * 2**(g*d) >= F[s]*2**(g*ell)
        if s:
            assert cumulative <= (cumulative-F[s])*2**(p*(g+N))
    return F


def modules_and_lists():
    total = nonsquare = budgets = 0
    # Include the regular module of k[x]/(x^4).
    cyclic = tuple(table(tuple((1 << i) >> j for i in range(N))) for j in (1, 2, 3))
    for A in [cyclic, *actions()]:
        total += 1
        nonsquare += A[2] != ZERO
        sub = modules(A)
        F = [test_padding(A, g) for g in range(N+1)]
        for b, d in product(range(N+2), range(N+1)):
            price = sum(2**(b*dim(U)) for U, h in sub.items() if h <= b and dim(U) <= d)
            T = sum(c for U, c in lists(A, b).items() if dim(U) <= d)
            assert T <= price <= 4*T
            a = [2**((b-g)*d) * sum(F[g][s] for s in range(d-g+1))
                 for g in range(min(b, d)+1)]
            assert max(a) <= T and price <= 4*sum(a)
            budgets += 1
    print(f"{total} binary modules ({nonsquare} with nonzero radical square), "
          f"{budgets} budgets and {total*(N+1)} whole padded histograms")


def product_spaces():
    """Y has dimension two. Check the incidence sum and the cost of
    forgetting a containing line on all joint column spaces of triples.
    """
    spaces = binary_subspaces(6)
    grade = 0b010101
    lines = [frozenset((0, i)) for i in range(1, 4)]
    triples = [frozenset((v & 3, (v >> 2) & 3, v >> 4)) for v in range(64)]
    tests = 0
    for U in spaces:
        first = {v for v in U if v & ~grade == 0}
        other = {v & ~grade for v in U}
        graded = {a ^ b for a, b in product(first, other)}
        x = dim(U)
        assert len(U) == len(graded)
        for g in range(1, 13):
            def count(V):
                return sum(sum(triples[v] <= L for v in V)**g for L in lines)
            I, Z = count(U), count(graded)
            assert I <= Z
            # The zero list was counted once on each of three lines.
            assert I-2 <= Z-2 <= 2**(x*g)
            if g <= 2:
                brute = sum(len(set.union({0}, *(set(triples[v]) for v in vs))) <= 2
                            for vs in product(U, repeat=g))
                assert brute == I-2
            tests += 1
    print(f"{len(spaces)} joint column spaces, {tests} ordinary incidence checks")


@cache
def subspaces(d):
    return tuple(map(frozenset, binary_subspaces(d)))


def flags():
    """Take every affine binary space of 2 by 2 matrices, including shifts.
    Check the exact two-mark expectation inequalities before using Markov.
    Include non-coordinate kernel marks for rank-deficient successes.
    """
    def dot(v, w):
        return (v & w).bit_count() % 2

    R, D, rank = {}, {}, {}
    for x in range(16):
        a, b = x & 3, x >> 2
        R[x] = frozenset(v for v in range(4) if not (dot(v, a) or dot(v, b)))
        D[x] = frozenset(v for v in range(4) if (a*(v & 1)) == (b*(v >> 1)))
        assert len(R[x]) == len(D[x])
        rank[x] = 2-dim(R[x])

    @cache
    def marks(K, h, j):
        chosen = next(A for A in subspaces(2) if dim(A) == 2-h and A <= K)
        return tuple(A for A in subspaces(2) if dim(A) == j and A <= chosen)

    tests = 0
    for E in subspaces(4):
        cosets = {frozenset(x ^ v for x in E) for v in range(16)}
        for Z in cosets:
            for h in range(2):
                good = [x for x in Z if rank[x] <= h]
                if not good:
                    continue
                for j, l in product(range(3-h), repeat=2):
                    pairs = Counter((A, B) for x in good for A in marks(R[x], h, j)
                                    for B in marks(D[x], h, l))
                    divisor = gaussian(2, 2-h, j)*gaussian(2, 2-h, l)
                    assert sum(pairs.values()) == len(good)*divisor
                    for u, w in product(range(3-h), range(h+1)):
                        bands = inverse = Fraction()
                        for (A, B), weight in pairs.items():
                            cell = [x for x in E if A <= R[x] and B <= D[x]]
                            assert weight <= len(cell)
                            term = Fraction(weight, len(cell))
                            inverse += term
                            bands += term * sum(h-w <= rank[x] <= h+u for x in cell)
                        raw = sum(gaussian(2, 2-rank[x], j)*gaussian(2, 2-rank[x], l)
                                  for x in E if h-w <= rank[x] <= h+u)
                        assert bands <= raw
                        assert raw <= 16 * 2**((j+l)*w) * divisor * sum(
                            rank[x] <= h+u for x in E)
                        assert inverse <= gaussian(2, 2, j)*gaussian(2, 2, l)
                        tests += 1
    print(f"{tests} two-mark expectation checks over all binary 2 by 2 cosets")


if __name__ == "__main__":
    modules_and_lists()
    product_spaces()
    flags()
