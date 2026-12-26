#!/usr/bin/env python3
"""Finite checks for the two lengths, translated Hankel blocks and Hall exchanges.

Run with leancap-run python3 -B checks/components.py in research/local-algebras.
We reuse the independent binary ideal enumerator from kernel_flags. The
cutoff is degree 6, so products by up to three variables on ideals of
colength <=4 are computed exactly. Tests of the incidence matrices need
the ideals of colength <=5 and products by one variable. No asymptotic
conclusion is inferred from these tests.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, islice, product
from math import comb, prod

from kernel_flags import Truncation, check, linear_span, pivot, reduce, rref

R = Truncation(6)
W = len(R.units)


@cache
def times_m(ideal):
    return rref(R.multiply(v, x) for v in ideal for x in R.moves)


@cache
def quotient(ideal):
    return R.quotient_basis(ideal, W)


@cache
def socle(ideal):
    return tuple(v for v in linear_span(quotient(ideal))[1:]
                 if all(not reduce(ideal, R.multiply(v, x)) for x in R.moves))


def s(ideal):
    dimension = len(socle(ideal)).bit_length()
    check(len(socle(ideal)) == (1 << dimension) - 1, "socle dimension")
    return dimension


def g(ideal):
    return len(ideal) - len(times_m(ideal))


@cache
def direct(ideal, h):
    """Enumerate annihilated elements and multiply the ideal itself."""
    space = linear_span(quotient(ideal))
    killed = {0}
    multiple = ideal
    for _ in range(h):
        killed = {v for v in space if all(reduce(ideal, R.multiply(v, x)) in killed
                                          for x in R.moves)}
        multiple = times_m(multiple)
    length = len(killed).bit_length() - 1
    check(1 << length == len(killed), "annihilator")
    return length, len(ideal) - len(multiple)


def hankel(ideal):
    """Take all n coordinate outputs, using every right translate of degree < n."""
    n = W - len(ideal)
    reps = quotient(ideal)
    monomials = [i for i, a in enumerate(R.terms) if sum(a) < n]
    # Columns indexed by input monomials. Row (m,j) evaluates the jth
    # coefficient in the quotient after multiplying by the monomial m.
    columns = {}
    for i in monomials:
        column = 0
        for k in monomials:
            a = tuple(x + y for x, y in zip(R.terms[i], R.terms[k]))
            residue = reduce(ideal, 1 << R.terms.index(a))
            for j, v in enumerate(reps):
                if residue & v:
                    column |= 1 << (k * n + j)
        columns[R.terms[i]] = column
    check(len(rref(columns.values())) == n, "array rank")
    return columns


def plus(a, b):
    return tuple(x + y for x, y in zip(a, b))


def hankel_pair(columns, n, h):
    """Assemble the two block matrices from array entries alone."""
    moves = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    layer = [a for a in R.terms if sum(a) == h]
    spacing = W * n
    stack = (sum(columns.get(plus(a, m), 0) << (j * spacing)
                 for j, m in enumerate(layer)) for a in columns)
    s_h = n - len(rref(stack))
    copies = defaultdict(list)
    for j, m in enumerate(layer):
        for move in moves:
            copies[plus(m, move)].append((j, move))
    exchanges = []
    for block in copies.values():
        for (i, x), (j, y) in combinations(block, 2):
            exchanges.extend((columns.get(plus(a, x), 0) << (i * spacing)) ^
                             (columns.get(plus(a, y), 0) << (j * spacing))
                             for a in columns)
    g_h = comb(h + 2, 3) + (len(layer) - 1) * n - len(rref(exchanges))
    return s_h, g_h


def lengths(levels):
    count = pairs = ranks = 0
    for n in range(1, 5):
        arrays = {i: hankel(i) for i in levels[n]}
        for ideal, array in arrays.items():
            for h in range(1, 4):
                check(hankel_pair(array, n, h) == direct(ideal, h), "block ranks", n, h)
                count += 1
        for i, j in combinations(levels[n], 2):
            rho = len(rref(reduce(i, v) for v in j))
            distance = len(rref(column ^ arrays[j][a] for a, column in arrays[i].items()))
            check(rho <= distance, "kernel distance", n, rho, distance)
            for h in range(1, 4):
                x, y = direct(i, h)
                a, b = direct(j, h)
                check(max(abs(x - a), abs(y - b)) <= comb(h+2, 2)*rho, "local move")
                check(abs(x - a) <= distance, "rank move")
                pairs += 1
            ranks += 1
    print(f"{count} translated block pairs, {pairs} depth comparisons on {ranks} ideal pairs")


@cache
def binomial(n, k):
    if k < 0 or k > n:
        return 0
    return prod(2**n - 2**i for i in range(k)) // prod(2**k - 2**i for i in range(k))


@cache
def perp(ideal):
    """Orthogonal complement in the truncated coefficient space."""
    return tuple(v | sum(pivot(row) for row in ideal if v & row) for v in quotient(ideal))


def contains(larger, smaller):
    return all(not reduce(larger, v) for v in smaller)


def parents(m, t):
    if not t:
        yield m
        return
    # Span t independent lines, then remove duplicates. For t=4 in
    # the tests this can occur only when the socle has dimension >=4.
    if s(m) < t:
        return
    for basis in {rref(vs) for vs in combinations(socle(m), t)}:
        if len(basis) == t:
            yield rref(m + basis)


def grams(levels, n, t):
    """Count ordered pairs via common children and common parents separately."""
    down = Counter()
    for k in levels[n+t]:
        down.update(product(tuple(parents(k, t)), repeat=2))
    by_parent = defaultdict(list)
    for i in levels[n]:
        for p in parents(i, t):
            by_parent[p].append(i)
    up = Counter()
    for children in by_parent.values():
        up.update(product(children, repeat=2))
    return down, up


def flags(levels, n, t, l, marked):
    """Sum over the two endpoints of a semisimple interval."""
    total = 0
    for a in range(min(t, l, n) + 1):
        for m in levels[n+a]:
            for p in parents(m, 2*a):
                w = binomial(s(p), 1) if marked else 1
                total += (w * 2**(a*a) * binomial(2*a, a) *
                          binomial(g(p) - 2*a, t-a) * binomial(s(m) - 2*a, l-a))
    return total


def exchanges(levels):
    entries = traces = off = 0
    for n in (1, 2, 3):
        sizes = range(1, min(2, n)+1)
        gram = {t: grams(levels, n, t) for t in sizes}
        totals = Counter()
        for i, j in product(levels[n], repeat=2):
            p = rref(i + j)
            m = rref(perp(rref(perp(i) + perp(j))))
            a = len(p) - len(i)
            check(len(i) - len(m) == a, "intersection")
            valid = contains(m, times_m(p))
            for t, (down, up) in gram.items():
                x = binomial(g(p) - 2*a, t-a) if valid else 0
                y = binomial(s(m) - 2*a, t-a) if valid else 0
                check((down[i, j], up[i, j]) == (x, y), "Gram", n, a, t)
                if t == 1:
                    check(x-y == (2**g(i) - 2**s(i) if i == j else 0), "commutator")
                entries += 2
                off += int(a > 0 and x != y)
                for l in sizes:
                    for marked in (False, True):
                        weight = binomial(s(p), 1) if marked else 1
                        totals[t, l, marked] += down[i, j]*gram[l][1][j, i]*weight
        for key, total in totals.items():
            check(total == flags(levels, n, *key), "trace", n, key, total)
            traces += 1
    print(f"{entries} Gram entries, {traces} ordinary or marked trace sums, "
          f"{off} off-diagonal discrepancies at higher steps")


def profiles():
    cases = 0
    for h in range(2, 21):
        d = comb(h+2, 2)
        for t in [Fraction(i, 240) for i in range(61)] + [Fraction(1, d)]:
            c = Fraction(1, 2)-t
            u = 2*c-Fraction(1, 2)
            high = c + 1-t + h-2
            low = c + sum(min(1, comb(j+2, 2)*t) + max(0, 1-comb(j+3, 2)*t)
                          for j in range(1, h))
            check(high == h-1+u and low == h-1-u+max(0, 1-d*t), "telescope")
            check(high >= low and high+low >= 2*(h-1), "edge")
            if d*t >= 1:
                check(high-low == 4*c-1, "rank threshold")
            if c == Fraction(3, 8) and h == 2:
                check((high-low)/d == Fraction(1, 24), "kernel threshold")
            cases += 1
    print(f"{cases} rational depth and profile checks")


if __name__ == "__main__":
    levels = {0: {R.units}, **dict(islice(R.ideals(), 5))}
    print("Binary ideals by colength:", [len(levels[n]) for n in range(6)])
    profiles()
    lengths(levels)
    exchanges(levels)
