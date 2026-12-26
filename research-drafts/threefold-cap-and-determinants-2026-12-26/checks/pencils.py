#!/usr/bin/env python3
"""Exact finite checks of normalized determinantal pencils over power series."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from random import Random


@lru_cache(maxsize=None)
def signed_permutations(size):
    return tuple(
        (p, (-1)**sum(p[i] > p[j] for i, j in combinations(range(size), 2)))
        for p in permutations(range(size))
    )


def add_scaled(total, extra, factor, q):
    for degree, value in extra.items():
        coefficient = (total.get(degree, 0)+factor*value) % q
        if coefficient:
            total[degree] = coefficient
        elif degree in total:
            del total[degree]


def multiply(left, right, q, height):
    total = {}
    for i, a in left.items():
        for j, b in right.items():
            if i+j < height:
                total[i+j] = (total.get(i+j, 0)+a*b) % q
    return {degree: value for degree, value in total.items() if value}


def matmul(left, right, q, height):
    size = len(left)
    result = [[{} for _ in range(size)] for _ in range(size)]
    for i, j, k in product(range(size), repeat=3):
        add_scaled(result[i][j], multiply(left[i][k], right[k][j], q, height), 1, q)
    return result


def diagonal(entries):
    return [[{entries[i]: 1} if i == j else {} for j in range(len(entries))] for i in range(len(entries))]


def direct_pencil(lam, mus, factors, q, height):
    """Use the full permutation determinant, retaining both t and u degrees."""
    matrix = factors[0]
    for mu, factor in zip(mus, factors[1:], strict=True):
        matrix = matmul(matmul(matrix, diagonal(mu), q, height), factor, q, height)
    size = len(lam)
    coefficients = [{} for _ in range(size+1)]
    for permutation, sign in signed_permutations(size):
        terms = [{0: 1}]
        for row, column in enumerate(permutation):
            extension = [{} for _ in range(len(terms)+1)]
            for degree, term in enumerate(terms):
                if row == column:
                    add_scaled(extension[degree], multiply(term, {lam[row]: 1}, q, height), 1, q)
                add_scaled(extension[degree+1], multiply(term, matrix[row][column], q, height), 1, q)
            terms = extension
        for degree, term in enumerate(terms):
            add_scaled(coefficients[degree], term, sign, q)
    return coefficients


def minor(matrix, rows, columns, q, height):
    result = {}
    for permutation, sign in signed_permutations(len(rows)):
        term = {0: 1}
        for row, column in zip(rows, permutation, strict=True):
            term = multiply(term, matrix[row][columns[column]], q, height)
        add_scaled(result, term, sign, q)
    return result


def shift(lam, mus, degree):
    return sum(lam[degree:])+sum(sum(mu[:degree]) for mu in mus)


def normalized_cauchy_binet(lam, mus, factors, degree, q, length):
    size = len(lam)
    subsets = tuple(combinations(range(size), degree))
    minors = tuple({(a, b): minor(matrix, a, b, q, length) for a, b in product(subsets, repeat=2)}
                   for matrix in factors)
    offset = shift(lam, mus, degree)
    result = {}
    for outer in subsets:
        complement = sum(value for i, value in enumerate(lam) if i not in outer)
        for interior in product(subsets, repeat=len(mus)):
            exponent = complement+sum(sum(mu[i] for i in selected) for mu, selected in zip(mus, interior, strict=True))
            assert exponent >= offset
            extra = exponent-offset
            if extra >= length:
                continue
            path = (outer, *interior, outer)
            term = {extra: 1}
            for table, pair in zip(minors, zip(path, path[1:]), strict=True):
                term = multiply(term, table[pair], q, length)
            add_scaled(result, term, 1, q)
    return result


def truncate_normalized(raw, offset, length):
    assert all(degree >= offset for degree in raw)
    return {degree-offset: value for degree, value in raw.items() if degree < offset+length}


def random_invertible(size, q, length, random):
    indices = tuple(range(size))
    while True:
        matrix = [[{0: a} if (a := random.randrange(q)) else {} for _ in indices] for _ in indices]
        if minor(matrix, indices, indices, q, 1):
            break
    for row in matrix:
        for entry in row:
            for degree in range(1, length):
                if value := random.randrange(q):
                    entry[degree] = value
    return matrix


def numeric_cases():
    random = Random(81)
    checks = Counter()
    for size in range(1, 5):
        shapes = tuple(combinations_with_replacement(range(3), size))
        for links in (1, 2, 3):
            cases = product(shapes, repeat=2) if links == 1 and size <= 3 else (
                tuple(random.choice(shapes) for _ in range(links+1)) for _ in range(20))
            for case in cases:
                lam, *mus = case
                lam = lam[::-1]
                for q, length in ((2, 2), (3, 3)):
                    factors = [random_invertible(size, q, length, random) for _ in range(links+1)]
                    height = length+max(shift(lam, mus, j) for j in range(size+1))
                    direct = direct_pencil(lam, mus, factors, q, height)
                    for j, coefficient in enumerate(direct):
                        actual = truncate_normalized(coefficient, shift(lam, mus, j), length)
                        assert actual == normalized_cauchy_binet(lam, mus, factors, j, q, length)
                        checks[links] += 1
    print(f"Normalized coefficients by number of diagonal factors: {dict(checks)}")


def term_weight(rows, cols, permutation, size):
    return sum(size*size+1-(i+1)*(cols[j]+1) for i, j in zip(rows, permutation, strict=True))


def leading_minor_checks():
    checks = Counter()
    for size in range(1, 8):
        occupied = set()
        for j in range(1, size+1):
            best = None
            winning = None
            multiplicity = 0
            candidates = tuple(combinations(range(size), j))
            for rows, cols in product(candidates, repeat=2):
                for perm, _ in signed_permutations(j):
                    score = term_weight(rows, cols, perm, size)
                    if best is None or score > best:
                        best, winning, multiplicity = score, (rows, cols, perm), 1
                    elif score == best:
                        multiplicity += 1
                    checks["weighted minor terms"] += 1
            initial = tuple(range(j))
            reverse = initial[::-1]
            assert multiplicity == 1 and winning == (initial, initial, reverse)
            antidiagonal = set(zip(initial, reverse, strict=True))
            assert occupied.isdisjoint(antidiagonal)
            occupied.update(antidiagonal)
            checks["disjoint leading supports"] += 1
    print(f"Leading minor weights: {dict(checks)}")


def companion_checks():
    checks = Counter()
    random = Random(30)
    for size, links, q, length in product(range(1, 6), (1, 2, 3), (2, 3, 5), (1, 2, 4)):
        identity = diagonal((0,)*size)
        for sample in range(5):
            # Include zero target jets in every interior coordinate, and
            # prescribe arbitrary jets for the unit leading coefficient.
            targets = [{} for _ in range(size)]
            for i, degree in product(range(size), range(length)):
                if sample or i == size-1:
                    if value := random.randrange(q):
                        targets[i][degree] = value
            targets[-1][0] = random.randrange(1, q)
            companion = [[{} for _ in range(size)] for _ in range(size)]
            companion[0] = targets
            for i in range(1, size):
                companion[i][i-1] = {0: 1}
            lam = tuple(sorted((random.randrange(5) for _ in range(size)), reverse=True))
            mus = tuple(tuple(sorted(random.randrange(5) for _ in range(size))) for _ in range(links))
            height = length+max(shift(lam, mus, j) for j in range(size+1))
            direct = direct_pencil(lam, mus, (identity,)*links+(companion,), q, height)
            for j in range(1, size+1):
                actual = truncate_normalized(direct[j], shift(lam, mus, j), length)
                expected = {degree: ((-1)**(j-1)*value) % q for degree, value in targets[j-1].items()}
                assert expected == actual
                checks[links] += 1
            assert direct[size][shift(lam, mus, size)] != 0
    print(f"Companion recovery by number of diagonal factors: {dict(checks)}")


def valuation_checks():
    checks = 0
    for q, length in product((2, 3), range(1, 5)):
        elements = tuple({i: a for i, a in enumerate(coefficients) if a}
                         for coefficients in product(range(q), repeat=length))
        representatives = tuple({v: 1} if v < length else {} for v in range(length+1))
        distribution = Counter({0: 1})
        for factor_count in range(1, 9):
            extended = Counter()
            for (valuation, count), element in product(distribution.items(), elements):
                output = multiply(representatives[valuation], element, q, length)
                extended[min(output, default=length)] += count
            distribution = extended
            for order in range(1, length+1):
                by_valuation = 0
                for cuts in combinations(range(order+factor_count-1), factor_count-1):
                    bars = (-1, *cuts, order+factor_count-1)
                    thresholds = tuple(b-a-1 for a, b in zip(bars, bars[1:]))
                    assert sum(thresholds) == order
                    # Assign each vanishing product to the first factor
                    # whose cumulative valuation reaches the threshold.
                    pivot = max(i for i, t in enumerate(thresholds) if t)
                    by_valuation += prod_valuation_count(thresholds, pivot, q, length)
                assert sum(distribution[v] for v in range(order, length+1)) == by_valuation
                checks += 1
    print(f"Truncated product counts by valuation: {checks}")


def prod_valuation_count(thresholds, pivot, q, length):
    # The earlier factors have their specified exact valuation; at the
    # pivot only a lower bound is imposed and later factors are free.
    return (q-1)**pivot*q**(length*len(thresholds)-sum(thresholds)-pivot)


if __name__ == "__main__":
    numeric_cases()
    leading_minor_checks()
    companion_checks()
    valuation_checks()
