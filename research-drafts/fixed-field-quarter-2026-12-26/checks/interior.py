#!/usr/bin/env python3
"""Finite checks for pencil compression, Smith penalties, and boundary flags."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import comb

from common_power import add
from comparison import coordinates
from contact import polynomial_product, smith_lengths
from pressure import Field, gaussian


@cache
def homogeneous(variables, degree):
    if variables == 1:
        return ((degree,),)
    return tuple((i, *tail) for i in range(degree+1)
                 for tail in homogeneous(variables-1, degree-i))


def generic_rank(field, coefficients):
    """Check minors as polynomials, rather than evaluating on the small field."""
    size = len(coefficients[0])
    axes = coordinates(len(coefficients))
    zero = (0,) * len(axes)
    entries = tuple(tuple({axis: matrix[i][j] for axis, matrix in zip(axes, coefficients, strict=True)
                           if matrix[i][j]} for j in range(size)) for i in range(size))
    for k in range(size, 0, -1):
        for rows, cols in product(combinations(range(size), k), repeat=2):
            determinant = {}
            for order in permutations(range(k)):
                parity = sum(order[i] > order[j] for i in range(k) for j in range(i+1, k)) % 2
                term = {zero: 1}
                for i, j in zip(rows, order, strict=True):
                    term = polynomial_product(field, term, entries[i][cols[j]])
                for exponent, value in term.items():
                    coefficient = field.neg[value] if parity else value
                    determinant[exponent] = field.add[determinant.get(exponent, 0)][coefficient]
            if any(determinant.values()):
                return k
    return 0


def pencil_kernel(field, a, b, depth):
    """The polynomial kernel through fixed degree, by a block coefficient system."""
    size = len(a)
    left, right = tuple(zip(*a)), tuple(zip(*b))
    zero = (0,) * size
    columns = tuple(zero * i + first + second + zero * (depth-i)
                    for i in range(depth+1) for first, second in zip(left, right, strict=True))
    return field.kernel(columns, coordinates(size * (depth+1)))


def check_compression(field, a, b):
    size = len(a)
    k = generic_rank(field, (a, b))
    kernel = pencil_kernel(field, a, b, size)
    support = field.rref(row[i:i+size] for row in kernel for i in range(0, len(row), size))
    aw, bw = (field.rref(field.span_vector(row, tuple(zip(*matrix)), size) for row in support)
              for matrix in (a, b))
    assert aw == bw and len(support) - len(aw) == size - k
    return k, len(support), len(aw)


def plus_matrix(field, a, b):
    return tuple(field.axpy(x, 1, y) for x, y in zip(a, b, strict=True))


def cross_product(field, a, b, s):
    return tuple(field.span_vector(row[:s], tuple(first[s:] for first in b[:s]), len(a)-s) for row in a[s:])


def check_mixed(field, a, b, c):
    size = len(a)
    s = len(field.rref(a))
    assert a == tuple(tuple(int(i == j and i < s) for j in range(size)) for i in range(size))
    k = generic_rank(field, (a, b, c))
    xi = k-s
    for d in (b, c, plus_matrix(field, b, c)):
        constant = tuple(row[s:] for row in d[s:])
        first = cross_product(field, d, d, s)
        assert len(field.rref(constant)) <= xi and len(field.rref(first)) <= 2*xi
        zero = (0,) * (size-s)
        residual = tuple(row + zero for row in constant) + tuple(
            tuple(field.neg[x] for x in contraction) + row for contraction, row in zip(first, constant, strict=True))
        # The rank on degree <3 jets of the original pencil includes the
        # invertible s-square summand and its residual Schur block.
        zero = (0,) * size
        actual = (tuple(row + zero + zero for row in a)
                  + tuple(x + y + zero for x, y in zip(d, a, strict=True))
                  + tuple(zero + x + y for x, y in zip(d, a, strict=True)))
        assert len(field.rref(actual)) == 3*s + len(field.rref(residual))
    first, second = cross_product(field, b, c, s), cross_product(field, c, b, s)
    mixed = len(field.rref(plus_matrix(field, first, second)))
    assert mixed <= 6*xi
    return k, mixed, bool(len(field.rref(first)) and len(field.rref(second)))


def pencil_checks():
    counts = Counter()
    for q in (2, 3, 4):
        field = Field(q)
        small = tuple(product(tuple(product(field.values, repeat=2)), repeat=2))
        for s in range(3):
            a = tuple(tuple(int(i == j and i < s) for j in range(2)) for i in range(2))
            profile = Counter()
            for b in small:
                k, support, image = check_compression(field, a, b)
                profile[k] += 1
                counts["compressed pencils"] += 1
                counts["nonconstant kernel supports"] += support > 2-k
            for threshold in range(s, 3):
                u, xi = 2-threshold, threshold-s
                witness_count = 0
                for l, alpha in product(range(threshold+1), range(s+1)):
                    if not 0 <= l-alpha <= xi or alpha > l:
                        continue
                    kernel = l+u-alpha
                    if not 0 <= kernel <= 2-s:
                        continue
                    choices = (gaussian(q, 2-s, kernel)*gaussian(q, s, alpha)
                               * q**(alpha*(2-s-kernel))*gaussian(q, 2-alpha, l-alpha))
                    witness_count += choices*q**(4-(l+u)*(2-l))
                assert sum(count for k, count in profile.items() if k <= threshold) <= witness_count
                counts["compression counts"] += 1
        a = ((1, 0), (0, 0))
        # All binary and ternary 2-square triples with this fixed A.
        if q <= 3:
            for b, c in product(small, repeat=2):
                _, mixed, _ = check_mixed(field, a, b, c)
                counts["mixed Schur tests"] += 1
                counts["nonzero mixed terms"] += bool(mixed)
        a = ((1, 0, 0), (0, 1, 0), (0, 0, 0))
        b = ((0, 0, 1), (0, 0, 0), (0, 1, 0))
        c = ((0, 0, 0), (0, 0, 1), (field.neg[1], 0, 0))
        # This is an alternating pencil up to a row swap. Both supports
        # are full, and its two nonzero cross-products cancel.
        assert check_mixed(field, a, b, c) == (2, 0, True)
        assert len(field.rref((*a, *b, *c))) == len(field.rref((*zip(*a), *zip(*b), *zip(*c)))) == 3
        assert check_compression(field, a, ((0, 1, 0), (0, 0, 1), (0, 0, 0))) == (2, 3, 2)
        counts["full-support cancellation examples"] += 1
    print(f"Pencil compression and mixed Schur tests: {dict(counts)}")


def smith_checks():
    counts = Counter()
    for dimension, degree in product(range(3, 6), range(7)):
        terms = homogeneous(dimension, degree)
        unused = [term for term in terms if any(term[3:]) or (term[1] and term[2])]
        assert len(unused) == comb(degree+dimension-1, dimension-1) - 2*degree - 1
        counts["unused coefficient profiles"] += 1
    field = Field(2)
    x, y, z = coordinates(3)
    for degree in (2, 3):
        unused = tuple(term for term in homogeneous(3, degree) if term[1] and term[2])
        choices = tuple({term: value for term, value in zip(unused, values, strict=True) if value}
                        for values in product(field.values, repeat=len(unused)))
        term = (degree, 0, 0)
        for a, b, c in product(choices, repeat=3):
            matching = 0
            for d in choices:
                lengths = smith_lengths(field, ({term: 1} | a, b, c, d))
                assert sum(min(i, degree) for i in lengths) == 2*degree
                assert sum(min(i, degree+1) for i in lengths) == 2*degree + 2 - sum(i == degree for i in lengths)
                matching += lengths[1] > degree
                counts["Smith completions"] += 1
            # For the planted first pivot at x^degree there is at most
            # one possible missing form, not one choice per evaluation.
            assert matching <= 1
            counts["nonempty residual fibers"] += matching
    print(f"Higher Smith coefficients: {dict(counts)}")


def support_split_checks():
    stats = Counter()
    for q in (2, 3):
        field = Field(q)
        # Phi(v⊗z)=v and Phi(v⊗p)=Bv. The support of its relation
        # kernel projects onto p and drops to one dimension precisely
        # when B acts by a scalar on all three coordinates.
        for flat in product(field.values, repeat=9):
            matrix = tuple(flat[i:i+3] for i in (0, 3, 6))
            columns = tuple(value for axis, column in zip(coordinates(3), zip(*matrix), strict=True)
                            for value in (axis, column))
            relations = field.kernel(columns, coordinates(6))
            support = field.rref(row[i:i+2] for row in relations for i in (0, 2, 4))
            scalar = any(matrix == tuple(tuple(value*entry for entry in row) for row in coordinates(3))
                         for value in field.values)
            assert len(relations) == 3 and len(support) == (1 if scalar else 2)
            stats["support splits"] += 1
            stats["scalar supports"] += scalar
    print(f"Scalar versus nonscalar relation supports: {dict(stats)}")


def move(term, axis, step):
    return tuple(value + step * (i == axis) for i, value in enumerate(term))


def boundary_flag_checks():
    # Ideals are upward monomial sets in a common finite box of degrees.
    depth = 7
    terms = frozenset(term for d in range(depth+1) for term in homogeneous(3, d))
    whole = {d: frozenset(term for term in terms if sum(term) >= d) for d in range(depth+1)}

    def radical(ideal):
        return frozenset(move(term, i, 1) for term in ideal if sum(term) < depth for i in range(3))

    def colon(ideal):
        return frozenset(term for term in terms
                         if all(move(term, i, 1) in ideal or sum(term) == depth for i in range(3)))

    def mg(ideal):
        return len(ideal - radical(ideal))

    def socle(ideal):
        return len(colon(ideal) - ideal)

    def contraction(shape):
        return frozenset(move(term, i, -1) for term in shape for i in range(3) if term[i])

    counts = Counter()
    for chosen in combinations(homogeneous(3, 2), 2):
        endpoint = whole[2]
        l = whole[3] | frozenset(chosen)
        j = radical(l)
        if colon(j) != l or colon(l) != endpoint:
            continue
        for term in set(l - j):
            middle = j | {term}
            if colon(middle) != l:
                continue
            assert radical(radical(endpoint)) <= j <= middle <= l <= endpoint
            shadow = frozenset(chosen)
            for d in range(3):
                assert mg(l) == len(shadow) + mg(whole[3+d]) - len(radical(shadow))
                shadow, l = radical(shadow), radical(l)
            l = colon(j)
            counts["colon-oriented flags"] += 1
    endpoint = whole[4]
    for excluded in combinations(homogeneous(3, 3), 3):
        j = whole[3] - set(excluded)
        if radical(j) != endpoint:
            continue
        l = colon(j)
        for term in sorted(l - j):
            middle = j | {term}
            if colon(middle) != l or not radical(middle) <= middle:
                continue
            assert endpoint <= j <= middle <= l <= colon(colon(endpoint))
            dual_layer = frozenset(excluded)
            base = frozenset(term for term in terms if sum(term) < 3)
            for d in range(3):
                assert socle(j) == len(dual_layer) + len({term for term in base if sum(term) == 2-d}) - len(contraction(dual_layer))
                j, dual_layer = colon(j), contraction(dual_layer)
            j = whole[3] - set(excluded)
            counts["radical-oriented flags"] += 1
    assert all(counts.values()) and len(counts) == 2
    print(f"Exact monomial two-step flags and higher layers: {dict(counts)}")


if __name__ == "__main__":
    pencil_checks()
    smith_checks()
    support_split_checks()
    boundary_flag_checks()
