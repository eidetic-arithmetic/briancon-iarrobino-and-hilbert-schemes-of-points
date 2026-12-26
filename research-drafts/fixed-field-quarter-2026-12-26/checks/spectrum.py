#!/usr/bin/env python3
"""Exact finite checks of the line weights, matrix contact, and Hankel construction."""

from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb

from common_power import add, monomials
from comparison import coordinates
from pressure import Field


def length(degree, variables):
    return comb(degree + variables - 1, variables) if degree > 0 else 0


@cache
def weights(variables, cap, h):
    return sum((comb(j + variables - 3, variables - 3) - (j == 1)) * max(0, h - j * cap)
               for j in range(1, h + 1))


@cache
def potential(variables, cap, h):
    return sum(weights(variables, cap, i) for i in range(h))


def weight_checks():
    types = 0
    for variables in range(3, 8):
        for cap in range(1, 5):
            for factors in combinations_with_replacement(range(7), cap):
                h = sum(factors)
                direct = sum(length(n, variables - 1) - length(n, 2) + length(n - 2, 2)
                             for n in factors)
                assert direct >= weights(variables, cap, h)
                if max(factors) - min(factors) <= 1:
                    assert direct == weights(variables, cap, h)
                types += 1
            for a in range(9):
                p = a*a + potential(variables, cap, a)
                size = 2*a + 1 + weights(variables, cap, a)
                for other in range(size + 1):
                    assert size*other - other*other - potential(variables, cap, other) <= size*a - p
                assert length(a, variables) >= a*a + potential(variables, 1, a)
    print(f"Line weights and discrete contact optimization: {types} Smith types")


def homogeneous(variables, degree):
    if variables == 1:
        return ((degree,),)
    return tuple((i, *tail) for i in range(degree + 1)
                 for tail in homogeneous(variables - 1, degree - i))


def homogeneous_checks():
    tested = strict = 0
    for q, variables, cutoff, shape in product((2, 3), (2, 3, 4), (2, 3, 4), ("fat", "cut")):
        field = Field(q)
        if shape == "fat":
            terms = tuple(term for d in range(cutoff) for term in homogeneous(variables, d))
        else:
            terms = tuple(term for d in range(cutoff + 1) for term in homogeneous(variables, d)
                          if max(term) < cutoff)
        basis = {term: i for i, term in enumerate(terms)}
        for d in (1, 2):
            powers = homogeneous(variables, d)
            for j, left in enumerate(powers):
                for right in (None, *powers[j+1:]):
                    rows = []
                    for term in terms:
                        row = [0] * len(terms)
                        for shift in (left, right):
                            if shift is not None and (image := basis.get(add(term, shift))) is not None:
                                row[image] = 1
                        if any(row):
                            rows.append(tuple(row))
                    rank = len(field.rref(rows))
                    bound = length(cutoff - d, variables)
                    assert rank >= bound and (shape != "fat" or rank == bound)
                    tested += 1
                    strict += rank > bound
    assert strict
    print(f"Homogeneous multiplication: {tested} maps, {strict} strict rank inequalities")


def pencil_rank(slices):
    """Generic rank of a binary 2-by-2 pencil, using determinant coefficients."""
    for i, (a, b, c, d) in enumerate(slices):
        if (a*d + b*c) % 2:
            return 2
        for e, f, g, h in slices[:i]:
            if (a*h + e*d + b*g + f*c) % 2:
                return 2
    return int(any(any(matrix) for matrix in slices))


def contact_checks():
    field = Field(2)
    matrices = tuple(product(field.values, repeat=4))
    for variables in (3, 4):
        profile = Counter(pencil_rank(slices) for slices in product(matrices, repeat=variables))
        # A space of singular 2-by-2 matrices has common kernel or image.
        # Each choice is one of three lines. Subtract rank-one nonzero
        # tuples counted in both families, and put back the all-zero tuple.
        singular = 6*(4**variables - 1) - 9*(2**variables - 1) + 1
        assert profile == {0: 1, 1: singular - 1, 2: 16**variables - singular}
        constant = Counter(len(field.rref((m[:2], m[2:]))) for m in matrices)
        generic_contact = Counter()
        codimensions = {}
        for rank, cardinality in constant.items():
            corank = 2 - rank
            if corank == 0:
                reduced_counts = {0: 1}
                reduced_codims = {0: 0}
            elif corank == 1:
                reduced_counts = {0: 2**variables - 1, 1: 1}
                reduced_codims = {0: 0, 1: variables}
            else:
                reduced_counts = {2 - i: count for i, count in profile.items()}
                reduced_codims = {0: 0, 1: 2*variables - 1, 2: 4*variables}
            for nullity, count in reduced_counts.items():
                a = corank + nullity
                generic_contact[a] += cardinality * count * 2**(variables*(4 - corank**2))
                codimension = corank**2 + reduced_codims[nullity]
                codimensions[a] = min(codimensions.get(a, codimension), codimension)
        assert sum(generic_contact.values()) == 16**(variables + 1)
        assert all(codim >= a*a + potential(variables, 2, a) for a, codim in codimensions.items())
        print(f"F2, {variables} variables, 2x2 matrices modulo m²: "
              f"counts {dict(sorted(generic_contact.items()))}, codimensions {dict(sorted(codimensions.items()))}")


def terms_for(width, degree, tail):
    return tuple((term, i) for term in monomials(degree + 1) for i in range(width)) + tuple(
        ((0, 0, power), 0) for power in range(degree + 1, degree + tail + 1))


def check_compressed(q, inputs, outputs, tail):
    field = Field(q)
    degree = 1
    free = tuple((term, i, j) for term in monomials(degree + 1)
                 for i in range(inputs) for j in range(outputs))
    left, right = terms_for(inputs, degree, tail), terms_for(outputs, degree, tail)
    domain = coordinates(len(left))
    left_index = {term: index for index, term in enumerate(left)}
    ranks = (min(inputs, 3*outputs), min(3*inputs, outputs))
    expected_rank = sum(ranks) + tail
    fibers = Counter()
    for values in product(field.values, repeat=len(free)):
        entries = dict(zip(free, values, strict=True))
        entries[(0, 0, degree + tail), 0, 0] = 1
        hankel = tuple(tuple(entries.get((add(a, b), i, j), 0) for b, j in right) for a, i in left)
        block_ranks = []
        for d in (0, 1):
            rows = tuple(row for row, (term, i) in enumerate(left)
                         if sum(term) == d and (term != (0, 0, d) or i != 0))
            cols = tuple(col for col, (term, j) in enumerate(right)
                         if sum(term) == 1-d and (term != (0, 0, 1-d) or j != 0))
            block_ranks.append(len(field.rref(tuple(hankel[i][j] for j in cols) for i in rows)))
        if tuple(block_ranks) != tuple(r - 1 for r in ranks):
            continue
        kernel = field.kernel(hankel, domain)
        pivots = {field.pivot(row) for row in kernel}
        standard = tuple(i for i in range(len(left)) if i not in pivots)
        assert len(standard) == expected_rank
        actions = []
        for axis in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
            images = []
            for i in standard:
                term, position = left[i]
                target = left_index.get((add(term, axis), position))
                row = field.mod(domain[target], kernel) if target is not None else (0,) * len(left)
                images.append(tuple(row[j] for j in standard))
            actions.append(tuple(images))
        assert expected_rank - len(field.rref(row for action in actions for row in action)) == inputs
        socle_map = tuple(sum(rows, ()) for rows in zip(*actions, strict=True))
        assert expected_rank - len(field.rref(socle_map)) == outputs
        tail_rows = tuple(field.mod(domain[i], kernel) for i, (term, _) in enumerate(left)
                          if sum(term) > degree)
        assert len(field.rref(tail_rows)) == tail
        fibers[kernel] += 1
    bound = q**(outputs*(expected_rank-tail))
    assert fibers and 1 < max(fibers.values()) <= bound
    return sum(fibers.values()), len(fibers), max(fibers.values()), bound


def main():
    weight_checks()
    homogeneous_checks()
    contact_checks()
    for q, inputs, outputs in ((2, 1, 2), (2, 2, 1), (3, 1, 1)):
        for tail in (1, 2, 3):
            arrays, kernels, largest, bound = check_compressed(q, inputs, outputs, tail)
            print(f"F{q}, {inputs}x{outputs}, tail {tail}: {arrays} arrays, {kernels} kernels, "
                  f"largest fiber {largest} against bound {bound}")


if __name__ == "__main__":
    main()
